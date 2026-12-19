# lean-elc：基于 Lean 4 的 Emacs Lisp 字节码验证体系

状态：设计草案 v0.2（2026-12-19）：首要目标改为自动检查 `lean-elc check`
所属：tuned-emacs
相关项目：tuned-elisp-compile（源级优化器）、tuned-elisp-compiler v2（Lean 先行的字节码编译器）、elc→elc 二进制翻译器、marketscan

---

## 1. 目标

**最大的价值：`lisp/` 是唯一的事实来源。** lean-elc 直接读 Emacs 编译出的字节码，算法不在 Lean 里重写。Lisp 改了，重新导出、重新检查即可。需要与 Emacs 对齐的只有字节码解释器本身：写一次、测一次，所有函数共用。

### 1.1 首要目标：`lean-elc check`

**自动检查 Emacs 实际执行的字节码，找出运行 Emacs 不容易发现的问题，并且不要求用户写规约。**

```bash
lean-elc check lisp/                      # 按通用规则扫描
```

```bash
lean-elc check --against HEAD~1 lisp/     # 与改动前的字节码比较
```

规约从已有的东西里来：

| 规约来源 | 自动找什么 |
|---|---|
| 通用规则 | 什么输入会报错、死循环、改坏常量或参数 |
| 改动前的版本 | 重写或性能优化之后，行为变了没有 |
| 优化前的字节码 | tuned-elisp-compile、二进制翻译器有没有改错代码 |
| docstring（后期） | 实现与说明不一致：agent 写规约，Lean 检查 |

每个函数得到下面四种结论之一：

| 结论 | 含义 |
|---|---|
| `finding` | 有问题。附具体输入，并且已在真实 Emacs 里复现 |
| `proved` | 对 `EnvAssumption` 下的所有输入成立，Lean kernel 检查通过 |
| `bounded-ok` | 循环展开 k 次以内没有发现问题，**不是证明** |
| `unknown` | 超时、超出模型（`stuck`）或复现失败，写明原因 |

任意程序无法全部自动判定。目标是让 `bounded-ok` 和 `unknown` 的比例持续下降，并在每次报告里给出这个比例。

### 1.2 长期目标：证明手写算法

对少数值得的算法走 "decompilation into logic"：把字节码**提升（lift）**为 Lean 纯函数 `f`，自动生成定理 `run_bc code args = f args`，再在 Lean 里写规约并证明。结论直接落在 Emacs 执行的字节码上，不需要信任 bytecomp、宏展开或任何优化器。

### 1.3 复用同一套基础设施

- **结构安全验证**：跳转在界内、栈不下溢、栈深不超过声明的 maxdepth、常量下标合法。全自动、可判定。
- **改写规则一次性证明**：字节码 peephole 规则 `A ⟶ B` 在任意上下文下保持语义。
- **v2 编译器正确性的目标端语义**：v2 的定理 `eval e = run_bc (compile e)`，右半边就是本项目。

### 1.4 非目标

- 不对完整 Elisp 源语言建立形式语义（宏层由 Emacs 自己展开）。
- 第一阶段不建模 buffer、marker、文本属性、正则引擎、窗口、进程、文件 IO。这些作为不透明调用处理。
- 不追求证明“编译器对所有程序都正确”。v2 另行处理，本项目只提供它的目标端语义。
- 不替代 Emacs 执行。Lean 中的 `run_bc` 是参考实现和测试 oracle。

---

## 2. 设计原则

1. **单一事实来源。** 任何函数都不手写 Lean 版本，提升出来的代码只能由工具生成。规约只描述输入和输出，不引用提升结果的内部结构，重写算法后规约原样可用，只需重新证明。
2. **语义写一次，证明面对纯函数。** ISA（这里是 ELC）的模型和程序验证分离。每个算法的证明者只看提升后的 Lean 函数，不碰栈机。
3. **证明对象就是执行对象。** 输入是真实 `.elc`，不经过 pretty-printer，不经过手写翻译。
4. **可信基最小且显式列出。** 见第 4 节。
5. **模型由测试校准。** 语义模型是唯一不可证明的环节，用差分测试和 marketscan 语料大规模校准。
6. **隐含假设显式化。** 函数没有被重定义、没有 advice、某个 special 变量的值，这些都写成定理的前提，不藏在模型里。
7. **纯档优先。** 不涉及破坏性操作的算法走纯档，证明便宜；用到 `setcar`/`nconc`/hash table 的算法走 heap 档。
8. **agent 写证明，人读结构。** 战术库和提升输出的设计以“可读”为第一目标：变量名尽量恢复，控制流还原为结构化递归。
9. **配置最小化。** 一个 Lake 包、一个 Emacs 侧导出脚本、一个 CI 入口。

---

## 3. 总体架构

```
                    ┌─────────────────────────────────────────────┐
  Emacs 侧          │  lean-elc-export.el                          │
  (batch)           │  .el ─► byte-compile ─► 字节码函数对象        │
                    │       ─► 规范化导出 (.elcj)                   │
                    │  lean-elc-oracle.el  (差分测试执行端)          │
                    └──────────────┬──────────────────────────────┘
                                   │ .elcj (规范化 JSON/sexp)
  ─────────────────────────────────┼──────────────────────────────────
  Lean 侧                          ▼
  L3  Loader         LeanElc.Loader      解析 .elcj → Code 值
                                   │
  L4  Verifier       LeanElc.WF          结构良构性检查（可判定，已证明可靠）
                                   │ wf : WellFormed code
  L5  Lifter         LeanElc.Lift        符号执行 → def f + theorem lift_ok
                                   │
  L7  Spec/Proof     LeanElc.Spec        规约库、程序逻辑、战术
                     <用户证明>           theorem f_spec : P → Q (f args)
  ─────────────────────────────────────────────────────────────────────
  L1  Semantics      LeanElc.Semantics   Val/Heap/Specpdl/State/step/run
  L2  Primitives     LeanElc.Prim        原语模型（分档）
  L6  Source view    LeanElc.Core        (可选) 展开后源码的核心形式嵌入
  L8  Check          LeanElc.Check       符号执行、通用规则、两份字节码比较
  L9  Oracle         LeanElc.Oracle      Lean 原生执行 run_bc，供差分测试
  ─────────────────────────────────────────────────────────────────────
  L0  Lean 4 kernel  (+ 可选的外部 SMT，仅作证书生成器，不进可信基)
```

各层依赖关系：L1/L2 是一切的基础；主流水线是 L3 → L4 → L8（`lean-elc check`），L9 保证它建立在与 Emacs 一致的模型上；L5、L7 服务于手写算法的证明；L6 可选。

---

## 4. 可信基（TCB）

| 组件 | 是否可信 | 说明 / 缓解 |
|---|---|---|
| Lean 4 kernel | 可信 | 标准假设。`native_decide` 只允许用于测试，不允许出现在规约定理中。 |
| ELC 语义模型（L1） | **可信，主要风险** | 由差分测试（L9）和 marketscan 语料持续校准；opcode 逐条有单元测试。 |
| 原语模型（L2，已建模档） | 可信 | 同上；每个原语一组与 Emacs 对比的属性测试。 |
| lean-elc-export.el | 可信（薄） | 只做序列化。用 round-trip 校验：Lean 侧重新序列化，与 Emacs 侧 `prin1` 结果逐字节比对。 |
| Loader（L3） | 不可信 → 校验 | 解析结果经 round-trip 校验。 |
| Verifier（L4） | 不可信 | 输出 `WellFormed` 证明项，由 kernel 检查。 |
| Lifter（L5） | 不可信 | proof-producing：每次运行生成 `lift_ok` 定理，由 kernel 检查。提升器有 bug 只会导致证明失败，不会导致错误结论。 |
| 战术库、agent 生成的证明 | 不可信 | kernel 检查。 |
| bytecomp / 宏 / cconv | **不需要信任** | 证明对象是它们的输出。 |
| tuned-elisp-compile / 翻译器 | **不需要信任** | 经 TV（L8）逐实例验证。 |
| 外部 SMT（可选） | 不可信 | 仅用于找反例或生成可被 Lean 重放的证书。 |

结论：可信部分 = Lean kernel + 语义模型 + 一个很薄的导出脚本。

---

## 5. L1：ELC 语义层

以 Emacs 31 的 `src/bytecode.c` 与 `lisp/emacs-lisp/bytecomp.el` 中的 opcode 定义为准。所有 opcode 编号由一个从 Emacs 源码生成的表导入（`gen/Opcodes.lean`），不手抄。

### 5.1 值与堆

```lean
namespace LeanElc

abbrev Ptr   := Nat
abbrev SymId := Nat          -- 符号表索引；nil、t 是固定 SymId

inductive Val where
  | int   (n : Int)          -- fixnum 与 bignum 在值层统一为数学整数
  | float (bits : UInt64)    -- 第一阶段只做位级相等，不做算术建模
  | sym   (s : SymId)
  | ref   (p : Ptr)          -- cons / string / vector / record / hash / bytecode fn / 其它
deriving DecidableEq, Repr

inductive Obj where
  | cons    (car cdr : Val)
  | str     (bytes : ByteArray) (multibyte : Bool)
  | vec     (elems : Array Val)
  | record  (elems : Array Val)
  | hash    (test : HashTest) (entries : List (Val × Val))  -- 有序关联表，按插入序
  | bcfn    (code : Code)
  | closure (code : Code) (captured : Array Val)            -- cconv 产物在字节码层就是常量向量里的值
  | opaque  (tag : String)                                  -- buffer、marker、process 等
```

要点：

- **浮点**：Emacs 中浮点数是装箱对象，`(eq 1.5 (+ 1.0 0.5))` 为 `nil`。模型不能用位模式相等实现 `eq`：浮点要么放进堆里，要么 `eq` 结果按未指定处理。
- **整数**：值层统一为 `Int`。`eq` 的语义分档：两边都在 fixnum 范围内时 `eq` ⇔ 数值相等；任一边是 bignum 时 `eq` 结果建模为**未指定**（由 oracle 选择），规约不得依赖它。`eql`/`equal` 对整数按数值比较。fixnum 范围是模型参数 `fixnumBits`，默认取 62 位（64 位平台）。
- **字符串**：按字节序列加 multibyte 标志建模，足以覆盖 `string=`、`concat`、`substring` 的常见用法；字符级操作按需补。
- **符号**：符号单元（value cell、function cell、plist）放在 `SymTable` 中，属于全局状态。

### 5.2 机器状态

```lean
structure Frame where
  code  : Code
  pc    : Nat
  stack : Array Val           -- 栈帧内操作数栈；栈底是参数

inductive SpecEntry where
  | bind    (s : SymId) (old : Option Val)   -- varbind 保存的旧值
  | unwind  (handler : Val)                  -- unwind-protect
  | catch   (tag : Val) (target : Nat) (depth : Nat)
  | cond    (conds : Val) (target : Nat) (depth : Nat)

structure State where
  heap    : Heap
  syms    : SymTable
  frames  : List Frame        -- 调用栈；Lisp→Lisp 调用压帧
  specpdl : List SpecEntry
  evalDepth : Nat             -- 对应 max-lisp-eval-depth
```

### 5.3 代码对象

```lean
structure ArgDesc where      -- 字节码函数第 0 槽的整数编码
  mandatory : Nat            -- bit 0–6
  rest      : Bool           -- bit 7
  nonrest   : Nat            -- bit 8–14

structure Code where
  args     : ArgDesc
  bytes    : ByteArray
  consts   : Array Val       -- 常量向量（指向堆对象的 Val.ref 在加载时分配）
  maxdepth : Nat
```

### 5.4 结果与步进

```lean
inductive Outcome where
  | ret    (v : Val) (s : State)
  | signal (sym : Val) (data : Val) (s : State)   -- 未被捕获的 signal 向外传播
  | throw  (tag : Val) (v : Val) (s : State)
  | stuck  (why : StuckReason)                     -- 模型拒绝：非法字节码、未建模原语等
  | oom                                            -- fuel 耗尽

def step : State → StepResult          -- 单条指令
def run  : (fuel : Nat) → State → Outcome
def run_bc (fuel : Nat) (code : Code) (args : List Val) (σ : State) : Outcome
```

设计要点：

- **单步语义是唯一的权威定义**，所有其它层（提升器、TV、oracle）都基于它，不另写一份。
- **fuel**：`run` 带 fuel。定理统一写成“存在 fuel₀，对所有 fuel ≥ fuel₀ 结果为 X”，或者用 `Outcome` 的单调性引理把 fuel 消掉。
- **stuck 与 signal 严格区分**：`(car 1)` 在 Emacs 里是 `wrong-type-argument` signal，属于正常语义，必须建模成 `signal`；`stuck` 只表示“超出模型”，任何规约定理都要求结果不是 `stuck`。
- **非局部退出**：`pushcatch`/`pushconditioncase` 压 specpdl 条目，记录跳转目标和栈深；`signal`/`throw` 沿 specpdl 回卷，执行 `unwind` 条目、恢复 `bind` 条目，直到匹配。这部分是语义里最复杂的一块，单独成文件 `Semantics/Unwind.lean`，并有独立的测试集。
- **Bswitch**：常量里的 hash table 作跳转表。按 `hash` 对象的 test（`eq`/`eql`/`equal`）查找，查不到则顺序执行。

### 5.5 opcode 覆盖计划

| 组 | 内容 | 阶段 |
|---|---|---|
| 栈操作 | stack-ref、stack-set、discard、discardN、dup、constant | M1 |
| 控制流 | goto、goto-if-nil、goto-if-not-nil、else-pop 变体、return、switch | M1 |
| 纯数据原语 | car、cdr、cons、list1–4、listN、nth、nthcdr、eq、memq、not、consp、symbolp、listp、stringp、integerp、numberp、null | M1 |
| 整数算术 | add1、sub1、plus、diff、mult、quo、rem、negate、max、min、eqlsign、gtr、lss、leq、geq | M1 |
| 调用 | call（Lisp→Lisp 压帧；→原语走 L2） | M1 |
| 动态变量 | varref、varset、varbind、unbind | M1 |
| 非局部退出 | pushcatch、pushconditioncase、pophandler | M1 |
| 破坏性 | setcar、setcdr、nconc、aset、fset、put | M1（heap 档） |
| 序列 | aref、length、elt、concat2–4、substring、equal、assq、member | M1 |
| 编辑器相关 | point、goto-char、insert、char-after、save-excursion、current-buffer 等 | 后期（先 opaque） |

---

## 6. L2：原语模型

字节码里大量 `call` 落到 C 原语或其它 Lisp 函数。原语分三档：

1. **已建模（Modeled）**：在 Lean 中有完整定义，带 Emacs 对比测试。例如 `car`、`length`、`assq`、`gethash`、`puthash`、`format` 的整数/字符串子集。
2. **规约建模（Spec-only）**：只给出关系式规约，不给可执行定义。例如 `sort` 只规定“输出是输入的排列且有序且稳定”。oracle 运行时通过回调真实 Emacs 获得结果。
3. **不透明（Opaque）**：未解释函数。语义上看作 `f : State → List Val → Outcome` 的外部参数。两段代码以相同参数、相同顺序调用同一个不透明函数，在 TV 中视为等价；在提升中保留为调用节点。

原语表由一个注册表维护：

```lean
structure PrimEntry where
  name     : String
  arity    : ArgDesc
  tier     : PrimTier
  impl?    : Option (State → List Val → Outcome)
  pure     : Bool          -- 不读写堆和全局状态，可在纯档使用
```

**高阶原语**：`funcall`、`apply`、`mapcar`、`mapc`、`sort`、`maphash` 要回调 Lisp 函数，`State → List Val → Outcome` 这个接口表达不了。它们需要在机器状态里实现为可续行的步骤（压帧调用回调，返回后继续）。

**不透明调用**必须声明它不会改动什么（堆的哪些部分、哪些变量和函数定义），否则调用之后无法得出任何结论。未建模的函数一律 `stuck`，不能当作 `void-function`。

**优先级按 marketscan 统计决定**：对 tuned-emacs 的 `.emacs.d` 和 MELPA 样本统计字节码中 `call` 目标的频率，按频率从高到低建模。

---

## 7. 环境假设（Env Assumptions）

Elisp 是动态世界。被调函数可能被重定义或加 advice，special 变量可能被外层 let 绑定。lean-elc 不在模型里假装这些不会发生，而是把它们写成显式前提：

```lean
structure EnvAssumption where
  fnDefs   : List (SymId × Code)       -- 这些符号的 function cell 就是这些代码
  noAdvice : List SymId                -- 这些函数没有被 advice（即 function cell 不是 advice 包装）
  specials : List (SymId × Val)        -- 这些 special 变量在入口处的值
  readonly : List SymId                -- 执行期间不会被其它代码修改（单线程下由调用图保证）

def EnvAssumption.holds (A : EnvAssumption) (σ : State) : Prop
```

所有规约定理形如：

```lean
theorem foo_spec (σ : State) (hA : A_foo.holds σ) (hPre : Pre σ args) :
    ∃ fuel₀, ∀ fuel ≥ fuel₀, Post (run_bc fuel foo_code args σ)
```

这和 tuned-elisp-compile 的 guarded inlining 中 guard 表达的是同一件事：guard 的成立条件可以直接复用为 `EnvAssumption`。

---

## 8. L3：导出与加载

### 8.1 Emacs 侧导出器 `emacs/lean-elc-export.el`

职责：在 `emacs --batch` 中加载或编译目标文件，遍历其中定义的字节码函数，把每个函数对象规范化导出为 `.elcj`。

- 输入：`.el`（现场 byte-compile）或 `.elc`（直接 `load`）。
- 输出：每个函数一条记录，字段为 `name`、`argdesc`、`bytes`（十六进制）、`consts`（递归规范化，共享结构用编号引用表示，保留 `eq` 身份）、`maxdepth`、`emacs-version`、`source-hash`。
- 常量向量里的嵌套字节码函数（闭包、内联 lambda）一并递归导出。
- **共享结构**：常量中若两处 `eq` 相同，导出为同一个编号。这对 `eq` 语义和 `Bswitch` 的 hash 表至关重要。

### 8.2 Lean 侧加载器 `LeanElc/Loader.lean`

- 解析 `.elcj`，分配堆对象，得到 `Code` 和初始 `State` 片段。
- **round-trip 校验**：Lean 把 `Code` 重新序列化成 `.elcj`，再交给 Emacs 侧 `read` 后 `equal` 原对象（含共享结构检查）。不一致则拒绝加载。
- 提供 Lean 命令：

```lean
elc_import "build/elcj/my-list-utils.elcj"   -- 为每个函数生成 def my_len.code : Code := ...
```

---

## 9. L4：结构验证器

可判定的良构性检查，类比 JVM 字节码验证器：

- 每条指令解码合法，操作数在字节流范围内。
- 所有跳转目标落在指令边界上。
- 对每个可达 pc 计算静态栈深，汇合点栈深一致，任何点不小于参数槽数、不大于 `maxdepth`。
- `stack-ref n`/`stack-set n` 的下标在当前栈深内。
- 常量下标在常量向量范围内。
- `pushcatch`/`pushconditioncase` 与 `pophandler` 在每条路径上配对。
- `varbind` 与 `unbind` 在每条路径上数量匹配（`return` 前回到入口层级）。

实现：

```lean
def checkWF : Code → Except WFError WFInfo           -- 可执行检查器
theorem checkWF_sound : checkWF c = .ok info → WellFormed c info
theorem wf_no_stack_stuck : WellFormed c info → ∀ σ, reachable c σ → ¬ stackStuck σ
```

`WellFormed` 证明之后作为提升器和 TV 的前提，省掉大量栈下标的边界证明。这一层对应 GPU 项目中 Lean 抓到的 buffer overflow 一类问题，在字节码世界里是“栈越界/栈深声明错误”，对 tuned-elisp-compile 和二进制翻译器生成的字节码尤其有价值。

---

## 10. L5：提升器（Lifter）

### 10.1 流程

1. **CFG 重建**：基于 L4 的结果把字节码切成基本块，识别回边和自然循环。
2. **栈槽命名**：每个栈槽在每个程序点被赋予一个 SSA 风格的 Lean 变量。若有源码（`source-hash` 能匹配到 `.el`），用 macroexpand-all 后的 let 绑定名恢复变量名。
3. **符号执行**：沿基本块对 `step` 做符号求值，得到每个块的输入槽到输出槽的函数，以及分支条件。
4. **循环 → 尾递归**：每个自然循环生成一个辅助函数 `f.loopK`，参数为循环头处的活跃栈槽和相关状态（纯档只有值，heap 档额外带 `Heap`）。
5. **生成定义和定理**：

```lean
-- 生成物（示意）
def my_len.lifted (l : Val) : LResult Val := my_len.loop0 l (.int 0)

def my_len.loop0 (l n : Val) : LResult Val :=
  if l = Val.nil then .ok n
  else do
    let l' ← car_cdr? l |>.cdr     -- 非 cons 时产生 wrong-type-argument
    let n' ← add1 n
    my_len.loop0 l' n'
termination_by ...   -- 或 fuel 版本，见 10.3

theorem my_len.lift_ok (σ : State) (hA : A_my_len.holds σ) :
    run_bc_rel my_len.code [l] σ (my_len.lifted l)
```

`LResult` 与 `Outcome` 一一对应：`ok`、`signal`、`throw`、`stuck`。`run_bc_rel` 是“run_bc 的结果与提升函数的结果在给定 fuel 关系下一致”的关系式。

### 10.2 纯档与 heap 档

- **纯档判定**：提升器对每个函数做效果分析。不调用破坏性 opcode，所有被调函数都是纯原语或纯档函数，不读写 special 变量，则判为纯档。纯档提升函数的签名只含 `Val`，堆只读，读操作以“堆快照”参数形式出现。
- **heap 档**：签名带 `Heap → (Val × Heap)`（状态单子），证明需要别名推理。第一阶段只提供基本的分离式引理（`disjoint`、`frame`），完整分离逻辑放在 M4。

经验预期：tuned-elisp-compile 的改写 pass、v2 的线性扫描 pass、以及大多数 s-expression 处理工具函数都在纯档。

### 10.3 终止性

提升函数的递归不一定能证明终止（原算法可能本来就不终止）。两种生成模式：

- **fuel 模式（默认）**：辅助函数带 `fuel : Nat`，与 `run` 的 fuel 对应，`lift_ok` 定理机械可证。
- **良基模式（可选）**：用户提供度量（如 `listLength`），提升器生成 `termination_by`，得到不带 fuel 的干净函数，并自动证明它与 fuel 版本在 fuel 充足时一致。

规约证明通常在良基模式的函数上做，可读性最好。

### 10.4 proof-producing 的实现方式

提升器是 Lean 元程序（`MetaM`/`TermElabM`）。每个基本块的对应关系由一个通用引理 `block_sim` 加 `simp`/`decide` 闭合，块之间用组合引理拼起来，循环用归纳引理。**提升器不需要被信任**：它出错只会使 `lift_ok` 无法通过 kernel 检查。

---

## 11. L6（可选）：源级视图

字节码提升出来的函数结构接近源码，但仍偏底层。为了让规约和证明更贴近人写的算法，提供可选的源级视图：

1. Emacs 侧对源码执行 `macroexpand-all`，再经 cconv，得到只含核心 special form 的形式：`quote`、`function`、`if`、`cond`、`and`、`or`、`progn`、`prog1`、`let`、`let*`、`setq`、`while`、`catch`、`condition-case`、`unwind-protect` 等，外加函数调用。
2. 在 Lean 中深嵌入这个核心语言 `LeanElc.Core`，给出大步语义 `Core.eval`。
3. 把展开后的源码导入为 `Core.Expr`，生成结构化的 Lean 函数（变量名、`while` 结构都保留）。
4. 证明源级函数与字节码提升函数等价（L8 的一个特例，两边结构接近，大多可自动完成）。

这一层同时是 tuned-elisp-compiler v2 的源语言语义的雏形：v2 的 `eval e = run_bc (compile e)` 左边就是 `Core.eval`。

---

## 12. L7：规约与证明库

- **数据抽象层**：`isList h v xs`（堆中的 `v` 表示 Lean 列表 `xs`）、`isAlist`、`isSexp`（把堆中的 s-expression 解释成 Lean 的 `Sexp` 归纳类型）、`isString`。规约统一写在抽象层上，例如：

```lean
theorem my_len_spec (h : isList σ.heap l xs) :
    my_len.lifted l = .ok (.int xs.length)
```

- **程序逻辑**：在提升函数上提供 WP 风格的规则 `wp_bind`、`wp_if`、`wp_loop`（带不变式），让 agent 生成的证明有清晰的结构：先给不变式、再分支、再闭合算术。
- **战术**：
  - `elc_step`：在 `run_bc` 上推进一步，用于调试模型和测试。
  - `elc_simp`：提升函数和原语模型的 simp 集合。
  - `elc_wp`：把目标转为 WP 形式并应用循环不变式。
  - 算术闭合用 `omega`；有限情形用 `decide`。
- **规约风格约定**：规约优先写成“与 Lean 参考函数相等”，参考函数用最直接的 Lean 写法（`List.length`、`List.mergeSort` 等），可复用 Mathlib/Batteries 的现成引理。

---

## 13. L8：`lean-elc check`（符号执行与自动检查）

### 13.1 流水线

```
lean-elc check
  ├─ 导出字节码（L3）
  ├─ 结构检查（L4）
  ├─ 符号执行：输入是符号值，条件跳转两边都走，循环展开 k 次
  ├─ 在每条路径上检查通用规则，或与另一份字节码比较
  ├─ 对可疑路径生成具体输入 → 在真实 Emacs 里复现
  └─ 对没有问题且路径完整的函数生成证明
```

### 13.2 符号执行

- 符号值带类型和形状约束（是否 cons、整数范围、列表结构）。分支不可达时剪掉。
- 符号执行复用 `step` 的定义，不另写一套语义。`proved` 结论必须由 kernel 检查（proof-producing），所以符号执行器本身不进可信基。
- 有循环时，展开 k 次只能得出 `bounded-ok`。能自动找到归纳不变式（或两个循环之间的对应关系）时，才能升级为 `proved`。
- 未建模的 opcode 或原语使路径结论为 `unknown`，不得当作正常返回或 Lisp signal。

### 13.3 通用规则（不用写规约）

| 规则 | 抓什么 |
|---|---|
| signal | 某类输入使函数抛出 Lisp 错误 |
| 不终止 | 循环状态重复（如环形列表、下标不前进） |
| 改常量 | `setcar`、`nconc`、`aset` 作用在常量向量里的对象上 |
| 改参数 | 破坏性操作改到调用者传入的数据 |
| 未指定行为 | 对浮点、bignum、字符串用 `eq` |

任意类型的输入会让几乎每个函数都能报错，这种报告没有用。输入的类型前提按以下顺序取得：docstring 和 `declare` 的类型声明、仓库内调用点推断、用户标注。`finding` 里写明采用的前提。复现成功说明行为属实，是否属于 bug 由人判断；确认是有意为之的可以加入忽略表。

### 13.4 比较两份字节码

即翻译验证（TV）。用于“改动前 vs 改动后”和“优化前 vs 优化后”，旧的一份就是规约。

```lean
def Refines (c₁ c₂ : Code) (A : EnvAssumption) : Prop :=
  WellFormed c₁ →
    WellFormed c₂ ∧
    ∀ σ args, A.holds σ → ¬ isStuck c₁ args σ →
      outcomeRel (run_bc · c₁ args σ) (run_bc · c₂ args σ)
```

`outcomeRel` 要求：返回值相等（堆按可达部分同构）、对全局状态和参数的修改相同、signal/throw 相同、不透明调用序列相同。

- `WellFormed c₂` 是结论而不是前提：优化器生成坏字节码必须让检查失败。
- c₁ 为 `stuck` 的输入上什么都没有检查，结论记为 `unknown`，不能记为 `proved`。

检查策略由便宜到昂贵：

1. **规范化比较**：两边符号执行的结果化简后语法相等。常量折叠、死代码删除大多落在这里。
2. **模拟关系**：CFG 结构相近时，猜测循环头和栈槽的对应关系，生成模拟定理。
3. **内联展开**：c₂ 内联了 c₁ 调用的 g 时，在 c₁ 一侧展开 g（前提 `EnvAssumption.fnDefs` 含 g 且 `noAdvice` 含 g）。
4. **有界检查**：展开 k 次找反例，结论为 `finding` 或 `bounded-ok`。
5. **agent 补证明**：对剩余情况生成证明目标。

### 13.5 集成点

- 日常开发：`--against <git-ref>` 比较改动过的函数。
- tuned-elisp-compile：`tec-verify` 模式下比较 `bytecomp(src)` 和 `bytecomp(opt(src))`。
- 二进制翻译器：对每个翻译后的函数直接比较。
- peephole 规则：规则 `A ⟶ B` 在 Lean 中证明 `∀ 上下文, Refines (ctx[A]) (ctx[B])`。证明一次，命中处不再逐实例检查。

---

## 14. L9：差分测试与模型校准

语义模型是 TCB 中唯一不可证明的部分，校准是本项目的生命线。

### 14.1 执行端

- **Lean 端**：`run_bc` 由 Lean 编译器编译为原生代码，作为 `lean-elc-run` 可执行程序，读 `.elcj` 加一组输入，输出 `Outcome` 的规范化序列化。
- **Emacs 端**：`emacs/lean-elc-oracle.el`，在 batch 模式下对同一函数、同一输入执行，捕获返回值、signal、throw，并按同样格式序列化（含堆可达部分的规范化，保留共享结构）。

### 14.2 输入来源

1. **opcode 单元测试**：每条 opcode 若干手写用例，覆盖边界（空栈附近、fixnum 边界、nil/非 cons）。
2. **随机生成**：按 `ArgDesc` 和类型提示随机生成 s-expression、整数（集中在 fixnum 边界附近）、字符串。
3. **marketscan 语料**：对 `.emacs.d` 和 MELPA 样本中所有纯档函数做导出，用随机输入大规模比对。这是 lean-elc 相对一般验证项目最大的优势：模型不是靠读 C 源码猜的，而是用成千上万个真实函数校准的。
4. **bootstrap 语料**：bytecomp 自身、tuned-elisp-compile 自身、v2 编译器自身的字节码。

### 14.3 判定

- 两端结果不一致 → 模型 bug（或 Emacs bug），自动生成最小化用例，写入回归集。
- Lean 端 `stuck` → 模型覆盖缺口，计入覆盖率报表，作为原语建模优先级的输入。
- 输出覆盖率报表：opcode 覆盖、原语覆盖、marketscan 函数中“可完整执行”的比例。

---

## 15. 目录结构

```
tuned-emacs/
  lean-elc/
    lakefile.toml
    lean-toolchain
    LeanElc.lean                 -- 根模块
    LeanElc/
      Semantics/
        Val.lean                 -- Val, Obj, Heap
        State.lean               -- Frame, SpecEntry, State
        Code.lean                -- Code, ArgDesc, 解码
        Step.lean                -- step（按 opcode 组分文件 include）
        Unwind.lean              -- signal/throw/specpdl 回卷
        Run.lean                 -- run, run_bc, fuel 单调性
      Prim/
        Registry.lean
        Lists.lean  Arith.lean  Strings.lean  Hash.lean  Opaque.lean
      Loader.lean
      WF/
        Check.lean  Sound.lean
      Lift/
        CFG.lean  SymExec.lean  Gen.lean  Tactics.lean
      Core/                      -- L6 源级视图（可选）
        Syntax.lean  Eval.lean  Import.lean
      Spec/
        Abstraction.lean         -- isList, isSexp ...
        WP.lean  Tactics.lean
      Check/
        Symbolic.lean  Rules.lean  Report.lean
        Refines.lean  Sim.lean  Inline.lean  Bounded.lean
        Main.lean                -- lean-elc 命令行入口
      Oracle/
        Main.lean                -- lean-elc-run 可执行程序
    gen/
      Opcodes.lean               -- 由 Emacs 源码生成，勿手改
    Proofs/                      -- 具体算法的规约与证明
      Examples/                  -- my-len 等示例
      TEC/                       -- tuned-elisp-compile 的 pass 证明与 TV 结果
    test/
      opcodes/  regress/  corpus/
  emacs/
    lean-elc-export.el
    lean-elc-oracle.el
    lean-elc-gen-opcodes.el      -- 从 Emacs 源码生成 gen/Opcodes.lean
  docs/
    lean-elc.md                  -- 本文档
```

---

## 16. 工作流

### 16.0 自动检查（主要用法）

```
1. lean-elc check [--against <git-ref>] <文件或目录>
2. 看报告：finding（附复现命令）/ proved / bounded-ok / unknown，以及各类比例
3. 修 bug，或把有意为之的行为加入忽略表
```

### 16.1 证明一个已有算法

```
1. emacs --batch -l lean-elc-export.el --file foo.el      → build/elcj/foo.elcj
2. Lean:  elc_import "build/elcj/foo.elcj"
          #elc_wf foo                                    -- 结构验证
          #elc_lift foo (mode := wf, measure := ...)     -- 生成 foo.lifted + foo.lift_ok
3. 写规约：theorem foo_spec : ... foo.lifted ... = ref_foo ...
4. agent 写证明，人审阅证明结构（不变式、分支、关键引理）
5. CI：lake build（证明全过）+ 差分测试（模型校准）
```

### 16.2 验证一次优化

```
1. tec 在 verify 模式下编译，产出 foo.orig.elcj / foo.opt.elcj
2. lean-elc check --compare foo.orig.elcj foo.opt.elcj
3. 结果：finding / proved / bounded-ok / unknown
```

### 16.3 CI

- `lake build`：语义、战术、所有 `Proofs/` 中的定理。
- `lean-elc-difftest`：opcode 单元测试 + 回归集 + 抽样 marketscan 语料，每次提交跑；全量语料每晚跑。
- 证明中禁止 `sorry`、禁止 `native_decide`（由 linter 检查）。

---

## 17. 里程碑

顺序是：模型可信 → 符号执行 → `lean-elc check` → 提升器和手写证明。

| 阶段 | 内容 | 完成标准 |
|---|---|---|
| M0 | 导出器、加载器、round-trip；opcode 表生成 | marketscan 语料中全部字节码函数可 round-trip |
| M1 | 补齐模型（含高阶原语、未建模即 `stuck`）；oracle；差分测试 | 差分测试零差异；`lisp/` 纯函数中可完整执行的比例达到设定目标 |
| M2 | 符号执行（分支、有界循环）；结构验证器 | 能列出 `--find`、`my-len` 类函数的路径，每条路径的样例输入在 Emacs 里结果一致 |
| M3 | `lean-elc check`：两份字节码比较、通用规则、复现、报告 | 对一次真实的性能重写和 tuned-elisp-compile 的输出给出报告；注入的错误能被抓到 |
| M4 | 提升器、WP 程序逻辑、手写算法证明；循环不变式回馈给 check | 3–5 个真实函数完成规约证明；`bounded-ok` 比例下降 |
| M5 | 源级视图 L6；与 v2 对接 | v2 的第一个 pass 以 `Core.eval` 和 `run_bc` 陈述并证明正确性 |

---

## 18. 风险与缓解

| 风险 | 影响 | 缓解 |
|---|---|---|
| 语义模型与真实 Emacs 不一致 | 证明结论在真实世界不成立 | 差分测试 + marketscan 语料 + 回归集；模型版本绑定 Emacs 版本号 |
| 非局部退出语义复杂 | 模型 bug 集中区 | 独立文件、独立测试集、优先校准 |
| 别名与破坏性操作 | heap 档证明成本高 | 纯档优先；heap 档推迟到 M4；鼓励被验证代码采用纯函数写法 |
| 动态重定义、advice | 定理前提过强或遗漏 | EnvAssumption 显式化；与 tec 的 guard 共用一套条件 |
| Emacs 升级改变 opcode 或 bytecomp 输出 | 证明失效 | opcode 表自动生成；规约写在提升函数的抽象层上，对字节码细节变化不敏感；TV 重跑即可 |
| 提升输出可读性差 | 人难以审阅 agent 证明 | 源码变量名恢复；良基模式；L6 源级视图 |
| 证明工程量 | 进度 | agent 生成证明；战术库沉淀常见模式；先挑高价值、纯档的目标 |
| `eq` 对 bignum、浮点的未指定行为 | 模型分歧 | 显式建模为未指定，规约不得依赖；oracle 以 Emacs 实际结果为准 |
| 栈深与 max-lisp-eval-depth | 证明成立但真实运行溢出 | `evalDepth` 进入状态；规约可选择性要求深度上界 |
| 符号执行路径爆炸 | 大量函数停在 `unknown` | 分支剪枝、被调函数摘要、展开次数可配；报告公开各类结论比例 |
| 通用规则误报过多 | 报告没人看 | 输入前提推断；只报复现成功的；忽略表 |

---

## 19. 与现有项目的关系

- **tuned-elisp-compile**：最大的直接受益者。WF 检查保证生成字节码的结构安全；TV 让优化器不进入可信基；纯档 pass 本身可以被提升并证明。guarded inlining 的 guard 与 `EnvAssumption` 共用。
- **tuned-elisp-compiler v2**：本项目提供目标端语义 `run_bc`，L6 提供源端语义 `Core.eval` 的雏形。v2 的“Lean 先行”路线与本项目的“已有代码提升”路线在同一套语义上汇合。
- **elc→elc 二进制翻译器**：输入输出都是字节码，TV 直接适用，是最干净的应用场景。
- **marketscan**：既是本项目的模型校准语料，也是覆盖率与原语建模优先级的数据来源。
- **Lean GPU kernel 建模**：方法论一致（Lean 模型 + 差分测试 + 显式化隐含假设），战术和流程经验可以互相复用。

---

## 20. 参考

- Magnus O. Myreen, *Decompilation into Logic*（HOL4 中对机器码的 proof-producing 反编译，seL4 二进制验证）：https://www.cl.cam.ac.uk/~mom22/decompilation
- Aeneas（Rust MIR → Lean 纯函数）：https://github.com/AeneasVerif/aeneas
- Alive2: Bounded Translation Validation for LLVM（PLDI 2021）：https://www-old.cs.utah.edu/~regehr/alive2-pldi21.pdf
- Trivet：LLM + Lean 的 LLVM 翻译验证：https://cs.uwaterloo.ca/~cnsun/public/preprint/trivet/trivet.pdf
- Fiat Cryptography（可信基 = 证明检查器 + 简单 printer + C 工具链）：https://dspace.mit.edu/bitstream/handle/1721.1/131080/fiat-crypto.pdf
- Emacs 源码：`src/bytecode.c`、`lisp/emacs-lisp/bytecomp.el`、`lisp/emacs-lisp/cconv.el`
