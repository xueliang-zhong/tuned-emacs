import Lemacs.Val
/-! # Symbols the runtime itself refers to

They are interned first and in this order, so each one is a constant. -/

namespace S
def names : Array String := #[
  "quote", "function", "progn", "prog1", "if", "cond", "and", "or", "while", "let", "let*",
  "setq", "lambda", "condition-case", "unwind-protect", "catch", "macro", "autoload", "error",
  "error-conditions", "void-variable", "void-function", "wrong-type-argument",
  "wrong-number-of-arguments", "invalid-function", "no-catch", "setting-constant",
  "args-out-of-range", "excessive-lisp-nesting", "quit", "&optional", "&rest", "interactive",
  "declare", "closure", "%odd-call", "%resume", ":", "integer", "symbol", "string", "cons",
  "defvar", "eval-when-compile", "eval-and-compile", "save-excursion", "save-current-buffer",
  "save-restriction", "prog2", "funcall", "apply", "car", "cdr", "not", "null", "consp",
  "symbolp", "stringp", "integerp", "listp", "1+", "1-", "car-safe", "cdr-safe", "eq", "+", "-",
  "*", "<", "<=", ">", ">=", "=", "setcar", "setcdr", "nth", "nthcdr", "memq", "assq", "aref",
  "elt", "lexical-binding", "internal-make-closure", "standard-output", "buffer", "subr",
  "float", "vector", "record", "hash-table", "marker", "`", ",", ",@", "end-of-file",
  "invalid-read-syntax", "noninteractive", "%lazy", "%current-buffer", "%buffers",
  "case-fold-search", "%auto", "make-hash-table", "void", "subrp", "set",
  "buffer-undo-list",
  "%syntax-table", "parse-sexp-lookup-properties", "syntax-table", "parse-sexp-ignore-comments", "%late-value", "%set-auto", "category", "%away"]

@[inline] def «quote» : Val := .ref 3
@[inline] def «function» : Val := .ref 4
@[inline] def «progn» : Val := .ref 5
@[inline] def «prog1» : Val := .ref 6
@[inline] def «if_» : Val := .ref 7
@[inline] def «cond» : Val := .ref 8
@[inline] def «and» : Val := .ref 9
@[inline] def «or» : Val := .ref 10
@[inline] def «while» : Val := .ref 11
@[inline] def «let_» : Val := .ref 12
@[inline] def «letStar» : Val := .ref 13
@[inline] def «setq» : Val := .ref 14
@[inline] def «lambda» : Val := .ref 15
@[inline] def «conditionCase» : Val := .ref 16
@[inline] def «unwindProtect» : Val := .ref 17
@[inline] def «catch_» : Val := .ref 18
@[inline] def «macro_» : Val := .ref 19
@[inline] def «autoload» : Val := .ref 20
@[inline] def «error» : Val := .ref 21
@[inline] def «errorConditions» : Val := .ref 22
@[inline] def «voidVariable» : Val := .ref 23
@[inline] def «voidFunction» : Val := .ref 24
@[inline] def «wrongTypeArgument» : Val := .ref 25
@[inline] def «wrongNumberOfArguments» : Val := .ref 26
@[inline] def «invalidFunction» : Val := .ref 27
@[inline] def «noCatch» : Val := .ref 28
@[inline] def «settingConstant» : Val := .ref 29
@[inline] def «argsOutOfRange» : Val := .ref 30
@[inline] def «excessiveLispNesting» : Val := .ref 31
@[inline] def «quit» : Val := .ref 32
@[inline] def «optional» : Val := .ref 33
@[inline] def «rest» : Val := .ref 34
@[inline] def «interactive» : Val := .ref 35
@[inline] def «declare» : Val := .ref 36
@[inline] def «closure» : Val := .ref 37
@[inline] def «oddCall» : Val := .ref 38
@[inline] def «resume» : Val := .ref 39
@[inline] def «colon» : Val := .ref 40
@[inline] def «integer» : Val := .ref 41
@[inline] def «symbol» : Val := .ref 42
@[inline] def «string» : Val := .ref 43
@[inline] def «cons» : Val := .ref 44
@[inline] def «defvar» : Val := .ref 45
@[inline] def «evalWhenCompile» : Val := .ref 46
@[inline] def «evalAndCompile» : Val := .ref 47
@[inline] def «saveExcursion» : Val := .ref 48
@[inline] def «saveCurrentBuffer» : Val := .ref 49
@[inline] def «saveRestriction» : Val := .ref 50
@[inline] def «prog2» : Val := .ref 51
@[inline] def «funcall» : Val := .ref 52
@[inline] def «apply» : Val := .ref 53
@[inline] def «car» : Val := .ref 54
@[inline] def «cdr» : Val := .ref 55
@[inline] def «not» : Val := .ref 56
@[inline] def «null» : Val := .ref 57
@[inline] def «consp» : Val := .ref 58
@[inline] def «symbolp» : Val := .ref 59
@[inline] def «stringp» : Val := .ref 60
@[inline] def «integerp» : Val := .ref 61
@[inline] def «listp» : Val := .ref 62
@[inline] def «add1» : Val := .ref 63
@[inline] def «sub1» : Val := .ref 64
@[inline] def «carSafe» : Val := .ref 65
@[inline] def «cdrSafe» : Val := .ref 66
@[inline] def «eq» : Val := .ref 67
@[inline] def «plus» : Val := .ref 68
@[inline] def «minus» : Val := .ref 69
@[inline] def «times» : Val := .ref 70
@[inline] def «lt» : Val := .ref 71
@[inline] def «le» : Val := .ref 72
@[inline] def «gt» : Val := .ref 73
@[inline] def «ge» : Val := .ref 74
@[inline] def «numEq» : Val := .ref 75
@[inline] def «setcar» : Val := .ref 76
@[inline] def «setcdr» : Val := .ref 77
@[inline] def «nth» : Val := .ref 78
@[inline] def «nthcdr» : Val := .ref 79
@[inline] def «memq» : Val := .ref 80
@[inline] def «assq» : Val := .ref 81
@[inline] def «aref» : Val := .ref 82
@[inline] def «elt» : Val := .ref 83
@[inline] def «lexicalBinding» : Val := .ref 84
@[inline] def «internalMakeClosure» : Val := .ref 85
@[inline] def «standardOutput» : Val := .ref 86
@[inline] def «buffer» : Val := .ref 87
@[inline] def «subr» : Val := .ref 88
@[inline] def «float» : Val := .ref 89
@[inline] def «vector» : Val := .ref 90
@[inline] def «record» : Val := .ref 91
@[inline] def «hashTable» : Val := .ref 92
@[inline] def «marker» : Val := .ref 93
@[inline] def «backquote» : Val := .ref 94
@[inline] def «comma» : Val := .ref 95
@[inline] def «commaAt» : Val := .ref 96
@[inline] def «endOfFile» : Val := .ref 97
@[inline] def «invalidReadSyntax» : Val := .ref 98
@[inline] def «noninteractive» : Val := .ref 99
@[inline] def «lazy» : Val := .ref 100
@[inline] def «currentBuffer» : Val := .ref 101
@[inline] def «buffers» : Val := .ref 102
@[inline] def «caseFold» : Val := .ref 103
@[inline] def «auto_» : Val := .ref 104
@[inline] def «makeHashTable» : Val := .ref 105
@[inline] def «void_» : Val := .ref 106
@[inline] def «subrp» : Val := .ref 107
@[inline] def «set» : Val := .ref 108
@[inline] def «undoList» : Val := .ref 109
@[inline] def «curSyntax» : Val := .ref 110
@[inline] def «syntaxProps» : Val := .ref 111
@[inline] def «syntaxTable» : Val := .ref 112
@[inline] def «skipComments» : Val := .ref 113
@[inline] def «lateValue» : Val := .ref 114
@[inline] def «setAuto» : Val := .ref 115
@[inline] def «category» : Val := .ref 116
@[inline] def «away» : Val := .ref 117

/-- The constants and the table agree. -/
theorem agree : [«quote», «function», «progn», «prog1», «if_», «cond», «and», «or», «while», «let_», «letStar», «setq», «lambda», «conditionCase», «unwindProtect», «catch_», «macro_», «autoload», «error», «errorConditions», «voidVariable», «voidFunction», «wrongTypeArgument», «wrongNumberOfArguments», «invalidFunction», «noCatch», «settingConstant», «argsOutOfRange», «excessiveLispNesting», «quit», «optional», «rest», «interactive», «declare», «closure», «oddCall», «resume», «colon», «integer», «symbol», «string», «cons», «defvar», «evalWhenCompile», «evalAndCompile», «saveExcursion», «saveCurrentBuffer», «saveRestriction», «prog2», «funcall», «apply», «car», «cdr», «not», «null», «consp», «symbolp», «stringp», «integerp», «listp», «add1», «sub1», «carSafe», «cdrSafe», «eq», «plus», «minus», «times», «lt», «le», «gt», «ge», «numEq», «setcar», «setcdr», «nth», «nthcdr», «memq», «assq», «aref», «elt», «lexicalBinding», «internalMakeClosure», «standardOutput», «buffer», «subr», «float», «vector», «record», «hashTable», «marker», «backquote», «comma», «commaAt», «endOfFile», «invalidReadSyntax», «noninteractive», «lazy», «currentBuffer», «buffers», «caseFold», «auto_», «makeHashTable», «void_», «subrp», «set», «undoList», «curSyntax», «syntaxProps», «syntaxTable», «skipComments», «lateValue», «setAuto», «category», «away»] =
    (List.range names.size).map fun i => Val.ref (i + 3) := by decide

end S
