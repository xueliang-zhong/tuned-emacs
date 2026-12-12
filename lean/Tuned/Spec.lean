/-
# The audited statements

The theorem *statements* live here; the proofs stay in the modules.  A
statement change in this file is a contract change and should be reviewed on
its own.  If a module's statement changes, the proof term below stops
type-checking, so the two cannot drift apart silently.

This is the list the model manifest points at (`lean/model-manifest.el`) and
the one `lean/verify-axioms.sh` checks.
-/

import Tuned.AsyncQueue
import Tuned.TextWidth
import Tuned.DiredBinary
import Tuned.IvyOrderless
import Tuned.WrapIndex
import Tuned.CompletionWindow

namespace Tuned.Spec

/-! ## Async queue -/

theorem async_at_most_one_live_process {α : Type} [DecidableEq α]
    {s : Tuned.AsyncQueue.State α} (h : Tuned.AsyncQueue.Reachable s) :
    s.live.length ≤ 1 :=
  Tuned.AsyncQueue.at_most_one_live_process h

theorem async_start_impossible_while_stopping {α : Type} [DecidableEq α]
    {s s' : Tuned.AsyncQueue.State α} {j : α}
    (hstop : s.stopping = some j) (h : Tuned.AsyncQueue.Step .start s s') : False :=
  Tuned.AsyncQueue.start_impossible_while_stopping hstop h

theorem async_push_after_polite_clear_waits {α : Type} [DecidableEq α]
    {s : Tuned.AsyncQueue.State α} {j : α}
    (hstop : s.stopping = some j) (hrun : s.running = none)
    (k : α) (hfresh : k ∉ s.enqueued) :
    (Tuned.AsyncQueue.enqueue s k).running = none ∧
    (Tuned.AsyncQueue.enqueue s k).stopping = some j ∧
    (Tuned.AsyncQueue.enqueue s k).waiting = s.waiting ++ [k] :=
  Tuned.AsyncQueue.push_after_polite_clear_waits hstop hrun k hfresh

theorem async_served_sublist {α : Type} [DecidableEq α]
    {s : Tuned.AsyncQueue.State α} (h : Tuned.AsyncQueue.Reachable s) :
    s.served.Sublist s.enqueued :=
  Tuned.AsyncQueue.served_sublist h

theorem async_no_drain_twice {α : Type} [DecidableEq α]
    {s s' s'' : Tuned.AsyncQueue.State α}
    (h1 : Tuned.AsyncQueue.Step .drain s s')
    (h2 : Tuned.AsyncQueue.Step .drain s' s'') : False :=
  Tuned.AsyncQueue.no_drain_twice h1 h2

/-! ## Truncation and padding -/

theorem text_truncate_width_le (text : List Char) {target : Nat}
    (hpos : 1 ≤ target) :
    Tuned.TextWidth.textWidth (Tuned.TextWidth.truncate text target) ≤ target :=
  Tuned.TextWidth.truncate_width_le text hpos

theorem text_truncate_narrow_long_width {text : List Char}
    (h : Tuned.TextWidth.Narrow text) {target : Nat}
    (hlong : target < text.length) (hpos : 1 ≤ target) :
    Tuned.TextWidth.textWidth (Tuned.TextWidth.truncate text target) = target :=
  Tuned.TextWidth.truncate_narrow_long_width h hlong hpos

theorem text_truncate_cjk_six_width :
    Tuned.TextWidth.textWidth
      (Tuned.TextWidth.truncate ['中', '中', '中', '中', '中', '中'] 6) = 5 :=
  Tuned.TextWidth.truncate_cjk_six_width

theorem text_padright_at_least_target (text : List Char) (target : Nat) :
    target ≤ Tuned.TextWidth.textWidth (Tuned.TextWidth.padRight text target) :=
  Tuned.TextWidth.padRight_at_least_target text target

/-! ## Binary detection -/

theorem dired_binary_text_iff (nul : Bool) (total found : Nat) (h : 0 < total) :
    Tuned.DiredBinary.binaryText nul total found = true ↔
      nul = true ∨ total < 20 * found :=
  Tuned.DiredBinary.binary_text_iff nul total found h

/-! ## Orderless `!` -/

theorem ivy_new_rejects_the_excluded_word :
    Tuned.IvyOrderless.satisfies
      (Tuned.IvyOrderless.compileNew ["foo".toList, "!bar".toList])
      "foo-bar".toList = false :=
  Tuned.IvyOrderless.new_rejects_the_excluded_word

/-! ## Wrapping -/

theorem wrap_move_bounds {n : Nat} (hn : 0 < n) (index delta : Int) :
    0 ≤ Tuned.WrapIndex.move index delta n ∧
      Tuned.WrapIndex.move index delta n < (n : Int) :=
  Tuned.WrapIndex.move_bounds hn index delta

/-! ## Completion window -/

theorem completion_rows_in_range (index menuHeight count : Int)
    (hc : 0 < count) (hm : 0 < menuHeight) :
    0 ≤ Tuned.CompletionWindow.firstRow index
          (Tuned.CompletionWindow.menuRows menuHeight count) count ∧
      Tuned.CompletionWindow.firstRow index
          (Tuned.CompletionWindow.menuRows menuHeight count) count +
        Tuned.CompletionWindow.menuRows menuHeight count ≤ count :=
  Tuned.CompletionWindow.rows_in_range index menuHeight count hc hm

end Tuned.Spec
