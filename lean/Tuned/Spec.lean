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
import Tuned.StartupRecent
import Tuned.StartupPackages
import Tuned.LazyLanguages
import Tuned.TermSession
import Tuned.TmuxNav
import Tuned.TmuxSync
import Tuned.Modeline
import Tuned.Parity
import Tuned.OpenWindow
import Tuned.PanelAdopt
import Tuned.Quickfix
import Tuned.Gblame
import Tuned.OrgBabelOutput
import Tuned.WorkerSeed
import Tuned.HelpEntries

namespace Tuned.Spec

/-! ## Git blame -/

theorem blame_pad_width_ge (text : List Char) (width : Nat) :
    width ≤ (Tuned.Gblame.pad text width).length :=
  Tuned.Gblame.pad_width_ge text width

theorem blame_pad_keeps_text (text : List Char) (width : Nat) :
    (Tuned.Gblame.pad text width).take text.length = text :=
  Tuned.Gblame.pad_keeps_text text width

theorem blame_parse_complete :
    Tuned.Gblame.parse
        ["abc123 1 1", "author Ada", "author-time 1700000000", "\tlet x = 1"] =
      [⟨1, "abc123", some "Ada", some 1700000000⟩] :=
  Tuned.Gblame.parse_complete

theorem blame_parse_needs_content (lines)
    (h : ∀ line ∈ lines, Tuned.Gblame.startsWith "\t" line.toList = false) :
    Tuned.Gblame.parse lines = [] :=
  Tuned.Gblame.parse_no_tab lines h

theorem blame_parse_needs_header (lines)
    (h : ∀ line ∈ lines, Tuned.Gblame.header line.toList = none) :
    Tuned.Gblame.parse lines = [] :=
  Tuned.Gblame.parse_needs_a_header lines h

/-! ## Org Babel results -/

theorem org_tail_length_le (text : List Char) (count : Nat) :
    (Tuned.OrgBabelOutput.tail text count).length ≤ count :=
  Tuned.OrgBabelOutput.tail_length_le text count

theorem org_tail_is_suffix (text : List Char) (count : Nat) :
    ∃ pre, Tuned.OrgBabelOutput.splitLines (Tuned.OrgBabelOutput.trimNewline text) =
      pre ++ Tuned.OrgBabelOutput.tail text count :=
  Tuned.OrgBabelOutput.tail_is_suffix text count

theorem org_tail_keeps_the_last (text : List Char) (count : Nat)
    (hcount : 0 < count)
    (hne : Tuned.OrgBabelOutput.trimNewline text ≠ []) :
    (Tuned.OrgBabelOutput.tail text count).getLast? =
      (Tuned.OrgBabelOutput.splitLines
        (Tuned.OrgBabelOutput.trimNewline text)).getLast? :=
  Tuned.OrgBabelOutput.tail_keeps_the_last text count hcount hne

theorem org_format_round_trip (lines : List (List Char))
    (h : ∀ line ∈ lines, ∀ c ∈ line, c ≠ '\n') :
    Tuned.OrgBabelOutput.parseFormat (Tuned.OrgBabelOutput.formatLines lines) =
      some lines :=
  Tuned.OrgBabelOutput.parseFormat_formatLines lines h

/-! ## The worker documentation cache -/

theorem worker_valid_row_accepts (row : Tuned.WorkerSeed.Row)
    (h : Tuned.WorkerSeed.isAbsolute row.path = true) :
    Tuned.WorkerSeed.validRow
      [.str row.name, .str row.doc, .str row.path,
       .int row.mtime, .int row.size] = true :=
  Tuned.WorkerSeed.validRow_accepts row h

theorem worker_valid_row_rejects_relative (name doc path : String) (mtime size : Int)
    (h : Tuned.WorkerSeed.isAbsolute path = false) :
    Tuned.WorkerSeed.validRow
      [.str name, .str doc, .str path, .int mtime, .int size] = false :=
  Tuned.WorkerSeed.validRow_rejects_relative name doc path mtime size h

theorem worker_valid_row_length (row : List Tuned.WorkerSeed.Value)
    (h : Tuned.WorkerSeed.validRow row = true) :
    row.length = 5 :=
  Tuned.WorkerSeed.validRow_length row h

theorem worker_seed_preserves_mem (known : String → Bool)
    (stampOk : String → Int → Int → Bool)
    (rows : List (List Tuned.WorkerSeed.Value)) (added : Nat)
    (cache : Tuned.WorkerSeed.Cache) (name : String)
    (h : Tuned.WorkerSeed.mem name cache = true) :
    Tuned.WorkerSeed.mem name
      (Tuned.WorkerSeed.seedAux known stampOk rows added cache).2 = true :=
  Tuned.WorkerSeed.seedAux_preserves_mem known stampOk rows added cache name h

theorem worker_seed_added_le (known : String → Bool)
    (stampOk : String → Int → Int → Bool)
    (rows : List (List Tuned.WorkerSeed.Value))
    (cache : Tuned.WorkerSeed.Cache) :
    (Tuned.WorkerSeed.seed known stampOk rows cache).1 ≤ rows.length :=
  Tuned.WorkerSeed.seed_added_le known stampOk rows cache

theorem worker_seed_ignores_invalid (known : String → Bool)
    (stampOk : String → Int → Int → Bool)
    (rows : List (List Tuned.WorkerSeed.Value)) (added : Nat)
    (cache : Tuned.WorkerSeed.Cache)
    (h : ∀ row ∈ rows, Tuned.WorkerSeed.toRow row = none) :
    Tuned.WorkerSeed.seedAux known stampOk rows added cache = (added, cache) :=
  Tuned.WorkerSeed.seedAux_ignores_invalid known stampOk rows added cache h

/-! ## The help key list -/

theorem help_printable_iff (event : Int) :
    Tuned.HelpEntries.printable event = true ↔
      33 ≤ event ∧ event ≤ 126 :=
  Tuned.HelpEntries.printable_iff event

theorem help_written_items_length (groups : List Tuned.HelpEntries.Group) :
    (Tuned.HelpEntries.writtenItems groups).length =
      (groups.map (fun group => group.specs.length)).sum :=
  Tuned.HelpEntries.writtenItems_length groups

theorem help_written_items_first_group (group : Tuned.HelpEntries.Group)
    (rest : List Tuned.HelpEntries.Group) :
    Tuned.HelpEntries.writtenItems (group :: rest) =
      group.specs.map (fun spec =>
        ⟨group.title, spec.key, spec.description, spec.command⟩) ++
      Tuned.HelpEntries.writtenItems rest :=
  Tuned.HelpEntries.writtenItems_first_group group rest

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

/-! ## Start-up: the recent files -/

theorem startup_screen_is_unchanged {α β : Type} [DecidableEq β]
    (keep : α → Bool) (key : α → β) (n : Nat) (xs : List α)
    (hnodup : (xs.map key).Nodup) :
    Tuned.StartupRecent.recent keep n xs =
      (Tuned.StartupRecent.cleanup keep key [] xs).take n :=
  Tuned.StartupRecent.screen_is_unchanged keep key n xs hnodup

theorem startup_recent_ignores_the_rest {α : Type} (keep : α → Bool) (n : Nat)
    (xs ys : List α)
    (h : (Tuned.StartupRecent.recent keep n xs).length = n) :
    Tuned.StartupRecent.recent keep n (xs ++ ys) =
      Tuned.StartupRecent.recent keep n xs :=
  Tuned.StartupRecent.recent_ignores_the_rest keep n xs ys h

theorem startup_cleanup_put_off_iff (on : Bool)
    (s : Tuned.StartupRecent.Setting) :
    (Tuned.StartupRecent.enable on s).2 = true ↔
      on = false ∧ s = .mode :=
  Tuned.StartupRecent.put_off_iff on s

/-! ## Start-up: package.el -/

theorem startup_nothing_missing_loads_nothing {α : Type}
    (present installed : α → Bool) (selected : List α)
    (h : ∀ p ∈ selected, present p = true) :
    (Tuned.StartupPackages.new present installed selected).loaded = false :=
  Tuned.StartupPackages.nothing_missing_loads_nothing present installed selected h

theorem startup_same_installs {α : Type} (present installed : α → Bool)
    (selected : List α)
    (sound : ∀ p ∈ selected, present p = true → installed p = true) :
    (Tuned.StartupPackages.new present installed selected).installs =
      (Tuned.StartupPackages.old installed selected).installs :=
  Tuned.StartupPackages.same_installs present installed selected sound

/-! ## Start-up: tree-sitter grammars -/

theorem lazy_languages_same_mapping (es : List Tuned.LazyLanguages.Event) :
    (Tuned.LazyLanguages.run (es ++ [.file])).applied =
        Tuned.LazyLanguages.eagerRun es ∧
      (Tuned.LazyLanguages.run (es ++ [.file])).pending = false :=
  Tuned.LazyLanguages.files_see_the_same_mapping es

/-! ## Terminal editor -/

theorem term_session_iff (s : Tuned.TermSession.Start) :
    Tuned.TermSession.terminal s = true ↔
      s.display = false ∧ s.daemon = false ∧ s.batch = false ∧
        s.zero = false ∧ s.author = true :=
  Tuned.TermSession.terminal_iff s

/-! ## tmux -/

theorem tmux_pane_iff (window inTmux saveOn : Bool) :
    Tuned.TmuxNav.Action.pane ∈ Tuned.TmuxNav.move window inTmux saveOn ↔
      window = false ∧ inTmux = true :=
  Tuned.TmuxNav.pane_iff window inTmux saveOn

theorem tmux_saved_before_leaving (window inTmux : Bool)
    (h : Tuned.TmuxNav.Action.pane ∈ Tuned.TmuxNav.move window inTmux true) :
    Tuned.TmuxNav.move window inTmux true = [.save, .pane] :=
  Tuned.TmuxNav.saved_before_leaving window inTmux h

theorem tmux_paste_is_foreign (ok : Bool) (text out : List Char)
    (last : Option (List Char)) :
    Tuned.TmuxSync.foreign ok text last = some out ↔
      out = text ∧ ok = true ∧ text ≠ [] ∧ last ≠ some text :=
  Tuned.TmuxSync.foreign_iff ok text out last

theorem tmux_edits_are_kept (b : Tuned.TmuxSync.Buffer)
    (h : b.modified = true) : Tuned.TmuxSync.stale b = false :=
  Tuned.TmuxSync.edits_are_kept b h

/-! ## Mode line -/

theorem modeline_parse_ref (branch : List Char) :
    Tuned.Modeline.parseHead (Tuned.Modeline.refPrefix ++ branch) = some branch :=
  Tuned.Modeline.parse_ref branch

theorem modeline_parse_detached (head : List Char)
    (href : Tuned.Modeline.refPrefix.isPrefixOf head = false)
    (hlen : 7 ≤ head.length) :
    Tuned.Modeline.parseHead head = some (head.take 7) ∧
      (head.take 7).length = 7 :=
  Tuned.Modeline.parse_detached head href hlen

theorem modeline_escape_is_drawn_literally (s : List Char) :
    Tuned.Modeline.display (Tuned.Modeline.escape s) = some s :=
  Tuned.Modeline.escape_is_drawn_literally s

theorem modeline_type_name_ts (base : List Char) :
    Tuned.Modeline.typeName (base ++ Tuned.Modeline.tsSuffix) = base :=
  Tuned.Modeline.typeName_ts base

theorem modeline_wider_shows_no_less {a b : Nat} (h : a ≤ b) :
    Tuned.Modeline.branchRoom a ≤ Tuned.Modeline.branchRoom b ∧
      (Tuned.Modeline.showsEncoding a = true →
        Tuned.Modeline.showsEncoding b = true) ∧
      (Tuned.Modeline.showsType a = true → Tuned.Modeline.showsType b = true) :=
  Tuned.Modeline.wider_shows_no_less h

theorem modeline_branch_fits (room : Nat) (branch : List Char) (h : 0 < room) :
    (Tuned.Modeline.cut room branch).length ≤ room ∧
      (branch.length ≤ room → Tuned.Modeline.cut room branch = branch) :=
  Tuned.Modeline.branch_fits room branch h

theorem modeline_state_is_told_apart (e : Tuned.Modeline.Evil)
    (s : Tuned.Modeline.Selection) :
    (Tuned.Modeline.state e s).2 ≠ "" ∧
      ((Tuned.Modeline.state e s).1 = .normal ↔ e = .normal) :=
  Tuned.Modeline.state_is_told_apart e s

theorem modeline_at_most_one_slot {l : Tuned.Modeline.Line}
    (h : Tuned.Modeline.Reachable l) : Tuned.Modeline.slots l ≤ 1 :=
  Tuned.Modeline.at_most_one_slot h

theorem modeline_busy_is_drawn {l : Tuned.Modeline.Line}
    (h : Tuned.Modeline.Reachable l) (busy : l.busy = true) :
    Tuned.Modeline.slots l = 1 :=
  Tuned.Modeline.busy_is_drawn h busy

theorem modeline_own_line_is_kept (l : Tuned.Modeline.Line) (w : Bool)
    (h : l.loc = some (w, .own)) :
    (Tuned.Modeline.shown (Tuned.Modeline.step .toggle l)).2 = .own :=
  Tuned.Modeline.own_line_is_kept l w h

theorem modeline_toggle_twice_restores (l : Tuned.Modeline.Line)
    (hoff : l.on = false) (hidle : l.busy = false)
    (hloc : l.loc = none ∨ l.loc = some (false, .old)) :
    Tuned.Modeline.shown
        (Tuned.Modeline.step .toggle (Tuned.Modeline.step .toggle l)) =
      Tuned.Modeline.shown l :=
  Tuned.Modeline.toggle_twice_restores l hoff hidle hloc

theorem modeline_all_drawn (rest : List Tuned.Modeline.Item) :
    Tuned.Modeline.draw (.str "" :: rest) =
      String.join (rest.map Tuned.Modeline.text) :=
  Tuned.Modeline.all_drawn rest

theorem modeline_blend_between (a b n d : Nat) (hd : 0 < d) (hn : n ≤ d) :
    min a b ≤ Tuned.Modeline.blend a b n d ∧
      Tuned.Modeline.blend a b n d ≤ max a b :=
  Tuned.Modeline.blend_between a b n d hd hn

/-! ## The two configurations behave the same -/

theorem parity_unexplained_nil_iff (a b : Tuned.Parity.Table)
    (allowed : List (String × String)) :
    Tuned.Parity.unexplained a b allowed = [] ↔
      ∀ p, Tuned.Parity.look a p = Tuned.Parity.look b p ∨
        (Tuned.Parity.look a p, Tuned.Parity.look b p) ∈ allowed :=
  Tuned.Parity.unexplained_nil_iff a b allowed

theorem parity_equivalent_iff (a b : Tuned.Parity.Table) :
    Tuned.Parity.unexplained a b [] = [] ↔
      ∀ p, Tuned.Parity.look a p = Tuned.Parity.look b p :=
  Tuned.Parity.equivalent_iff a b

theorem parity_stale_nil_iff (a b : Tuned.Parity.Table)
    (allowed : List (String × String)) :
    Tuned.Parity.stale a b allowed = [] ↔
      ∀ d ∈ allowed, ∃ p, Tuned.Parity.look a p ≠ Tuned.Parity.look b p ∧
        (Tuned.Parity.look a p, Tuned.Parity.look b p) = d :=
  Tuned.Parity.stale_nil_iff a b allowed

/-! ## Splits: where a file from Dired goes -/

theorem window_never_into_a_panel (roles : List Tuned.OpenWindow.Role)
    (room : Bool) (ws : List Tuned.OpenWindow.Win)
    (none_shows : ∀ x ∈ ws, x.shows = false)
    (editing : ∃ w ∈ ws, w.ordinary = true) :
    (∃ w, w.ordinary = true ∧
        Tuned.OpenWindow.choose roles room ws = .show w) ∨
      (∃ p, p.ordinary = true ∧
        Tuned.OpenWindow.choose roles room ws = .beside p) :=
  Tuned.OpenWindow.never_into_a_panel roles room ws none_shows editing

theorem window_point_keeps_its_window (roles : List Tuned.OpenWindow.Role)
    (room : Bool) (ws : List Tuned.OpenWindow.Win)
    (none_shows : ∀ x ∈ ws, x.shows = false)
    (other : ∃ w ∈ ws, w.ordinary = true ∧ w.selected = false)
    {t : Tuned.OpenWindow.Win}
    (h : Tuned.OpenWindow.choose roles room ws = .show t) :
    t.selected = false :=
  Tuned.OpenWindow.point_keeps_its_window roles room ws none_shows other h

theorem window_tools_keep_their_windows (roles : List Tuned.OpenWindow.Role)
    (room : Bool) (ws : List Tuned.OpenWindow.Win)
    (none_shows : ∀ x ∈ ws, x.shows = false)
    (roles_plain : ∀ r ∈ roles, r.respected = false)
    {t : Tuned.OpenWindow.Win}
    (h : Tuned.OpenWindow.choose roles room ws = .show t)
    (tool : t.role.respected = true) (editing : ∃ w ∈ ws, w.ordinary = true) :
    (∀ p, Tuned.OpenWindow.parent ws = some p → p.splits = false) ∧
      ∀ w ∈ ws, w.ordinary = true → w.selected = false →
        w.role.respected = true :=
  Tuned.OpenWindow.tools_keep_their_windows roles room ws none_shows
    roles_plain h tool editing

/-! ## Splits: a tool left in an editing window -/

theorem panel_keeps_what_you_see (f : Tuned.PanelAdopt.Frame) (l : Bool)
    (x : Nat) (h : Tuned.PanelAdopt.view f l = some x)
    (point_elsewhere : ∀ w ∈ f.sources, w.selected = false) :
    Tuned.PanelAdopt.view (Tuned.PanelAdopt.adopt f) l = some x :=
  Tuned.PanelAdopt.panels_keep_what_you_see f l x h point_elsewhere

theorem panel_no_tool_stays (take : Bool → Option Nat → Bool)
    (f : Tuned.PanelAdopt.Frame) :
    ∀ w ∈ (Tuned.PanelAdopt.run take f).sources, w.buf = .file :=
  Tuned.PanelAdopt.no_tool_stays take f

theorem panel_placeholder_only_alone (ws : List Tuned.PanelAdopt.Editing)
    (h : Tuned.PanelAdopt.Left.placeholder ∈ Tuned.PanelAdopt.leftAfter ws) :
    Tuned.PanelAdopt.leftAfter ws = [.placeholder] :=
  Tuned.PanelAdopt.placeholder_only_alone ws h

theorem panel_an_editing_window_stays (ws : List Tuned.PanelAdopt.Editing)
    (h : ws ≠ []) : Tuned.PanelAdopt.leftAfter ws ≠ [] :=
  Tuned.PanelAdopt.an_editing_window_stays ws h

theorem panel_nothing_you_had_is_closed (ws : List Tuned.PanelAdopt.Editing)
    (h : ∃ w ∈ ws, w.hole = false) :
    (Tuned.PanelAdopt.leftAfter ws).length =
      (ws.filter fun w => !w.hole).length :=
  Tuned.PanelAdopt.nothing_you_had_is_closed ws h

/-! ## Quickfix -/

theorem quickfix_close_hides (panel tabs : Bool) (ws : Tuned.Quickfix.Frame) :
    Tuned.Quickfix.visible (Tuned.Quickfix.close' panel tabs ws) = false :=
  Tuned.Quickfix.close'_hides panel tabs ws

theorem quickfix_close_keeps_editing (panel tabs : Bool)
    (ws : Tuned.Quickfix.Frame) (h : ∃ w ∈ ws, w.side = false) :
    ∃ w ∈ Tuned.Quickfix.close' panel tabs ws, w.side = false :=
  Tuned.Quickfix.close'_keeps_editing panel tabs ws h

theorem quickfix_open_one_window (panel : Bool) (ws : Tuned.Quickfix.Frame)
    (h : Tuned.Quickfix.shown ws ≤ 1)
    (oneSlot : ws.countP (Tuned.Quickfix.slot panel) ≤ 1) :
    Tuned.Quickfix.shown (Tuned.Quickfix.open' panel ws) = 1 :=
  Tuned.Quickfix.open'_one_window panel ws h oneSlot

theorem quickfix_open_shows (panel : Bool) (ws : Tuned.Quickfix.Frame) :
    Tuned.Quickfix.visible (Tuned.Quickfix.«open» panel ws) = true :=
  Tuned.Quickfix.open_shows panel ws

theorem quickfix_open_then_close (ws : Tuned.Quickfix.Frame)
    (hide : Tuned.Quickfix.visible ws = false)
    (noSide : ws.any (·.side) = false) :
    Tuned.Quickfix.close false false (Tuned.Quickfix.«open» false ws) =
      .ok ws :=
  Tuned.Quickfix.open_then_close ws hide noSide

theorem quickfix_search_round_trips (search suffix : List Char)
    (noQuote : '"' ∉ suffix) (oneLine : '\n' ∉ search)
    (plain : '\n' ∉ suffix) :
    Tuned.Quickfix.readBack (Tuned.Quickfix.nameOf search ++ suffix) =
      some search :=
  Tuned.Quickfix.search_round_trips search suffix noQuote oneLine plain

theorem quickfix_the_list_is_stepped {α : Type} (list : α)
    (current any : Option α) :
    Tuned.Quickfix.errorBuffer none (some list) current any = some list :=
  Tuned.Quickfix.the_list_is_stepped list current any

end Tuned.Spec
