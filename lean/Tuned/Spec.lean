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
import Tuned.InputMethod
import Tuned.TextWidth
import Tuned.DiredBinary
import Tuned.DiredReveal
import Tuned.IvyOrderless
import Tuned.WrapIndex
import Tuned.CompletionWindow
import Tuned.OverlayMenu
import Tuned.StartupRecent
import Tuned.StartupPackages
import Tuned.LazyLanguages
import Tuned.TermSession
import Tuned.TmuxNav
import Tuned.TmuxSync
import Tuned.Modeline
import Tuned.Parity
import Tuned.OpenWindow
import Tuned.WindowRole
import Tuned.CenterLoader
import Tuned.PanelAdopt
import Tuned.Quickfix
import Tuned.Gblame
import Tuned.TagbarRefresh
import Tuned.PrebuildSlices
import Tuned.LoadPathFilter
import Tuned.GitStatusLazy
import Tuned.OrgBabelOutput
import Tuned.WorkerSeed
import Tuned.AsyncProgram
import Tuned.HelpEntries
import Tuned.JobsAge
import Tuned.GitDiffPath
import Tuned.GitGutter
import Tuned.GitLanding
import Tuned.GitLog
import Tuned.Context
import Tuned.LookupClean
import Tuned.LeanDoc
import Tuned.LeanDocNav
import Tuned.LeanDocFill
import Tuned.LeanDocPrefetch
import Tuned.LeanDocWeb
import Tuned.LeanDocHover
import Tuned.ElispDoc
import Tuned.LeanHighlight
import Tuned.MarkdownMath
import Tuned.LeanJump
import Tuned.LeanLens
import Tuned.LeanLensOmega
import Tuned.LeanSpin
import Tuned.TagbarFlatten
import Tuned.DiredPreview
import Tuned.GitPorcelain
import Tuned.GitShow
import Tuned.SpellLocate
import Tuned.Composition
import Tuned.ModelineBusy
import Tuned.GitStatusFlow
import Tuned.PanelFill
import Tuned.PanelSettle
import Tuned.FunctionKeys
import Tuned.StartupLoads

namespace Tuned.Spec

/-! ## Git blame -/

theorem blame_pad_width (w : Char → Nat) (hw : w ' ' = 1) (text : List Char)
    (columns : Nat) :
    Tuned.Gblame.width w (Tuned.Gblame.pad w text columns) =
      max (Tuned.Gblame.width w text) columns :=
  Tuned.Gblame.pad_width w hw text columns

theorem blame_pad_unique (w : Char → Nat) (hw : w ' ' = 1) (text : List Char)
    (columns n : Nat)
    (h : Tuned.Gblame.width w (text ++ List.replicate n ' ') =
      max (Tuned.Gblame.width w text) columns) :
    text ++ List.replicate n ' ' = Tuned.Gblame.pad w text columns :=
  Tuned.Gblame.pad_unique w hw text columns n h

theorem blame_parse_round_trip (groups : List Tuned.Gblame.Group)
    (h : ∀ g ∈ groups, g.WellFormed) :
    Tuned.Gblame.parse (groups.flatMap Tuned.Gblame.Group.render) =
      (groups.map Tuned.Gblame.Group.record).reverse :=
  Tuned.Gblame.parse_round_trip groups h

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

theorem org_tail_printed (lines : List (List Char)) (count : Nat)
    (hne : lines ≠ []) (h : ∀ line ∈ lines, Tuned.OrgBabelOutput.NoNewline line) :
    Tuned.OrgBabelOutput.tail (Tuned.OrgBabelOutput.printed lines) count =
      lines.drop (lines.length - count) :=
  Tuned.OrgBabelOutput.tail_printed lines count hne h

theorem org_tail_partial (lines : List (List Char)) (part : List Char)
    (count : Nat) (hne : part ≠ []) (hpart : Tuned.OrgBabelOutput.NoNewline part)
    (h : ∀ line ∈ lines, Tuned.OrgBabelOutput.NoNewline line) :
    Tuned.OrgBabelOutput.tail (Tuned.OrgBabelOutput.printed lines ++ part) count =
      (lines ++ [part]).drop ((lines ++ [part]).length - count) :=
  Tuned.OrgBabelOutput.tail_partial lines part count hne hpart h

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

theorem worker_seed_find (known : String → Bool)
    (stampOk : String → Int → Int → Bool)
    (rows : List (List Tuned.WorkerSeed.Value)) (cache : Tuned.WorkerSeed.Cache) (name : String) :
    Tuned.WorkerSeed.find name (Tuned.WorkerSeed.seed known stampOk rows cache).2 =
      (Tuned.WorkerSeed.find name cache).or
        (((rows.filterMap Tuned.WorkerSeed.toRow).find?
          (Tuned.WorkerSeed.supplies known stampOk name)).map Tuned.WorkerSeed.Row.doc) :=
  Tuned.WorkerSeed.find_seed known stampOk rows cache name

theorem worker_seed_count (known : String → Bool)
    (stampOk : String → Int → Int → Bool)
    (rows : List (List Tuned.WorkerSeed.Value)) (cache : Tuned.WorkerSeed.Cache) :
    (Tuned.WorkerSeed.seed known stampOk rows cache).2.entries.length =
      cache.entries.length + (Tuned.WorkerSeed.seed known stampOk rows cache).1 :=
  Tuned.WorkerSeed.seed_count known stampOk rows cache

theorem worker_seed_idempotent (known : String → Bool)
    (stampOk : String → Int → Int → Bool)
    (rows : List (List Tuned.WorkerSeed.Value)) (cache : Tuned.WorkerSeed.Cache) :
    Tuned.WorkerSeed.seed known stampOk rows (Tuned.WorkerSeed.seed known stampOk rows cache).2 =
      (0, (Tuned.WorkerSeed.seed known stampOk rows cache).2) :=
  Tuned.WorkerSeed.seed_idempotent known stampOk rows cache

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

theorem help_collect_mem (reserved : Int → Bool)
    (maps : List (List Tuned.HelpEntries.Binding)) (key : Int) (command : String) :
    (key, command) ∈ Tuned.HelpEntries.collect reserved maps ↔
      Tuned.HelpEntries.runs maps key = some (some command) ∧
        Tuned.HelpEntries.printable key = true ∧ reserved key = false :=
  Tuned.HelpEntries.mem_collect reserved maps key command

theorem help_collect_keys_nodup (reserved : Int → Bool)
    (maps : List (List Tuned.HelpEntries.Binding)) :
    ((Tuned.HelpEntries.collect reserved maps).map Prod.fst).Nodup :=
  Tuned.HelpEntries.collect_keys_nodup reserved maps

theorem help_collect_sorted (reserved : Int → Bool)
    (maps : List (List Tuned.HelpEntries.Binding)) :
    (Tuned.HelpEntries.collect reserved maps).Pairwise (fun a b => a.1 ≤ b.1) :=
  Tuned.HelpEntries.collect_sorted reserved maps

theorem help_collect_shadowed_not_listed :
    Tuned.HelpEntries.collect (fun _ => false)
      [[(103, none)], [(103, some "shared")]] = [] :=
  Tuned.HelpEntries.a_shadowed_command_is_not_listed

/-! ## Composition and timing -/

theorem comp_loader_run_good (events : List Tuned.Composition.Loader.Event) :
    Tuned.Composition.Loader.Good
      (Tuned.Composition.Loader.run Tuned.Composition.Loader.start events) :=
  Tuned.Composition.Loader.run_good events

theorem comp_loader_stop_then_hide_ends (s : Tuned.Composition.Loader.State) :
    (Tuned.Composition.Loader.run s [.stop, .hide]).slot = .idle :=
  Tuned.Composition.Loader.stop_then_hide_ends s

theorem comp_loader_others_do_not_matter (events : List Tuned.Composition.Loader.Event) :
    Tuned.Composition.Loader.view
        (Tuned.Composition.Loader.run Tuned.Composition.Loader.start events) =
      Tuned.Composition.Loader.view
        (Tuned.Composition.Loader.run Tuned.Composition.Loader.start
          (events.filter fun e => !Tuned.Composition.Loader.direct e)) :=
  Tuned.Composition.Loader.other_loaders_do_not_matter events

theorem comp_loader_limit_ends_the_slot :
    Tuned.Composition.Loader.run Tuned.Composition.Loader.start
      [.begin, .show, .limit] = Tuned.Composition.Loader.start :=
  Tuned.Composition.Loader.limit_ends_the_slot

theorem comp_ops_guarded_busy (events : List Tuned.Composition.Loader.OpEvent) :
    Tuned.Composition.Loader.Busy (events.foldl Tuned.Composition.Loader.guardedStep ⟨0, Tuned.Composition.Loader.start⟩) :=
  Tuned.Composition.Loader.guarded_busy events

theorem comp_ops_unguarded_drops :
    let s := [Tuned.Composition.Loader.OpEvent.opStart, .show, .opStart, .opEnd, .hide].foldl
      Tuned.Composition.Loader.unguardedStep ⟨0, Tuned.Composition.Loader.start⟩
    s.pending = 1 ∧ s.loader.slot = .idle :=
  Tuned.Composition.Loader.unguarded_drops_the_loader

theorem comp_shared_indent_freezes_babel :
    let s := Tuned.Composition.SharedClock.run [.babelStart, .indentStart, .indentEnd]
    s.babel = true ∧ s.clock = none :=
  Tuned.Composition.SharedClock.indent_end_freezes_babel

theorem comp_shared_babel_not_animated :
    let s := Tuned.Composition.SharedClock.run [.indentStart, .babelStart]
    s.babel = true ∧ s.clock = some .indent :=
  Tuned.Composition.SharedClock.babel_started_during_indent_is_not_animated

theorem comp_shared_each_animates_while_busy (events : List Tuned.Composition.SharedClock.Event) :
    let s := events.foldl Tuned.Composition.SharedClock.Now.step
      ⟨false, false, false, false⟩
    s.babelTicking = s.babel ∧ s.indentTicking = s.indent :=
  Tuned.Composition.SharedClock.Now.each_animates_while_busy events

theorem comp_results_never_go_back (events : List Tuned.Composition.Results.Event) :
    (Tuned.Composition.Results.run Tuned.Composition.Results.start events).delivered.Pairwise (· > ·) :=
  Tuned.Composition.Results.results_never_go_back events

theorem comp_results_nothing_after_kill (before after : List Tuned.Composition.Results.Event) :
    (Tuned.Composition.Results.run Tuned.Composition.Results.start (before ++ .killBuffer :: after)).delivered =
      (Tuned.Composition.Results.run Tuned.Composition.Results.start before).delivered :=
  Tuned.Composition.Results.nothing_after_kill before after

theorem comp_width_block_is_seen (l : Tuned.Composition.Width.Line) (width : Nat)
    (h : l.block ≤ width) : l.block ≤ min width (Tuned.Composition.Width.loaderEnd l width) :=
  Tuned.Composition.Width.block_is_seen l width h

theorem comp_width_long_names_hide_the_loader (width : Nat) (h : width < 144) :
    ¬ Tuned.Composition.Width.LoaderSeen ⟨13, 32, 80, 5, 18, 2⟩ width :=
  Tuned.Composition.Width.long_names_hide_the_loader width h

theorem comp_width_design_loader_seen (l : Tuned.Composition.Width.Line)
    (width : Nat) (has : 0 < l.loader)
    (h : l.block + 1 + l.mark + l.loader ≤ width) :
    Tuned.Composition.Width.Design.loaderEnd l width ≤ width :=
  Tuned.Composition.Width.Design.loader_seen l width has h

theorem comp_width_design_unchanged_when_it_fits (l : Tuned.Composition.Width.Line) (width : Nat)
    (h : Tuned.Composition.Width.LoaderSeen l width) :
    Tuned.Composition.Width.Design.branchColumns l width = Tuned.Composition.Width.branchColumns l width ∧
      Tuned.Composition.Width.Design.nameColumns l width = Tuned.Composition.Width.nameColumns l width :=
  Tuned.Composition.Width.Design.unchanged_when_it_fits l width h

/-! ## The busy mark and `Narrow` -/

theorem busy_disable_leaves_it_spinning :
    ¬ Tuned.ModelineBusy.Honest (Tuned.ModelineBusy.run Tuned.ModelineBusy.now
      [.enable, .slice false, .disable]) :=
  Tuned.ModelineBusy.disable_leaves_it_spinning

theorem busy_major_mode_spins_for_ever (n : Nat) :
    (Tuned.ModelineBusy.run Tuned.ModelineBusy.now ([.enable, .major, .slice true] ++
      List.replicate n (.slice true))).spinning = true :=
  Tuned.ModelineBusy.major_mode_spins_for_ever n

theorem busy_fixed_honest (events : List Tuned.ModelineBusy.Event) :
    Tuned.ModelineBusy.Honest (Tuned.ModelineBusy.run Tuned.ModelineBusy.fixed events) :=
  Tuned.ModelineBusy.fixed_honest events

theorem busy_fixed_shows_unfinished (b : Tuned.ModelineBusy.Buffer)
    (hl : b.listed = true) (hm : b.mode = true) :
    (Tuned.ModelineBusy.fixed (.slice false) b).spinning = true :=
  Tuned.ModelineBusy.fixed_shows_unfinished b hl hm

theorem busy_marks_all_seen (l : Tuned.ModelineBusy.Line) (width : Nat)
    (has : 0 < Tuned.ModelineBusy.reserved l)
    (h : l.base.block + 1 + l.base.mark + Tuned.ModelineBusy.reserved l ≤ width) :
    Tuned.ModelineBusy.lineEnd l width ≤ width :=
  Tuned.ModelineBusy.all_seen l width has h

theorem busy_marks_unchanged_when_it_fits (l : Tuned.ModelineBusy.Line) (width : Nat)
    (h : Tuned.Composition.Width.LoaderSeen (Tuned.ModelineBusy.joined l) width) :
    Tuned.Composition.Width.Design.branchColumns (Tuned.ModelineBusy.joined l) width
        = Tuned.Composition.Width.branchColumns (Tuned.ModelineBusy.joined l) width ∧
      Tuned.Composition.Width.Design.nameColumns (Tuned.ModelineBusy.joined l) width
        = Tuned.Composition.Width.nameColumns (Tuned.ModelineBusy.joined l) width :=
  Tuned.ModelineBusy.unchanged_when_it_fits l width h

theorem busy_marks_idle_is_today (l : Tuned.ModelineBusy.Line) (width : Nat)
    (hb : l.busy = 0) (hn : l.narrow = 0) :
    Tuned.ModelineBusy.lineEnd l width
      = Tuned.Composition.Width.Design.loaderEnd l.base width :=
  Tuned.ModelineBusy.idle_is_today l width hb hn

theorem busy_lighter_is_cut_off (lighter : Nat) :
    60 < Tuned.Composition.Width.loaderEnd ⟨10, 16, 30, 0, 0, 2⟩ 60 + lighter :=
  Tuned.ModelineBusy.lighter_is_cut_off lighter

/-! ## Parsers and views -/

open Tuned.JobsAge in
theorem jobs_age_fixed_seconds_below_sixty (ms t : Nat) (h : ageShownFixed ms = .seconds t) :
    t < 600 :=
  Tuned.JobsAge.fixed_seconds_below_sixty ms t h

open Tuned.JobsAge in
theorem jobs_age_fixed_minutes_in_range (ms m : Nat) (h : ageShownFixed ms = .minutes m) :
    1 ≤ m ∧ m ≤ 59 :=
  Tuned.JobsAge.fixed_minutes_in_range ms m h

open Tuned.JobsAge in
theorem jobs_age_fixed_hours_at_least_one (ms t : Nat) (h : ageShownFixed ms = .hours t) :
    10 ≤ t :=
  Tuned.JobsAge.fixed_hours_at_least_one ms t h

open Tuned.GitDiffPath in
theorem git_diff_path_diffPath_header (x : Str) (hx : x ≠ []) : diffPath (header x) = some x :=
  Tuned.GitDiffPath.diffPath_header x hx

open Tuned.GitDiffPath in
theorem git_diff_path_diffPath_sound (rest p : Str) (h : diffPath rest = some p) :
    rest = header p ∧ p ≠ [] :=
  Tuned.GitDiffPath.diffPath_sound rest p h

open Tuned.LookupClean in
theorem lookup_trim_trimNew_idempotent (l : Str) : trimNew (trimNew l) = trimNew l :=
  Tuned.LookupClean.trimNew_idempotent l

open Tuned.LookupClean in
theorem lookup_trim_trimNew_is_a_prefix (l : Str) : trimNew l <+: l :=
  Tuned.LookupClean.trimNew_is_a_prefix l

open Tuned.LeanDoc in
theorem lean_doc_tokenAt_sound (toks : List Str) (line : Str) (point : Nat)
    (s : Nat × Nat) (h : tokenAt toks line point = some s) :
    covers toks line point s.1 s.2 = true :=
  Tuned.LeanDoc.tokenAt_sound toks line point s h

open Tuned.LeanDoc in
theorem lean_doc_tokenAt_longest (toks : List Str) (line : Str) (point i j : Nat)
    (h : covers toks line point i j = true) :
    ∃ s, tokenAt toks line point = some s ∧ j - i ≤ s.2 - s.1 :=
  Tuned.LeanDoc.tokenAt_longest toks line point i j h

open Tuned.LeanDoc in
theorem lean_doc_mem_entries (table : List Row) (tok : Str) (here : Cat) (r : Row) :
    r ∈ entries table tok here ↔ r ∈ table ∧ r.token = tok ∧ r.doc ≠ "" :=
  Tuned.LeanDoc.mem_entries table tok here r

open Tuned.LeanDoc in
theorem lean_doc_basic_then_here (table : List Row) (tok : Str) (here : Cat) :
    ∃ g a b, entries table tok here = g ++ (a ++ b) ∧
      (∀ r ∈ g, r.cat = .basic) ∧
      (∀ r ∈ a, r.cat = here ∧ r.cat ≠ .basic) ∧
      (∀ r ∈ b, r.cat ≠ here ∧ r.cat ≠ .basic) :=
  Tuned.LeanDoc.basic_then_here table tok here

open Tuned.LeanDoc in
theorem lean_doc_basic_is_first (table : List Row) (tok : Str) (here : Cat)
    (r : Row) (h : r ∈ table) (hc : r.cat = .basic) (ht : r.token = tok)
    (hd : r.doc ≠ "") :
    ∃ first, (entries table tok here).head? = some first ∧ first.cat = .basic :=
  Tuned.LeanDoc.basic_is_first table tok here r h hc ht hd

open Tuned.LeanDoc in
theorem lean_doc_run_ok (es : List Event) : Ok (run es) :=
  Tuned.LeanDoc.run_ok es

open Tuned.LeanDocNav in
theorem lean_doc_nav_back_undoes_follow (has : Ver → Tok → Bool) (s : State)
    (p : Page) (tok : Tok) (point : Nat) (hp : s.cur = some p)
    (h : has p.ver tok = true) (hne : tok ≠ p.tok) :
    step has (step has s (.follow tok point)) .goBack =
      ⟨some { p with point := point }, s.back, none⟩ :=
  Tuned.LeanDocNav.back_undoes_follow has s p tok point hp h hne

open Tuned.LeanDocNav in
theorem lean_doc_nav_follows_then_backs (has : Ver → Tok → Bool)
    (path : List (Tok × Nat)) (s : State) (p : Page) (hp : s.cur = some p)
    (h : Leads has p.ver p.tok path) (hn : path ≠ []) :
    ∃ q, backs has path.length (follows has s path) = ⟨some q, s.back, none⟩ ∧
      q.ver = p.ver ∧ q.tok = p.tok :=
  Tuned.LeanDocNav.follows_then_backs has path s p hp h hn

open Tuned.LeanDocNav in
theorem lean_doc_nav_overtaken_answer_is_dropped (has : Ver → Tok → Bool)
    (s : State) (p : Page) (hp : s.cur = some p) (tok : Tok) (point : Nat)
    (v : Ver) (old : Tok) :
    step has (step has s (.follow tok point)) (.arrive v old) =
      step has s (.follow tok point) :=
  Tuned.LeanDocNav.overtaken_answer_is_dropped has s p hp tok point v old

open Tuned.LeanDocNav in
theorem lean_doc_nav_run_ok (has : Ver → Tok → Bool) (es : List Event) :
    Ok has (run has es) :=
  Tuned.LeanDocNav.run_ok has es

open Tuned.LeanDocFill in
theorem lean_doc_fill_no_line_is_lost (ls : List Line) :
    (join ls).flatMap (·.parts) = ls :=
  Tuned.LeanDocFill.no_line_is_lost ls

open Tuned.LeanDocFill in
theorem lean_doc_fill_only_text_is_joined (ls : List Line) :
    ∀ b ∈ join ls, ∀ first rest, b.parts = first :: rest →
      (∀ l ∈ rest, l.mark = .text) ∧ (rest ≠ [] → opens first.mark = true) :=
  Tuned.LeanDocFill.only_text_is_joined ls

open Tuned.LeanDocFill in
theorem lean_doc_fill_colon_keeps_the_break (s : State) (l : Line) (b : Block)
    (rest : List Block) (hf : s.fenced = false) (hl : l.mark ≠ .fence)
    (hd : s.done = b :: rest) (hc : b.parts.head?.any colon = true) :
    step s l = ⟨false, ⟨l.mark, [l]⟩ :: b :: rest⟩ :=
  Tuned.LeanDocFill.colon_keeps_the_break s l b rest hf hl hd hc

open Tuned.LeanDocFill in
theorem lean_doc_fill_nothing_joinable_is_left (ls : List Line) :
    Apart (scan ls).done :=
  Tuned.LeanDocFill.nothing_joinable_is_left ls

open Tuned.LeanDocPrefetch Tuned.LeanDoc in
theorem lean_doc_prefetch_visit_is_silent (p : PState) (v : Ver) (i : Bool) :
    let q := pstep p (.visit v i)
    q.s.shown = p.s.shown ∧ q.s.waiting = p.s.waiting ∧
      q.s.asked = p.s.asked ∧ q.s.cached = p.s.cached :=
  Tuned.LeanDocPrefetch.visit_is_silent p v i

open Tuned.LeanDocPrefetch Tuned.LeanDoc in
theorem lean_doc_prefetch_uninstalled_is_left_alone (p : PState) (v : Ver) :
    pstep p (.visit v false) = p :=
  Tuned.LeanDocPrefetch.uninstalled_is_left_alone p v

open Tuned.LeanDocPrefetch Tuned.LeanDoc in
theorem lean_doc_prefetch_run_ok (es : List PEvent) : Ok (prun es).s :=
  Tuned.LeanDocPrefetch.prun_ok es

open Tuned.LeanDocPrefetch Tuned.LeanDoc in
theorem lean_doc_prefetch_tried_at_most_once (es : List PEvent) (p : PState)
    (v : Ver) (i : Bool) (h : v ∈ p.tried) :
    pstep (es.foldl pstep p) (.visit v i) = es.foldl pstep p :=
  Tuned.LeanDocPrefetch.tried_at_most_once es p v i h

open Tuned.LeanDocPrefetch in
theorem lean_doc_table_changes_keep_the_name (w : World) (cs : List Change) :
    name (cs.foldl Tuned.LeanDocPrefetch.apply w) = name w :=
  Tuned.LeanDocPrefetch.changes_keep_the_name w cs

open Tuned.LeanDocPrefetch in
theorem lean_doc_table_written_stays_found (w : World) (cs : List Change) :
    let after := cs.foldl Tuned.LeanDocPrefetch.apply
      (Tuned.LeanDocPrefetch.apply w .write)
    name after ∈ after.tables :=
  Tuned.LeanDocPrefetch.written_stays_found w cs

open Tuned.LeanDocWeb in
theorem lean_doc_web_only_safe_places (index : Release → String → Option String)
    (t : Target) :
    (∃ place, index t.release t.kind = some place ∧ safe place = true ∧
        url index t = root t.release ++ place) ∨
      url index t = root t.release ++ "Tactic-Proofs/Tactic-Reference/" ∨
      url index t = root t.release ++ "" :=
  Tuned.LeanDocWeb.only_safe_places index t

open Tuned.LeanDocWeb in
theorem lean_doc_web_press_then_arrived (index : Release → String → Option String)
    (s : State) (t : Target) (h : t.release ∉ s.cached) :
    let s' := step index (step index s (.press t)) (.arrived t.release)
    s'.opened = url index t :: s.opened ∧ s'.waiting = none :=
  Tuned.LeanDocWeb.press_then_arrived index s t h

open Tuned.LeanDocWeb in
theorem lean_doc_web_press_then_failed (index : Release → String → Option String)
    (s : State) (t : Target) (h : t.release ∉ s.cached) :
    let s' := step index (step index s (.press t)) (.failed t.release)
    s'.opened = root t.release :: s.opened ∧ s'.cached = s.cached :=
  Tuned.LeanDocWeb.press_then_failed index s t h

open Tuned.LeanDocWeb in
theorem lean_doc_web_run_ok (index : Release → String → Option String)
    (es : List Event) : Ok (run index es) :=
  Tuned.LeanDocWeb.run_ok index es

open Tuned.LeanDocWeb in
theorem lean_doc_web_shown_is_url_or_root (index : Release → String → Option String)
    (s : State) (t : Target) :
    shown index s t = url index t ∨ shown index s t = root t.release :=
  Tuned.LeanDocWeb.shown_is_url_or_root index s t

open Tuned.LeanDocWeb in
theorem lean_doc_web_press_opens_shown (index : Release → String → Option String)
    (s : State) (t : Target) (h : t.release ∈ s.cached) :
    (step index s (.press t)).opened = shown index s t :: s.opened :=
  Tuned.LeanDocWeb.press_opens_shown index s t h

open Tuned.LeanDocWeb in
theorem lean_doc_web_answer_extends_shown (index : Release → String → Option String)
    (s : State) (t : Target) (h : t.release ∉ s.cached) :
    (∃ rest, (step index (step index s (.press t)) (.arrived t.release)).opened =
        (shown index s t ++ rest) :: s.opened) ∧
      (step index (step index s (.press t)) (.failed t.release)).opened =
        shown index s t :: s.opened :=
  Tuned.LeanDocWeb.answer_extends_shown index s t h

open Tuned.LeanDocWeb in
theorem lean_doc_web_shown_stays_a_prefix (index : Release → String → Option String)
    (s : State) (es : List Event) (t : Target) :
    ∃ rest, shown index (es.foldl (step index) s) t = shown index s t ++ rest :=
  Tuned.LeanDocWeb.shown_stays_a_prefix index s es t

open Tuned.LeanDocHover in
theorem lean_doc_hover_summary_sentence (limit : Nat) (cs : List Char) (n : Nat)
    (h : firstEnd false cs = some n) (hn : n ≤ limit) :
    summary limit cs = cs.take n ∧
      (summary limit cs).getLast? = some '.' ∧
      ticks (summary limit cs) % 2 = 0 :=
  Tuned.LeanDocHover.summary_sentence limit cs n h hn

open Tuned.LeanDocHover in
theorem lean_doc_hover_summary_short (limit : Nat) (cs : List Char) :
    (summary limit cs).length ≤ limit + 1 ∧
      ((∃ n, n ≤ limit ∧ summary limit cs = cs.take n) ∨
        summary limit cs = cs.take limit ++ ['…']) :=
  Tuned.LeanDocHover.summary_short limit cs

open Tuned.LeanDocHover in
theorem lean_doc_hover_mute_hides {α : Type} [DecidableEq α] (w : α) :
    (mute (some w) (some w)).1 = false :=
  Tuned.LeanDocHover.mute_hides w

open Tuned.LeanDocHover in
theorem lean_doc_hover_mute_forgets {α : Type} [DecidableEq α] (m w : α)
    (h : m ≠ w) : mute (some m) (some w) = (true, none) :=
  Tuned.LeanDocHover.mute_forgets m w h

open Tuned.LeanDocHover in
theorem lean_doc_hover_mute_nowhere {α : Type} [DecidableEq α]
    (m : Option α) : mute m none = (false, none) :=
  Tuned.LeanDocHover.mute_nowhere m

open Tuned.LeanDocHover in
theorem lean_doc_hover_mute_shows_only_a_word {α : Type} [DecidableEq α]
    (m word : Option α) (h : (mute m word).1 = true) : word ≠ none :=
  Tuned.LeanDocHover.mute_shows_only_a_word m word h

open Tuned.LeanDocHover in
theorem lean_doc_hover_echo_never_a_popup (graphic posframe : Bool) :
    usesPopup .echo graphic posframe = false :=
  Tuned.LeanDocHover.echo_never_a_popup graphic posframe

open Tuned.LeanDocHover in
theorem lean_doc_hover_popup_needs_all (style : Style) (graphic posframe : Bool)
    (h : usesPopup style graphic posframe = true) :
    style = .popup ∧ graphic = true ∧ posframe = true :=
  Tuned.LeanDocHover.popup_needs_all style graphic posframe h

open Tuned.LeanDocHover in
theorem lean_doc_hover_check_coherent {α : Type} [DecidableEq α]
    (s : State α) (now : Option α) (a : α)
    (h : (step s (.check now)).shown = some a) : now = some a :=
  Tuned.LeanDocHover.check_coherent s now a h

open Tuned.LeanDocHover in
theorem lean_doc_hover_command_coherent {α : Type} [DecidableEq α]
    (s : State α) (now : Option α) (a : α)
    (h : (step s (.command now)).shown = some a) : now = some a :=
  Tuned.LeanDocHover.command_coherent s now a h

open Tuned.LeanDocHover in
theorem lean_doc_hover_shows_only_from_a_rest {α : Type} [DecidableEq α]
    (s : State α) (e : Event α) (a : α) (hn : s.shown = none)
    (h : (step s e).shown = some a) :
    e = .rest s.gen (some a) ∧ s.pending = true :=
  Tuned.LeanDocHover.shows_only_from_a_rest s e a hn h

open Tuned.LeanDocHover in
theorem lean_doc_hover_waits_only_while_hidden {α : Type} [DecidableEq α]
    (es : List (Event α)) : Ok (run es) :=
  Tuned.LeanDocHover.run_ok es

open Tuned.LeanDocHover in
theorem lean_doc_hover_stale_rest_does_nothing {α : Type} [DecidableEq α]
    (s : State α) (g : Nat) (found : Option α) (h : g ≠ s.gen) :
    step s (.rest g found) = s :=
  Tuned.LeanDocHover.stale_rest_does_nothing s g found h

open Tuned.LeanDocHover in
theorem lean_doc_hover_same_place_keeps {α : Type} [DecidableEq α]
    (s : State α) (a : α) (h : s.shown = some a) :
    step s (.command (some a)) = s ∧ step s (.check (some a)) = s :=
  Tuned.LeanDocHover.same_place_keeps s a h

open Tuned.LeanDocHover in
theorem lean_doc_hover_moved_popup_comes_back {α : Type} [DecidableEq α]
    (s : State α) (a b : α) (now : Option α) (h : s.shown = some a)
    (hm : now ≠ some a) (hs : s.spent = false) :
    let t := step s (.check now)
    t.shown = none ∧ (step t (.rest t.gen (some b))).shown = some b :=
  Tuned.LeanDocHover.moved_popup_comes_back s a b now h hm hs

open Tuned.LeanDocHover in
theorem lean_doc_hover_no_loop {α : Type} [DecidableEq α]
    (es : List (Event α)) (h : ∀ e ∈ es, isCommand e = false) (s : State α) :
    appearances s es ≤ budget s ∧ budget s ≤ 2 :=
  Tuned.LeanDocHover.appearances_bounded es h s

open Tuned.LeanHighlight in
theorem lean_highlight_colored_whole (known : List Char → Bool) (cs w : List Char)
    (h : w ∈ colored known cs) :
    ∃ r ∈ runs cs, r = (true, w) ∧ w ≠ [] ∧ (∀ c ∈ w, nameChar c = true) :=
  Tuned.LeanHighlight.colored_whole known cs w h

open Tuned.LeanHighlight in
theorem lean_highlight_colored_iff (known : List Char → Bool) (cs w : List Char)
    (hr : (true, w) ∈ runs cs) : w ∈ colored known cs ↔ known w = true :=
  Tuned.LeanHighlight.colored_iff known cs w hr

open Tuned.LeanHighlight in
theorem lean_highlight_runs_alternate (cs : List Char) : Alternate (runs cs) :=
  Tuned.LeanHighlight.runs_alternate cs

open Tuned.LeanHighlight in
theorem lean_highlight_runs_flatten (cs : List Char) :
    ((runs cs).map (·.2)).flatten = cs :=
  Tuned.LeanHighlight.runs_flatten cs

open Tuned.TagbarFlatten in
theorem tagbar_new_is_in_order (index : List Entry) : newFlat index = inOrder index :=
  Tuned.TagbarFlatten.new_is_in_order index

open Tuned.DiredPreview in
theorem dired_preview_clip_length_le (lines : List (List Char)) (limit : Nat) :
    (clip lines limit).length ≤ limit :=
  Tuned.DiredPreview.clip_length_le lines limit

open Tuned.DiredPreview in
theorem dired_preview_clip_keeps_prefix {lines : List (List Char)} {limit : Nat}
    (hpos : 0 < limit) :
    (clip lines limit).take (limit - 1) = lines.take (limit - 1) :=
  Tuned.DiredPreview.clip_keeps_prefix hpos

open Tuned.GitPorcelain in
theorem git_porcelain_subjectTabs_exact (hash refs subj : Str) (hne : hash ≠ [])
    (hhex : ∀ c ∈ hash, isHex c = true) (hrefs : ∀ c ∈ refs, c ≠ '\t') :
    subjectTabs (hash ++ '\t' :: (refs ++ '\t' :: subj)) = subj :=
  Tuned.GitPorcelain.subjectTabs_exact hash refs subj hne hhex hrefs

open Tuned.GitShow in
theorem git_show_splitDiff_partition (lines : List (List Char)) :
    (splitDiff lines).1 ++ (splitDiff lines).2.flatten = lines :=
  Tuned.GitShow.splitDiff_partition lines

open Tuned.GitShow in
theorem git_show_splitDiff_header_has_no_hunk (lines : List (List Char)) :
    ∀ line ∈ (splitDiff lines).1, isHunk line = false :=
  Tuned.GitShow.splitDiff_header_has_no_hunk lines

open Tuned.SpellLocate in
theorem spell_search_sound (pred : Nat → Bool) (w : Str) (start stop p : Nat)
    (h : search pred w start stop = some p) :
    start ≤ p ∧ p + w.length ≤ stop ∧ pred p = true :=
  Tuned.SpellLocate.search_sound pred w start stop p h

open Tuned.SpellLocate in
theorem spell_fixed_keeps_symbol_matches (text w : Str) (start stop p : Nat)
    (h : search (boundedAt isSym text w) w start stop = some p) :
    locateFixed text w start stop = some p :=
  Tuned.SpellLocate.fixed_keeps_symbol_matches text w start stop p h

/-! ## The Git status buffer -/

theorem git_load_renders_only_move_forward (events : List Tuned.GitStatusFlow.Load.Event) :
    (events.foldl Tuned.GitStatusFlow.Load.step
      Tuned.GitStatusFlow.Load.start).rendered.Pairwise (· > ·) :=
  Tuned.GitStatusFlow.Load.renders_only_move_forward events

theorem git_quiet_means_current (events : List Tuned.GitStatusFlow.Label.Event)
    (hw : (Tuned.GitStatusFlow.Label.run true events).writes = 0)
    (hl : (Tuned.GitStatusFlow.Label.run true events).loading = none) :
    (Tuned.GitStatusFlow.Label.run true events).view =
        (Tuned.GitStatusFlow.Label.run true events).done ∧
      (Tuned.GitStatusFlow.Label.run true events).label = .off :=
  Tuned.GitStatusFlow.Label.quiet_means_current events hw hl

theorem git_busy_queue_keeps_its_label (events : List Tuned.GitStatusFlow.Label.Event)
    (hw : 0 < (Tuned.GitStatusFlow.Label.run true events).writes)
    (hl : (Tuned.GitStatusFlow.Label.run true events).loading = none) :
    (Tuned.GitStatusFlow.Label.run true events).label = .queue :=
  Tuned.GitStatusFlow.Label.busy_queue_keeps_its_label events hw hl

theorem git_old_refresh_keeps_the_wrong_label :
    let s := Tuned.GitStatusFlow.Label.run false [.write, .refresh, .render]
    s.writes = 1 ∧ s.loading = none ∧ s.label = .refreshing :=
  Tuned.GitStatusFlow.Label.old_refresh_keeps_the_wrong_label

theorem git_every_buffer_watches_its_own (roots : List Nat) :
    (∀ b ∈ roots.foldl Tuned.GitStatusFlow.Buffers.openRepo [], b.watch = b.root) ∧
      ((roots.foldl Tuned.GitStatusFlow.Buffers.openRepo []).map (·.root)).Nodup :=
  Tuned.GitStatusFlow.Buffers.every_buffer_watches_its_own roots

theorem git_old_buffer_watches_the_other :
    [1, 2].foldl Tuned.GitStatusFlow.Buffers.oldOpen none = some ⟨2, 1⟩ :=
  Tuned.GitStatusFlow.Buffers.old_watches_the_other_repository

/-! ## A panel that fills the frame -/

theorem panel_no_tool_in_a_source_window (pick :
    Tuned.PanelSettle.Win → Tuned.PanelSettle.Buf)
    (frame : List Tuned.PanelSettle.Win) :
    ∀ w ∈ Tuned.PanelSettle.settle pick frame,
      Tuned.PanelSettle.stray w = false :=
  Tuned.PanelSettle.no_tool_in_a_source_window pick frame

theorem panel_only_panels_are_marked (pick :
    Tuned.PanelSettle.Win → Tuned.PanelSettle.Buf)
    (frame : List Tuned.PanelSettle.Win) :
    ∀ w ∈ Tuned.PanelSettle.settle pick frame,
      w.marked = true → w.side = true ∨ w.filled = true :=
  Tuned.PanelSettle.only_panels_are_marked pick frame

theorem panel_a_source_window_stays (pick :
    Tuned.PanelSettle.Win → Tuned.PanelSettle.Buf)
    (frame : List Tuned.PanelSettle.Win)
    (h : (frame.map Tuned.PanelSettle.disown).any
      Tuned.PanelSettle.editing = true) :
    (Tuned.PanelSettle.settle pick frame).any
      Tuned.PanelSettle.editing = true :=
  Tuned.PanelSettle.a_source_window_stays pick frame h

theorem panel_fill_keeps_the_last_file (events : List Tuned.PanelFill.Event) :
    Tuned.PanelFill.target
        (events.foldl (Tuned.PanelFill.step true) Tuned.PanelFill.start) =
      Tuned.PanelFill.lastVisit 0 events :=
  Tuned.PanelFill.keeps_the_last_file events

theorem panel_fill_one_toggle_back (s : Tuned.PanelFill.State) (h : s.mode ≠ .open') :
    (Tuned.PanelFill.step true s .toggle).mode = .open' :=
  Tuned.PanelFill.one_toggle_brings_the_panels_back s h

theorem panel_fill_old_drops_the_file :
    ([.maximize, .visit 1, .toggle].foldl (Tuned.PanelFill.step false)
      Tuned.PanelFill.start).file = 0 :=
  Tuned.PanelFill.old_drops_the_visited_file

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

/-! ## Completion menu over the text -/

theorem completion_covered_line_width (text : List Char) (column : Nat)
    (row : List Char) :
    Tuned.TextWidth.textWidth (Tuned.OverlayMenu.compose text column row)
      = max (Tuned.TextWidth.textWidth text)
          (column + Tuned.TextWidth.textWidth row) :=
  Tuned.OverlayMenu.compose_width text column row

theorem completion_row_at_column (text : List Char) (column : Nat)
    (row : List Char) :
    ∃ before after,
      Tuned.OverlayMenu.compose text column row = before ++ row ++ after ∧
        Tuned.TextWidth.textWidth before = column ∧
        Tuned.TextWidth.cutColumns text column <+: before :=
  Tuned.OverlayMenu.compose_row_at_column text column row

theorem completion_draw_moves_nothing (column first : Nat)
    (lines rows : List (List Char)) (h : first + rows.length ≤ lines.length) :
    (Tuned.OverlayMenu.draw column first lines rows).length = lines.length :=
  Tuned.OverlayMenu.draw_moves_nothing column first lines rows h

theorem completion_draw_keeps_the_rest (column first : Nat)
    (lines rows : List (List Char)) (h : first + rows.length ≤ lines.length) :
    (Tuned.OverlayMenu.draw column first lines rows).drop (first + rows.length)
      = lines.drop (first + rows.length) :=
  Tuned.OverlayMenu.draw_after column first lines rows h

theorem completion_side_fits (wanted row below : Int) (hr : 0 ≤ row)
    (hb : 0 ≤ below) (hw : 0 < wanted) (room : 0 < row ∨ 0 < below) :
    (Tuned.OverlayMenu.side wanted row below).2 ≤
      if (Tuned.OverlayMenu.side wanted row below).1 then row else below :=
  Tuned.OverlayMenu.side_fits wanted row below hr hb hw room

theorem completion_expand_has_no_tab (tab column : Nat)
    (text : List Tuned.OverlayMenu.Seen) :
    '\t' ∉ Tuned.OverlayMenu.expand tab column text :=
  Tuned.OverlayMenu.expand_has_no_tab tab column text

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

theorem tagbar_refresh_is_fresh (s : Tuned.TagbarRefresh.State)
    (i : Tuned.TagbarRefresh.Input) (h : Tuned.TagbarRefresh.Consistent s) :
    (Tuned.TagbarRefresh.step s i).1 = Tuned.TagbarRefresh.fresh i :=
  Tuned.TagbarRefresh.step_is_fresh s i h

theorem tagbar_history_ends_fresh (history : List Tuned.TagbarRefresh.Input)
    (last : Tuned.TagbarRefresh.Input) :
    Tuned.TagbarRefresh.run Tuned.TagbarRefresh.start (history ++ [last]) =
      Tuned.TagbarRefresh.fresh last :=
  Tuned.TagbarRefresh.run_ends_fresh history last

theorem tagbar_redraws_iff_changed (s : Tuned.TagbarRefresh.State)
    (i : Tuned.TagbarRefresh.Input) :
    (Tuned.TagbarRefresh.step s i).2 = true ↔ s.drawn ≠ some i.key :=
  Tuned.TagbarRefresh.redraws_iff_changed s i

theorem tagbar_index_current (c : Tuned.TagbarRefresh.Cache)
    (s : Tuned.TagbarRefresh.Source)
    (h : s.large = false ∨ s.modified = false) :
    Tuned.TagbarRefresh.read c s = some s.text :=
  Tuned.TagbarRefresh.read_current c s h

theorem tagbar_index_asked (c : Tuned.TagbarRefresh.Cache)
    (s : Tuned.TagbarRefresh.Source) (h : s.asked = true) :
    Tuned.TagbarRefresh.read c s = some s.text :=
  Tuned.TagbarRefresh.read_asked c s h

theorem tagbar_large_edit_not_scanned (old : Nat)
    (s : Tuned.TagbarRefresh.Source) (hl : s.large = true)
    (hm : s.modified = true) (ha : s.asked = false) :
    Tuned.TagbarRefresh.read (some old) s = some old :=
  Tuned.TagbarRefresh.large_edit_not_scanned old s hl hm ha

theorem blame_complete_porcelain (commit : List Char → Tuned.Gblame.Commit)
    (groups : List Tuned.Gblame.Group)
    (shape : ∀ g ∈ groups, g.Porcelain commit)
    (once : ∀ g ∈ groups, ∃ d ∈ groups, d.hash = g.hash ∧ d.time.isSome) :
    Tuned.Gblame.complete (groups.map Tuned.Gblame.Group.record).reverse =
      ((groups.map (Tuned.Gblame.Group.withDetails commit)).map
        Tuned.Gblame.Group.record).reverse :=
  Tuned.Gblame.complete_porcelain commit groups shape once

theorem blame_cache_changes_nothing (format : Tuned.Gblame.Record → String)
    (records : List Tuned.Gblame.Record)
    (same : ∀ a ∈ records, ∀ b ∈ records, a.hash = b.hash → format a = format b) :
    Tuned.Gblame.cachedMap format [] records = records.map format :=
  Tuned.Gblame.cachedMap_eq format records [] same (by simp)

theorem blame_leader_settles (source blame : Tuned.Gblame.View)
    (selected : Tuned.Gblame.Side) :
    Tuned.Gblame.leader (some (source, blame)) source blame selected = none :=
  Tuned.Gblame.leader_settles source blame selected

theorem blame_leader_blame_moved (s b blame : Tuned.Gblame.View)
    (selected : Tuned.Gblame.Side) (same : b.window = blame.window)
    (moved : b ≠ blame) :
    Tuned.Gblame.leader (some (s, b)) s blame selected = some .blame :=
  Tuned.Gblame.leader_blame_moved s b blame selected same moved

theorem blame_leader_source_moved (s b source : Tuned.Gblame.View)
    (selected : Tuned.Gblame.Side) (moved : s ≠ source) :
    Tuned.Gblame.leader (some (s, b)) source b selected = some .source :=
  Tuned.Gblame.leader_source_moved s b source selected moved

theorem blame_leader_new_window (s b source blame : Tuned.Gblame.View)
    (selected : Tuned.Gblame.Side) (new : b.window ≠ blame.window) :
    Tuned.Gblame.leader (some (s, b)) source blame selected = some .source :=
  Tuned.Gblame.leader_new_window s b source blame selected new

theorem blame_header_level (p : Tuned.Gblame.Parameter) (own blameOwn : Bool) :
    Tuned.Gblame.hasHeader (Tuned.Gblame.mirror (Tuned.Gblame.hasHeader p own))
      blameOwn = Tuned.Gblame.hasHeader p own :=
  Tuned.Gblame.header_level p own blameOwn

theorem blame_rows_level (natural : Nat) (heights : List Nat)
    (enough : ∀ h ∈ heights, h = 0 ∨ natural ≤ h) (n : Nat) :
    Tuned.Gblame.offset (heights.map (Tuned.Gblame.blameRow natural)) n =
      Tuned.Gblame.offset heights n :=
  Tuned.Gblame.rows_level natural heights enough n

theorem git_status_lazy_shows_as_eager (n : Nat)
    (events : List Tuned.GitStatusLazy.Event) (f : Tuned.GitStatusLazy.File)
    (hf : f ∈ events.foldl Tuned.GitStatusLazy.step (Tuned.GitStatusLazy.start n))
    (diff : List String) :
    Tuned.GitStatusLazy.shown f diff = Tuned.GitStatusLazy.shownEager f diff :=
  Tuned.GitStatusLazy.shows_as_eager n events f hf diff

theorem git_status_lazy_skips_folded (needed : List Nat) (i : Nat)
    (files : List Tuned.GitStatusLazy.File)
    (quiet : ∀ f ∈ files, f.expanded = false ∧ f.loaded = false)
    (unneeded : ∀ j, i ≤ j → needed.contains j = false) :
    Tuned.GitStatusLazy.redraw needed i files = files :=
  Tuned.GitStatusLazy.refresh_skips_folded needed i files quiet unneeded

theorem git_status_line_walk (text : List Char) (prev : Nat)
    (positions : List Nat) (h : Tuned.GitStatusLazy.Ascending prev positions) :
    Tuned.GitStatusLazy.walk text prev (Tuned.GitStatusLazy.lineOf text prev)
        positions = positions.map (Tuned.GitStatusLazy.lineOf text) :=
  Tuned.GitStatusLazy.walk_lineOf text prev positions h

theorem load_path_filter_finds_the_same {Dir : Type}
    (stable listed present : Dir → Bool) (path : List Dir)
    (honest : ∀ d ∈ path, stable d = true → present d = true → listed d = true) :
    (Tuned.LoadPathFilter.filter stable listed path).find? present =
      path.find? present :=
  Tuned.LoadPathFilter.finds_the_same stable listed present path honest

theorem prebuild_slices_lose_nothing {α : Type} (extras : List Nat)
    (pending : List α) :
    (Tuned.PrebuildSlices.run extras pending).1 ++
      (Tuned.PrebuildSlices.run extras pending).2 = pending :=
  Tuned.PrebuildSlices.run_partitions extras pending

theorem prebuild_slices_finish {α : Type} (extras : List Nat)
    (pending : List α) (enough : pending.length ≤ extras.length) :
    (Tuned.PrebuildSlices.run extras pending).2 = [] :=
  Tuned.PrebuildSlices.run_finishes extras pending enough

/-! ## F5 – F9, one key per tool -/

theorem fkeys_reach_their_commands {Key Cmd : Type}
    (above : List (Key → Option Cmd)) (global : Key → Option Cmd) (k : Key)
    (free : ∀ m ∈ above, m k = none) :
    Tuned.FunctionKeys.lookup above global k = global k :=
  Tuned.FunctionKeys.lookup_reaches_global above global k free

theorem fkeys_open (home : Tuned.FunctionKeys.Tool → Tuned.FunctionKeys.Side) (crowded : Bool) (t : Tuned.FunctionKeys.Tool)
    (ws : Tuned.FunctionKeys.Frame)
    (closed : Tuned.FunctionKeys.shows t ws = false) :
    Tuned.FunctionKeys.shows t (Tuned.FunctionKeys.press home crowded t ws) = true :=
  Tuned.FunctionKeys.press_opens home crowded t ws closed

theorem fkeys_hide (home : Tuned.FunctionKeys.Tool → Tuned.FunctionKeys.Side) (crowded : Bool) (t : Tuned.FunctionKeys.Tool)
    (ws : Tuned.FunctionKeys.Frame)
    (up : Tuned.FunctionKeys.shows t ws = true) :
    Tuned.FunctionKeys.shows t (Tuned.FunctionKeys.press home crowded t ws) = false :=
  Tuned.FunctionKeys.press_hides home crowded t ws up

theorem fkeys_toggle (home : Tuned.FunctionKeys.Tool → Tuned.FunctionKeys.Side) (crowded : Bool) (t : Tuned.FunctionKeys.Tool)
    (ws : Tuned.FunctionKeys.Frame) :
    Tuned.FunctionKeys.shows t (Tuned.FunctionKeys.press home crowded t ws) = !Tuned.FunctionKeys.shows t ws :=
  Tuned.FunctionKeys.press_toggles home crowded t ws

theorem fkeys_open_at_home (home : Tuned.FunctionKeys.Tool → Tuned.FunctionKeys.Side) (crowded : Bool) (t : Tuned.FunctionKeys.Tool)
    (ws : Tuned.FunctionKeys.Frame)
    (closed : Tuned.FunctionKeys.shows t ws = false) :
    Tuned.FunctionKeys.panelShows (home t) t (Tuned.FunctionKeys.press home crowded t ws) = true :=
  Tuned.FunctionKeys.press_opens_at_home home crowded t ws closed

theorem fkeys_keep_other_windows (home : Tuned.FunctionKeys.Tool → Tuned.FunctionKeys.Side) (crowded : Bool) (t : Tuned.FunctionKeys.Tool)
    (ws : Tuned.FunctionKeys.Frame)
    (w : Tuned.FunctionKeys.Win) (mem : w ∈ ws) (plain : w.panel = false)
    (other : w.tool ≠ some t) :
    { w with max := false } ∈ Tuned.FunctionKeys.press home crowded t ws :=
  Tuned.FunctionKeys.press_keeps home crowded t ws w mem plain other

theorem load_path_filter_finishes (loaded : Bool) (fuel : Nat) :
    Tuned.LoadPathFilter.depth true loaded (fuel + 2) true = some 1 :=
  Tuned.LoadPathFilter.guarded_finishes loaded fuel

/-! ## What a start must not load -/

theorem startup_never_compiles (es : List Tuned.StartupLoads.Event) :
    (Tuned.StartupLoads.run .both es).compiled = false :=
  Tuned.StartupLoads.both_never_compiles es

theorem startup_calls_never_load (n : Nat) :
    (Tuned.StartupLoads.run .both (List.replicate n .call)).loaded = false :=
  Tuned.StartupLoads.both_calls_never_load n

theorem startup_advice_loads_on_a_call :
    (Tuned.StartupLoads.run .advice [.call]).loaded = true :=
  Tuned.StartupLoads.advice_loads_on_a_call

theorem startup_fset_compiles_after_a_load :
    (Tuned.StartupLoads.run .fset [.load, .call]).compiled = true :=
  Tuned.StartupLoads.fset_compiles_after_a_load

theorem startup_y_to_eol (term : Bool) (n : Nat) :
    (Tuned.StartupLoads.yRun (Tuned.StartupLoads.start term n)).toEol = true ∧
    (Tuned.StartupLoads.yRun (Tuned.StartupLoads.start term n)).customizeLoaded = !term :=
  Tuned.StartupLoads.y_to_eol term n

theorem startup_late_setq_loses_Y :
    (Tuned.StartupLoads.yRun [.loadEvil, .setq]).toEol = false :=
  Tuned.StartupLoads.late_setq_loses_Y

theorem startup_setq_then_enable (s : Tuned.StartupLoads.Style) :
    Tuned.StartupLoads.enable (Tuned.StartupLoads.setqPrefix s) =
      Tuned.StartupLoads.enable (Tuned.StartupLoads.setoptPrefix s) :=
  Tuned.StartupLoads.setq_then_enable s

theorem startup_enable_installs_the_hook (s : Tuned.StartupLoads.Style) :
    (Tuned.StartupLoads.enable (Tuned.StartupLoads.setqPrefix s)).hook = true :=
  Tuned.StartupLoads.enable_installs_the_hook s

/-! ## The change signs -/

section GitGutter
variable {α : Type} [DecidableEq α]

open Tuned.GitGutter

theorem gutter_diff_sound (cap : Nat) (a b : List α) :
    source (diff cap a b) = a ∧ target (diff cap a b) = b :=
  Tuned.GitGutter.diff_sound cap a b

theorem gutter_diff_minimal (cap : Nat) (a b : List α) (h : dist a b ≤ cap) :
    cost (diff cap a b) = dist a b :=
  Tuned.GitGutter.diff_minimal cap a b h

theorem gutter_no_script_is_cheaper (ops : List (Op α)) (ra rb : List α) :
    dist (source ops ++ ra) (target ops ++ rb) ≤ cost ops + dist ra rb :=
  Tuned.GitGutter.dist_le_cost ops ra rb

theorem gutter_trimmed_sound (cap : Nat) (a b : List α) :
    source (trimmed cap a b) = a ∧ target (trimmed cap a b) = b :=
  Tuned.GitGutter.trimmed_sound cap a b

theorem gutter_trimmed_minimal (cap : Nat) (a b : List α) (h : dist a b ≤ cap) :
    cost (trimmed cap a b) = dist a b :=
  Tuned.GitGutter.trimmed_minimal cap a b h

theorem gutter_patch_hunks (ops : List (Op α)) :
    patch (source ops) (target ops) 0 (hunks ops) = target ops :=
  Tuned.GitGutter.patch_hunks ops

theorem gutter_sign_in_range (ops : List (Op α)) (s : Nat × Kind) (h : s ∈ signs ops) :
    s.1 < max 1 (target ops).length :=
  Tuned.GitGutter.sign_in_range ops s h

theorem gutter_signs_nil_iff (cap : Nat) (a b : List α) (h : dist a b ≤ cap) :
    signs (trimmed cap a b) = [] ↔ a = b :=
  Tuned.GitGutter.signs_nil_iff cap a b h

theorem gutter_settled_is_current (es : List Event) :
    (settle (run es)).shown = some ((run es).index, (run es).buffer) :=
  Tuned.GitGutter.settled_is_current es

theorem gutter_late_stamp_stays_stale :
    ([Event.check, .write, .reply 0, .check, .reply 1, .idle].foldl
        Screen.lateStamp start).shown = some (0, 0) :=
  Tuned.GitGutter.late_stamp_stays_stale

theorem gutter_waits_are_balanced (es : List Noted) : Balanced (waits es) :=
  Tuned.GitGutter.waits_are_balanced es

theorem gutter_a_settled_buffer_is_not_waiting (es : List Noted) (b : Nat) :
    b ∉ (waits (es ++ [.settle b])).open_ :=
  Tuned.GitGutter.a_settled_buffer_is_not_waiting es b

theorem gutter_delay_at_most_slow (fast slow limit : Nat) (cost : Option Nat) :
    delay fast slow limit cost ≤ slow :=
  Tuned.GitGutter.delay_at_most_slow fast slow limit cost

theorem gutter_a_slow_buffer_waits (fast slow limit cost : Nat) (h : limit < cost) :
    delay fast slow limit (some cost) = slow :=
  Tuned.GitGutter.a_slow_buffer_waits fast slow limit cost h

theorem gutter_the_timer_is_exact (es : List Arm) : Exact (timer es) :=
  Tuned.GitGutter.the_timer_is_exact es

theorem gutter_first_come_runs_a_slow_buffer_early :
    ([Arm.sched 10, .sched 100].foldl firstComes ⟨[], none⟩).armed = some 10 :=
  Tuned.GitGutter.first_come_runs_a_slow_buffer_early

end GitGutter

/-! ## Where the Git keys put point -/

section GitLanding
open Tuned.GitLanding

theorem landing_never_another_file (path : String) (es : List Entry) (e : Entry)
    (h : land path es = some e) : e ∈ es ∧ (e.path = path ∨ holds e path = true) :=
  Tuned.GitLanding.never_another_file path es e h

theorem landing_unstaged_first (path : String) (u m s : List String) (h : path ∈ m) :
    land path (drawn u m s) = some ⟨.unstaged, path⟩ :=
  Tuned.GitLanding.unstaged_first path u m s h

theorem landing_then_staged (path : String) (u m s : List String) (hm : path ∉ m)
    (hs : path ∈ s) : land path (drawn u m s) = some ⟨.staged, path⟩ :=
  Tuned.GitLanding.then_staged path u m s hm hs

theorem landing_then_untracked (path : String) (u m s : List String) (hm : path ∉ m)
    (hs : path ∉ s) (hu : path ∈ u) :
    land path (drawn u m s) = some ⟨.untracked, path⟩ :=
  Tuned.GitLanding.then_untracked path u m s hm hs hu

theorem landing_unlisted_nowhere (path : String) (es : List Entry)
    (h : ∀ e ∈ es, e.path ≠ path ∧ holds e path = false) : land path es = none :=
  Tuned.GitLanding.unlisted_lands_nowhere path es h

theorem landing_new_folder_is_found (path : String) (es : List Entry) (x : Entry)
    (hx : x ∈ es) (hh : holds x path = true) (hn : ∀ e ∈ es, e.path ≠ path) :
    ∃ e, land path es = some e ∧ holds e path = true :=
  Tuned.GitLanding.a_new_folder_is_found path es x hx hh hn

theorem landing_aim_survives_refreshes (s : View) (p : String)
    (unders : List (Option String)) :
    (Tuned.GitLanding.run s (.aim p :: unders.map .refresh ++ [.render])).point = some p :=
  Tuned.GitLanding.the_aim_survives_refreshes s p unders

theorem landing_without_an_aim (s : View) (h : s.aim = none) (u : Option String) :
    (Tuned.GitLanding.run s [.refresh u, .render]).point = u :=
  Tuned.GitLanding.without_an_aim_point_is_restored s h u

theorem hunk_next_moves_down_onto_a_sign (point l : Nat)
    (ss : List (Nat × Tuned.GitGutter.Kind)) (h : next point ss = some l) :
    point < l ∧ l ∈ ss.map (·.1) :=
  Tuned.GitLanding.next_moves_down_onto_a_sign point l ss h

theorem hunk_every_change_has_a_stop {α : Type} [DecidableEq α]
    (ops : List (Tuned.GitGutter.Op α)) :
    stops none (Tuned.GitGutter.signs ops) =
      (Tuned.GitGutter.hunks ops).map (firstLine (Tuned.GitGutter.target ops).length) :=
  Tuned.GitLanding.every_change_has_a_stop ops

end GitLanding

/-! ## A log drawn while git prints it -/

section GitLog
open Tuned.GitLog

theorem gitlog_chunking_is_irrelevant (chunks : List Str) :
    flush (chunks.foldl feed ⟨[], []⟩) = linesOf chunks.flatten :=
  Tuned.GitLog.chunking_is_irrelevant chunks

theorem gitlog_drawn_is_a_prefix (seen rest : Str) :
    (feed ⟨[], []⟩ seen).lines <+: linesOf (seen ++ rest) :=
  Tuned.GitLog.drawn_is_a_prefix seen rest

theorem gitlog_lines_round_trip (ls : List Str) (h : ∀ l ∈ ls, '\n' ∉ l) :
    linesOf (printed ls) = ls :=
  Tuned.GitLog.lines_round_trip ls h

theorem gitlog_stale_events_change_nothing (s : Screen) (e : Event)
    (h : stale s.run e = true) : step s e = s :=
  Tuned.GitLog.stale_events_change_nothing s e h

theorem gitlog_the_newest_run_is_shown (s : Screen) (es : List Event)
    (h : ∀ e ∈ es, during (s.run + 1) e = true) :
    (Tuned.GitLog.run s (.start :: es ++ [.done (s.run + 1)])).acc.lines =
      linesOf (chunksOf (s.run + 1) es).flatten :=
  Tuned.GitLog.the_newest_run_is_shown s es h

theorem gitlog_unguarded_shows_old_output :
    ([Event.start, .start, .chunk 1 ['o', '\n'], .chunk 2 ['n', '\n']].foldl
        unguarded ⟨0, ⟨[], []⟩, false⟩).acc.lines = [['o'], ['n']] :=
  Tuned.GitLog.unguarded_shows_old_output

theorem gitlog_editing_windows_are_kept (ws : List Win) (es : List Placing) :
    editing (es.foldl place ws) = editing ws :=
  Tuned.GitLog.editing_windows_are_kept ws es

theorem gitlog_at_most_one_bottom_window (ws : List Win) (es : List Placing)
    (h : (below ws).length ≤ 1) : (below (es.foldl place ws)).length ≤ 1 :=
  Tuned.GitLog.at_most_one_bottom_window ws es h

theorem gitlog_shown_is_at_the_bottom (ws : List Win) (b : String) :
    ∀ w ∈ below (place ws (.show b)), w.buffer = b :=
  Tuned.GitLog.shown_is_at_the_bottom ws b

end GitLog

/-! ## The definitions around the top line -/

section Context
open Tuned.Context

theorem context_mem_open_iff (bound : Nat) (above : List Line) (l : Line) :
    l ∈ openAt bound above ↔ StillOpen bound above l :=
  Tuned.Context.mem_open_iff bound above l

theorem context_open_nests (bound : Nat) (above : List Line) :
    (openAt bound above).Pairwise (fun near far => far.indent < near.indent) :=
  Tuned.Context.open_nests bound above

theorem context_jumps_are_the_walk (fuel b : Nat) (ls : List Line) (h : b ≤ fuel) :
    jumps fuel b ls = openAt b ls :=
  Tuned.Context.jumps_are_the_walk fuel b ls h

theorem context_cache_is_current (es : List Tuned.Context.Event) :
    ((es ++ [Tuned.Context.Event.redisplay]).foldl (Tuned.Context.step both)
        ⟨0, 0, none⟩).cache.map (·.2) =
      some (both (es.foldl (Tuned.Context.step both) ⟨0, 0, none⟩)) :=
  Tuned.Context.cache_is_current es

theorem context_top_alone_goes_stale :
    ([Tuned.Context.Event.redisplay, .edit, .redisplay].foldl
        (Tuned.Context.step fun s => (0, s.top)) ⟨0, 0, none⟩).cache.map (·.2) =
      some (0, 0) :=
  Tuned.Context.top_alone_goes_stale

theorem context_three_passes_settle (has : Nat → Bool) (height point : Nat) (s : Bar)
    (hh : 2 ≤ height) :
    pass has height point (pass has height point (pass has height point
        (pass has height point s))) =
      pass has height point (pass has height point (pass has height point s)) :=
  Tuned.Context.three_passes_settle has height point s hh

theorem context_settled_is_honest (has : Nat → Bool) (height point : Nat) (s : Bar)
    (h : pass has height point s = s) : s.shown = has s.start :=
  Tuned.Context.settled_is_honest has height point s h

theorem context_below_the_top_is_irrelevant (a b : List Line) (top : Nat)
    (h : a.take (top + 1) = b.take (top + 1)) : look a top = look b top :=
  Tuned.Context.below_the_top_is_irrelevant a b top h

theorem context_a_look_is_current (es : List Change) :
    ((es ++ [Change.look]).foldl Kept.step ⟨0, 0, none⟩).kept.map (·.2) =
      some (es.foldl Kept.step ⟨0, 0, none⟩).reads :=
  Tuned.Context.a_look_is_current es

end Context

/-! ## Mathematics in Markdown -/

theorem markdown_math_scan_keeps_the_text (s : List Char) :
    (Tuned.MarkdownMath.scan s).flatMap Tuned.MarkdownMath.Piece.chars = s :=
  Tuned.MarkdownMath.scan_chars s

theorem markdown_math_closed_by_its_opener (s o b c t : List Char)
    (h : Tuned.MarkdownMath.opening s = some (o, b, c, t)) :
    s = o ++ b ++ c ++ t ∧
      (o = ['$'] ∧ c = ['$'] ∨ o = ['$', '$'] ∧ c = ['$', '$'] ∨
       o = ['\\', '['] ∧ c = ['\\', ']'] ∨ o = ['\\', '('] ∧ c = ['\\', ')']) :=
  Tuned.MarkdownMath.opening_split s o b c t h

theorem markdown_math_money_is_not_a_formula (s b t : List Char)
    (h : Tuned.MarkdownMath.inline s = some (b, t)) :
    b ≠ [] ∧ b.head?.any Tuned.MarkdownMath.blank = false ∧
      b.getLast?.any Tuned.MarkdownMath.blank = false ∧
      t.head?.any Char.isDigit = false ∧ b.contains '`' = false :=
  Tuned.MarkdownMath.inline_not_money s b t h

theorem markdown_math_code_opens_nothing (r : List Char) :
    Tuned.MarkdownMath.opening ('`' :: r) = none :=
  Tuned.MarkdownMath.code_opens_nothing r

theorem markdown_math_tokens_keep_the_formula (s : List Char) :
    (Tuned.MarkdownMath.tokens s).flatten = s :=
  Tuned.MarkdownMath.tokens_flatten s

theorem markdown_math_cells_keep_the_tokens (d : Nat) (ts : List String) :
    (Tuned.MarkdownMath.cut d ts).1 ++
      (Tuned.MarkdownMath.cut d ts).2.flatMap (fun p => p.1 :: p.2) = ts :=
  Tuned.MarkdownMath.cut_join d ts

theorem markdown_math_cells_end_at_separators (d : Nat) (ts : List String) :
    ∀ p ∈ (Tuned.MarkdownMath.cut d ts).2,
      Tuned.MarkdownMath.separator p.1 = true :=
  Tuned.MarkdownMath.cut_separators d ts

/-! ## Chinese input: pyim, Evil and the macOS input source -/

open Tuned.InputMethod in
theorem input_never_without_f2 (s : St) (ops : List Op) (h : ∀ o ∈ ops, o ≠ .toggle) :
    pops (run ops (fresh s)) = false :=
  never_without_f2 s ops h

open Tuned.InputMethod in
theorem input_invariant_kept (ops : List Op) (b : Buf) (h : inv b = true) :
    inv (run ops b) = true :=
  inv_run ops b h

open Tuned.InputMethod in
theorem input_pops_iff (b : Buf) (h : inv b = true) :
    pops b = (b.want && b.st.text && !b.mini && !b.search) :=
  pops_iff b h

open Tuned.InputMethod in
theorem input_minibuffer_never_pops (p : Buf) : pops (minibuffer p) = false :=
  minibuffer_never_pops p

open Tuned.InputMethod in
theorem input_search_never_pops (b : Buf) (c : Bool) :
    pops { b with search := true, cur := c } = false :=
  search_never_pops b c

open Tuned.InputMethod in
theorem input_f2_reports_the_choice (b : Buf) (h : inv b = true) : report b = b.want :=
  report_is_want b h

open Tuned.InputMethod in
theorem input_emacs_selects_only_british (old : Bool) (e : Ev) (s : Sys)
    (he : ∀ c, e ≠ .pick c) (hb : e ≠ .back) (on : (sysStep old e s).cjk = true) :
    s.cjk = true :=
  emacs_selects_only_british old e s he hb on

open Tuned.InputMethod in
theorem input_cjk_outside_text_was_picked (evs : List Ev)
    (hf : (sysRun false evs start).front = true) (hc : (sysRun false evs start).cjk = true)
    (ht : (sysRun false evs start).text = false) :
    (sysRun false evs start).chose = true :=
  cjk_outside_text_was_picked evs hf hc ht

open Tuned.InputMethod in
theorem input_commands_stay_commands (evs : List Ev) (b : Buf) (hb : inv b = true)
    (sel : (sysRun false evs start).text = b.st.text) (ht : b.st.text = false)
    (hc : (sysRun false evs start).chose = false) :
    reader (sysRun false evs start) b = .emacs :=
  commands_stay_commands evs b hb sel ht hc

open Tuned.InputMethod in
theorem input_british_then_pyim_decides (s : Sys) (b : Buf) (hb : inv b = true)
    (hs : s.cjk = false) :
    reader s b = (if b.want && b.st.text && !b.mini && !b.search then .pyim else .emacs) :=
  british_then_pyim_decides s b hb hs

open Tuned.InputMethod in
theorem input_macism_selects_only_to_change (e : Ev) (s : Sys) (h : selects e s = true) :
    s.cjk = true ∧ (sysStep false e s).cjk = false :=
  selects_only_to_change e s h

theorem markdown_math_root_bar_covers_the_braces (s b : List Char)
    (h : Tuned.MarkdownMath.radicand s = some b) :
    Tuned.MarkdownMath.trimmed s = '{' :: b ++ ['}'] ∧ b ≠ [] :=
  Tuned.MarkdownMath.radicand_spec s b h

theorem markdown_math_stack_only_flat_scripts (body : List Char) (fr to d : Nat)
    (es : List Tuned.MarkdownMath.Ed) (r : List Char)
    (h : Tuned.MarkdownMath.column body fr to d es = some r) :
    ∀ e ∈ es, Tuned.MarkdownMath.flat d e = true :=
  Tuned.MarkdownMath.column_flat body fr to d es r h

theorem markdown_math_stack_wide_enough (w : Char → Nat) (k size : Nat)
    (sub sup : List Char) :
    62 * size * Tuned.MarkdownMath.tenths w k sub ≤
        1000 * (Tuned.MarkdownMath.stackWidth w k size sub sup - 3) ∧
      62 * size * Tuned.MarkdownMath.tenths w k sup ≤
        1000 * (Tuned.MarkdownMath.stackWidth w k size sub sup - 3) :=
  Tuned.MarkdownMath.stack_wide_enough w k size sub sup

theorem markdown_math_root_wide_enough (w : Char → Nat) (k column : Nat)
    (text : List Char) :
    104 * column * Tuned.MarkdownMath.tenths w k text ≤
      1000 * (Tuned.MarkdownMath.rootWidth w k column text - column - 4) :=
  Tuned.MarkdownMath.root_wide_enough w k column text

theorem markdown_math_infinity_not_narrower (w : Char → Nat) (k : Nat) (hk : 10 ≤ k)
    (s : List Char) :
    10 * (s.map w).sum ≤ Tuned.MarkdownMath.tenths w k s :=
  Tuned.MarkdownMath.tenths_ge w k hk s

theorem markdown_math_arrow_clears_the_letters (line : Nat) :
    Tuned.MarkdownMath.head line + Tuned.MarkdownMath.head line <
      Tuned.MarkdownMath.baseline line -
        (72 * Tuned.MarkdownMath.letters line + 99) / 100 :=
  Tuned.MarkdownMath.arrow_clears line

theorem markdown_math_org_only_inside_blocks (inside : Bool) (ls : List (List Char)) :
    (Tuned.MarkdownMath.marks inside ls).length = ls.length ∧
      (ls.zip (Tuned.MarkdownMath.marks inside ls)).all
        (fun p => !p.2 || Tuned.MarkdownMath.kind p.1 == .plain) = true :=
  Tuned.MarkdownMath.marks_plain inside ls

theorem markdown_math_org_nearest_block_line (inside : Bool) (ls : List (List Char)) :
    ls.foldl Tuned.MarkdownMath.step inside =
      ((ls.filter Tuned.MarkdownMath.delimiter).getLast?.map
        (fun d => Tuned.MarkdownMath.kind d == .markdown)).getD inside :=
  Tuned.MarkdownMath.run_last inside ls

theorem markdown_math_aligned_column_fits_its_cells (rows : List (List Nat))
    (row : List Nat) (h : row ∈ rows) (j : Nat) :
    row.getD j 0 ≤ (Tuned.MarkdownMath.columnWidths rows).getD j 0 :=
  Tuned.MarkdownMath.cell_le_column rows row h j

theorem markdown_math_aligned_columns_apart (cs : List Nat) (pos i j : Nat)
    (hj : j + 1 < cs.length) :
    (Tuned.MarkdownMath.starts cs pos i).getD j 0 + cs.getD j 0 +
        Tuned.MarkdownMath.gap (i + j) =
      (Tuned.MarkdownMath.starts cs pos i).getD (j + 1) 0 :=
  Tuned.MarkdownMath.starts_apart cs pos i j hj

theorem markdown_math_aligned_cell_in_column (j s c w : Nat) (hw : w ≤ c) :
    s ≤ Tuned.MarkdownMath.cellX j s c w ∧
      Tuned.MarkdownMath.cellX j s c w + w ≤ s + c ∧
      (j % 2 = 0 → Tuned.MarkdownMath.cellX j s c w + w = s + c) :=
  Tuned.MarkdownMath.cell_in_column j s c w hw

/-! ## Jumping to a declaration of a Lean file -/

section LeanJump
open Tuned.LeanJump

theorem lean_jump_parts_plain (s : List Char) (h : '«' ∉ s) :
    (parts s).flatten = s.filter (· != '.') :=
  Tuned.LeanJump.parts_plain s h

theorem lean_jump_closed_leaves_no_trace (s : List Frame) (a b : List Ev)
    (h : Closed a) : walk s (a ++ b) = walk s a ++ walk s b :=
  Tuned.LeanJump.closed_leaves_no_trace s a b h

theorem lean_jump_full_ends_with_written (scope : Name) (p : Part) (r : Name)
    (h : p ≠ rootMark) : (p :: r) <:+ qualify scope (p :: r) :=
  Tuned.LeanJump.qualify_suffix scope p r h

theorem lean_jump_nearest_namespace_wins (ds : List Decl) (scope q : Name)
    (k : Nat) (d : Decl) (hk : k ≤ scope.length) (hd : d ∈ ds)
    (he : d.full = scope.take k ++ q) :
    ∀ e ∈ resolve ds scope q,
      ∃ j, k ≤ j ∧ j ≤ scope.length ∧ e.full = scope.take j ++ q :=
  Tuned.LeanJump.resolve_nearest ds scope q k d hk hd he

theorem lean_jump_buffer_first (buf : List Decl) (rest : List (List Decl))
    (scope q : Name) (hq : q ≠ []) (h : resolve buf scope q ≠ []) :
    lookup (buf :: rest) scope q = resolve buf scope q :=
  Tuned.LeanJump.lookup_buffer_first buf rest scope q hq h

theorem lean_jump_every_spelling_reaches (sources : List (List Decl))
    (scope q : Name) (ds : List Decl) (hds : ds ∈ sources) (d : Decl)
    (hd : d ∈ ds) (hq : q ≠ []) (hs : q <:+ d.full) :
    lookup sources scope q ≠ [] ∧ ∀ e ∈ lookup sources scope q, q <:+ e.full :=
  Tuned.LeanJump.lookup_whole_first sources scope q ds hds d hd hq hs

theorem lean_jump_finds_only_declared (sources : List (List Decl))
    (scope q : Name) (d : Decl) (h : d ∈ lookup sources scope q) :
    ∃ ds ∈ sources, d ∈ ds ∧ ∃ a ∈ attempts q, a <:+ d.full :=
  Tuned.LeanJump.lookup_sound sources scope q d h

theorem lean_jump_open_within_scope (es : List OEv) : Within (orun es) :=
  Tuned.LeanJump.orun_within es

theorem lean_jump_open_in_ends (s : OState) :
    ∀ o ∈ (ostep (ostep s .decl) .decl).opened, o.life = .scope :=
  Tuned.LeanJump.open_in_ends s

theorem lean_jump_shows_only_visible (ds : List Decl) (scope : Name)
    (opened : List Name) (q : Name) (d : Decl)
    (h : d ∈ visible ds scope opened q) :
    d ∈ ds ∧ d.isNs = false ∧
      ∃ k, k ≤ scope.length ∧
        (d.full = scope.take k ++ q ∨
          ∃ o ∈ opened, d.full = scope.take k ++ o ++ q) :=
  Tuned.LeanJump.visible_sound ds scope opened q d h

theorem lean_jump_shows_nearest (ds : List Decl) (scope : Name)
    (opened : List Name) (q : Name) (k : Nat) (d : Decl)
    (hk : k ≤ scope.length) (hd : d ∈ ds) (hn : d.isNs = false)
    (he : d.full = scope.take k ++ q) :
    visible ds scope opened q ≠ [] ∧
      ∀ e ∈ visible ds scope opened q,
        ∃ j, k ≤ j ∧ j ≤ scope.length ∧ e.full = scope.take j ++ q :=
  Tuned.LeanJump.visible_nearest ds scope opened q k d hk hd hn he

theorem lean_jump_signature_cuts_at_a_body (s : List Char) (depth : Nat)
    (word : Bool) (h : sigLen depth word s < s.length) :
    ∃ w, stops w (s.drop (sigLen depth word s)) = true :=
  Tuned.LeanJump.sigLen_stops s depth word h

theorem lean_jump_signature_keeps_plain_text (s : List Char)
    (h : ∀ c ∈ s, c ≠ ':' ∧ c ≠ 'w' ∧ c ≠ '\n') (depth : Nat) (word : Bool) :
    sigLen depth word s = s.length :=
  Tuned.LeanJump.sigLen_whole s h depth word

theorem lean_jump_char_literal_opens_nothing (r : List Char) :
    inString false false ('\'' :: '"' :: '\'' :: r) = inString false true r :=
  Tuned.LeanJump.char_literal_opens_nothing r

theorem lean_jump_no_quote_no_change (b w : Bool) (s : List Char)
    (h : '"' ∉ s) : inString b w s = b :=
  Tuned.LeanJump.no_quote_no_change b w s h

theorem lean_jump_no_name_is_syntax (w : Word) (h : w.name = false) :
    meaning w = .syntactic :=
  Tuned.LeanJump.no_name_is_syntax w h

theorem lean_jump_keyword_is_syntax (w : Word) (hd : w.declaring = false)
    (hr : w.reserved = true) : meaning w = .syntactic :=
  Tuned.LeanJump.keyword_is_syntax w hd hr

theorem lean_jump_tactic_head_is_syntax (w : Word) (hd : w.declaring = false)
    (hh : w.head = true) (hk : w.known = true) : meaning w = .syntactic :=
  Tuned.LeanJump.tactic_head_is_syntax w hd hh hk

theorem lean_jump_visible_definition_wins (w : Word) (hn : w.name = true)
    (hr : w.reserved = false) (hh : w.head = false) (hv : w.visible = true) :
    meaning w = .definition :=
  Tuned.LeanJump.visible_definition_wins w hn hr hh hv

theorem lean_jump_jump_kept (w : Word) (hn : w.name = true)
    (hr : w.reserved = false) (hk : w.known = false) :
    meaning w = .definition :=
  Tuned.LeanJump.jump_kept w hn hr hk

theorem lean_jump_syntax_has_a_reason (w : Word)
    (h : meaning w = .syntactic) :
    w.name = false ∨ w.reserved = true ∨ w.known = true :=
  Tuned.LeanJump.syntax_has_a_reason w h

end LeanJump

open Tuned.ElispDoc in
theorem elisp_doc_choose_sound (p : Place) (h : List Kind) (k : Kind)
    (e : choose p h = some k) : k ∈ h ∧ k ∈ order p :=
  Tuned.ElispDoc.choose_sound p h k e

open Tuned.ElispDoc in
theorem elisp_doc_plain_never_function (h : List Kind) :
    choose .plain h ≠ some .function :=
  Tuned.ElispDoc.plain_never_function h

open Tuned.ElispDoc in
theorem elisp_doc_function_first (p : Place) (h : List Kind) (hp : p ≠ .plain)
    (hf : Kind.function ∈ h) : choose p h = some .function :=
  Tuned.ElispDoc.function_first p h hp hf

open Tuned.ElispDoc in
theorem elisp_doc_choose_none_iff (p : Place) (h : List Kind) :
    choose p h = none ↔ ∀ k ∈ order p, k ∉ h :=
  Tuned.ElispDoc.choose_none_iff p h

open Tuned.ElispDoc in
theorem elisp_doc_cut_one_line (limit : Nat) (cs : List Char) :
    '\n' ∉ cut limit cs :=
  Tuned.ElispDoc.cut_one_line limit cs

open Tuned.ElispDoc in
theorem elisp_doc_cut_short (limit : Nat) (cs : List Char) :
    (cut limit cs).length ≤ limit + 1 :=
  Tuned.ElispDoc.cut_short limit cs

open Tuned.ElispDoc in
theorem elisp_doc_cut_fits (limit : Nat) (cs : List Char)
    (h : (firstLine cs).length ≤ limit) : cut limit cs = firstLine cs :=
  Tuned.ElispDoc.cut_fits limit cs h

open Tuned.ElispDoc in
theorem elisp_doc_cut_long (limit : Nat) (cs : List Char)
    (h : limit < (firstLine cs).length) :
    cut limit cs = (firstLine cs).take limit ++ ['…'] :=
  Tuned.ElispDoc.cut_long limit cs h

theorem markdown_math_group_ends_at_its_brace (d : Nat) (ts : List String) (n : Nat)
    (h : Tuned.MarkdownMath.groupEnd d ts = some n) :
    0 < n ∧ ts[n - 1]? = some "}" ∧
      (ts.take (n - 1)).foldl Tuned.MarkdownMath.depth d = 1 :=
  Tuned.MarkdownMath.groupEnd_closes d ts n h

theorem markdown_math_underbrace_wide_enough (line column body label : Nat) :
    let u := Tuned.MarkdownMath.under line column body label
    u.bodyX + (column * body + 9) / 10 ≤ u.width ∧
      u.labelX + (75 * column * label + 999) / 1000 ≤ u.width :=
  Tuned.MarkdownMath.under_wide_enough line column body label

theorem markdown_math_underbrace_stacked (line column body label : Nat)
    (h : 3 ≤ line) :
    let u := Tuned.MarkdownMath.under line column body label
    u.baseline < u.braceTop ∧ u.braceTop + u.braceHeight < u.labelBaseline ∧
      u.labelBaseline < u.height :=
  Tuned.MarkdownMath.under_stacked line column body label h

theorem markdown_math_arrows_listed_once :
    (Tuned.MarkdownMath.arrows.map (·.1)).Nodup :=
  Tuned.MarkdownMath.arrows_once

open Tuned.LeanLens in
theorem lens_pick_sound (c : Cursor) (ts : List Span) (w : Where) (t : Span)
    (h : pick c ts = some (w, t)) :
    t ∈ ts ∧
      (w = .here → t.start.line = c.pos.line) ∧
      (w = .above → c.blank = true ∧ t.stop.le c.pos = true ∧
        c.floor ≤ t.stop.line) ∧
      (w = .around → t.has c.pos = true) :=
  Tuned.LeanLens.pick_sound c ts w t h

open Tuned.LeanLens in
theorem lens_mix_between (bg tint p : Nat) (h : p ≤ 100) :
    min bg tint ≤ mix bg tint p ∧ mix bg tint p ≤ max bg tint :=
  Tuned.LeanLens.mix_between bg tint p h

open Tuned.LeanLens in
theorem lens_proved_sound (dirty : Option Pos) (errors : List Span)
    (decl : Span) (axioms : List String)
    (h : verdict dirty errors decl axioms = .proved) :
    past dirty decl.stop = true ∧ (∀ e ∈ errors, e.meets decl = false) ∧
      "sorryAx" ∉ axioms ∧ ∀ a ∈ axioms, a ∈ standardAxioms :=
  Tuned.LeanLens.proved_sound dirty errors decl axioms h

open Tuned.LeanLens in
theorem lens_sorry_never_proved (dirty : Option Pos) (errors : List Span)
    (decl : Span) (axioms : List String) (h : "sorryAx" ∈ axioms) :
    verdict dirty errors decl axioms ≠ .proved :=
  Tuned.LeanLens.sorry_never_proved dirty errors decl axioms h

open Tuned.LeanLens in
theorem lens_closes_sound (v : Verdict) (decl t : Span) (ts : List Span)
    (after : List String) (h : closes v decl t ts after = true) :
    v = .proved ∧ after = ["no goals"] ∧ decl.has t.start = true ∧
      block t ts = false ∧ ∀ s ∈ ts, decl.has s.start = true → t.stop.lt s.stop = false :=
  Tuned.LeanLens.closes_sound v decl t ts after h

open Tuned.LeanLens in
theorem lens_one_end (v : Verdict) (decl t u : Span) (ts : List Span)
    (a b : List String) (ht : closes v decl t ts a = true)
    (hu : closes v decl u ts b = true) (mt : t ∈ ts) (mu : u ∈ ts) :
    t.stop = u.stop :=
  Tuned.LeanLens.one_end v decl t u ts a b ht hu mt mu

open Tuned.LeanLens in
theorem lens_mark_within (indent len : Nat) (t : Span) :
    (mark indent len t).1 ≤ (mark indent len t).2 ∧
      (mark indent len t).2 ≤ len - indent :=
  Tuned.LeanLens.mark_within indent len t

open Tuned.LeanLens in
theorem lens_mark_exact (indent len : Nat) (t : Span)
    (one : t.stop.line = t.start.line) (hi : indent ≤ t.start.col)
    (hs : t.start.col ≤ t.stop.col) (hl : t.stop.col ≤ len) :
    mark indent len t = (t.start.col - indent, t.stop.col - indent) :=
  Tuned.LeanLens.mark_exact indent len t one hi hs hl

open Tuned.LeanLens in
theorem lens_visit_reads_once (auto state : Bool)
    (h : startsOnVisit auto state = true) : auto = true ∧ state = false :=
  Tuned.LeanLens.visit_reads_once auto state h

open Tuned.LeanLens in
theorem lens_visit_then_no_more (auto : Bool) :
    startsOnVisit auto true = false :=
  Tuned.LeanLens.visit_then_no_more auto

open Tuned.LeanLens in
theorem lens_save_rereads_only_what_was_read (auto windowOpen state : Bool)
    (h : rerunsOnSave auto windowOpen state = true) :
    state = true ∧ (auto = true ∨ windowOpen = true) :=
  Tuned.LeanLens.save_rereads_only_what_was_read auto windowOpen state h

open Tuned.LeanLens in
theorem lens_save_quiet_when_off_and_closed (state : Bool) :
    rerunsOnSave false false state = false :=
  Tuned.LeanLens.save_quiet_when_off_and_closed state

open Tuned.LeanSpin in
theorem lean_spin_begin_spins (jobs : List Job) (j : Job) :
    spinning (begin jobs j) j.1 = true :=
  Tuned.LeanSpin.begin_spins jobs j

open Tuned.LeanSpin in
theorem lean_spin_begin_idempotent (jobs : List Job) (j : Job) :
    begin (begin jobs j) j = begin jobs j :=
  Tuned.LeanSpin.begin_idempotent jobs j

open Tuned.LeanSpin in
theorem lean_spin_finish_stops_the_last (jobs : List Job) (j : Job)
    (only : ∀ k ∈ jobs, k.1 = j.1 → k = j) :
    spinning (finish jobs j) j.1 = false :=
  Tuned.LeanSpin.finish_stops_the_last jobs j only

open Tuned.LeanSpin in
theorem lean_spin_finish_keeps_the_others (jobs : List Job) (j k : Job)
    (hk : k ∈ jobs) (ne : k ≠ j) (same : k.1 = j.1) :
    spinning (finish jobs j) j.1 = true :=
  Tuned.LeanSpin.finish_keeps_the_others jobs j k hk ne same

open Tuned.LeanSpin in
theorem lean_spin_finish_other_buffer (jobs : List Job) (j : Job) (b : Nat)
    (h : b ≠ j.1) : spinning (finish jobs j) b = spinning jobs b :=
  Tuned.LeanSpin.finish_other_buffer jobs j b h

open Tuned.LeanSpin in
theorem lean_spin_begin_other_buffer (jobs : List Job) (j : Job) (b : Nat)
    (h : b ≠ j.1) : spinning (begin jobs j) b = spinning jobs b :=
  Tuned.LeanSpin.begin_other_buffer jobs j b h

open Tuned.LeanSpin in
theorem lean_spin_idle_does_not_spin (jobs : List Job) (b : Nat)
    (h : ∀ j ∈ jobs, j.1 ≠ b) : spinning jobs b = false :=
  Tuned.LeanSpin.idle_does_not_spin jobs b h

open Tuned.LeanLens in
theorem lens_start_reads (s : State) : reading (step s .start) = true :=
  Tuned.LeanLens.start_reads s

open Tuned.LeanLens in
theorem lens_done_stops (s : State) (g : Nat) (ok : Bool)
    (h : ∃ b d, s.run = some (g, b, d)) :
    reading (step s (.done g ok)) = false :=
  Tuned.LeanLens.done_stops s g ok h

open Tuned.LeanLens in
theorem lens_edit_keeps_reading (s : State) (e : Edit) :
    reading (step s (.edit e)) = reading s :=
  Tuned.LeanLens.edit_keeps_reading s e

open Tuned.LeanLens in
theorem lens_statement_only_when_nothing_else (hasTactic hasMacro hasDecl readable : Bool)
    (h : statementShown hasTactic hasMacro hasDecl readable = true) :
    hasTactic = false ∧ hasMacro = false ∧ hasDecl = true ∧ readable = true :=
  Tuned.LeanLens.statement_only_when_nothing_else hasTactic hasMacro hasDecl
    readable h

open Tuned.LeanLens in
theorem lens_statement_when_nothing_else (hasDecl readable : Bool) :
    statementShown false false hasDecl readable = (hasDecl && readable) :=
  Tuned.LeanLens.statement_when_nothing_else hasDecl readable

open Tuned.LeanLens in
theorem lens_suggestion_at_start (t : Span) (ss : List (Pos × List Char))
    (x : List Char) (h : suggestionFor t ss = some x) : (t.start, x) ∈ ss :=
  Tuned.LeanLens.suggestion_at_start t ss x h

open Tuned.LeanLens in
theorem lens_no_suggestion_elsewhere (t : Span) (ss : List (Pos × List Char))
    (h : ∀ s ∈ ss, s.1 ≠ t.start) : suggestionFor t ss = none :=
  Tuned.LeanLens.no_suggestion_elsewhere t ss h

open Tuned.LeanLens in
theorem lens_steps_sound (t : Span) (ss : List (Span × List Char))
    (s : Span × List Char) (h : s ∈ stepsFor t ss) :
    s ∈ ss ∧ t.start.le s.1.start = true ∧ s.1.stop.le t.stop = true :=
  Tuned.LeanLens.steps_for_sound t ss s h

open Tuned.LeanLens in
theorem lens_steps_complete (t : Span) (ss : List (Span × List Char))
    (s : Span × List Char) (hmem : s ∈ ss)
    (hstart : t.start.le s.1.start = true) (hstop : s.1.stop.le t.stop = true) :
    s ∈ stepsFor t ss :=
  Tuned.LeanLens.steps_for_complete t ss s hmem hstart hstop

open Tuned.LeanLens in
theorem lens_steps_none (t : Span) (ss : List (Span × List Char))
    (h : ∀ s ∈ ss, t.start.le s.1.start = false ∨ s.1.stop.le t.stop = false) :
    stepsFor t ss = [] :=
  Tuned.LeanLens.steps_for_none t ss h

open Tuned.LeanLens in
theorem lens_toggle_flips (c : Folds) (k : Kind) :
    folded (toggleFold c k) k = !folded c k :=
  Tuned.LeanLens.toggle_flips c k

open Tuned.LeanLens in
theorem lens_toggle_other (c : Folds) (k j : Kind) (h : j ≠ k) :
    folded (toggleFold c k) j = folded c j :=
  Tuned.LeanLens.toggle_other c k j h

open Tuned.LeanLens in
theorem lens_toggle_twice (c : Folds) (k j : Kind) :
    folded (toggleFold (toggleFold c k) k) j = folded c j :=
  Tuned.LeanLens.toggle_twice c k j

open Tuned.LeanLens in
theorem lens_all_open (c : Folds) (present : List Kind)
    (h : present.any c.contains = true) (k : Kind) (hk : k ∈ present) :
    folded (toggleAllFolds c present) k = false :=
  Tuned.LeanLens.all_open c present h k hk

open Tuned.LeanLens in
theorem lens_all_shut (c : Folds) (present : List Kind)
    (h : present.any c.contains = false) (k : Kind) (hk : k ∈ present) :
    folded (toggleAllFolds c present) k = true :=
  Tuned.LeanLens.all_shut c present h k hk

open Tuned.LeanLens in
theorem lens_all_other (c : Folds) (present : List Kind) (k : Kind)
    (hk : k ∉ present) :
    folded (toggleAllFolds c present) k = folded c k :=
  Tuned.LeanLens.all_other c present k hk

open Tuned.LeanLens in
theorem lens_section_at_contains (ss : List Sec) (p : Nat) (s : Sec)
    (h : sectionAt ss p = some s) : s ∈ ss ∧ s.start ≤ p ∧ p < s.stop :=
  Tuned.LeanLens.sectionAt_contains ss p s h

open Tuned.LeanLens in
theorem lens_section_at_none (ss : List Sec) (p : Nat)
    (h : ∀ s ∈ ss, ¬(s.start ≤ p ∧ p < s.stop)) : sectionAt ss p = none :=
  Tuned.LeanLens.sectionAt_none ss p h

open Tuned.LeanLens in
theorem lens_hyp_for_sound (name : String) (hs : List Hyp) (t : String)
    (h : hypFor name hs = some t) : ∃ e ∈ hs, name ∈ e.1 ∧ e.2 = t :=
  Tuned.LeanLens.hypFor_sound name hs t h

open Tuned.LeanLens in
theorem lens_hyp_for_none (name : String) (hs : List Hyp)
    (h : ∀ e ∈ hs, name ∉ e.1) : hypFor name hs = none :=
  Tuned.LeanLens.hypFor_none name hs h

open Tuned.LeanLens in
theorem lens_goals_hide_the_statement (name : String) (goals statement : List Hyp)
    (t : String) (h : hypFor name goals = some t) :
    localType name goals statement = some t :=
  Tuned.LeanLens.goals_hide_the_statement name goals statement t h

open Tuned.LeanLens in
theorem lens_statement_when_goals_lack (name : String) (goals statement : List Hyp)
    (h : hypFor name goals = none) :
    localType name goals statement = hypFor name statement :=
  Tuned.LeanLens.statement_when_goals_lack name goals statement h

open Tuned.LeanLens in
theorem lens_role_kind_injective : Function.Injective roleKind :=
  Tuned.LeanLens.roleKind_injective

open Tuned.LeanLens in
theorem lens_hidden_by_kind (c : Folds) (r : Role) :
    hidden c r = folded c (roleKind r) :=
  Tuned.LeanLens.hidden_by_kind c r

open Tuned.LeanLens in
theorem lens_fold_isolated (c : Folds) (r r' : Role) (h : r' ≠ r) :
    hidden (toggleFold c (roleKind r)) r' = hidden c r' :=
  Tuned.LeanLens.fold_isolated c r r' h

open Tuned.LeanLens in
theorem lens_fold_hides_its_role (c : Folds) (r : Role)
    (h : hidden c r = false) :
    hidden (toggleFold c (roleKind r)) r = true :=
  Tuned.LeanLens.fold_hides_its_role c r h

open Tuned.LeanLens in
theorem lens_pick_current (c : Cursor) (dirty : Option Pos) (ts : List Span)
    (w : Where) (t : Span) (h : pickNow c dirty ts = some (w, t)) :
    t ∈ ts ∧ clean dirty t.start = true ∧
      (w = .above → past dirty t.stop = true) ∧
      (w = .around → clean dirty c.pos = true) :=
  Tuned.LeanLens.pickNow_current c dirty ts w t h

open Tuned.LeanLens in
theorem lens_line_wins (c : Cursor) (ts : List Span) (u : Span) (hu : u ∈ ts)
    (hl : u.start.line = c.pos.line) :
    ∃ t, pick c ts = some (.here, t) ∧ t.start.line = c.pos.line :=
  Tuned.LeanLens.line_wins c ts u hu hl

open Tuned.LeanLens in
theorem lens_goals_are_current (dirty : Option Pos) (errors : List Span)
    (t : Span) (h : after dirty errors t = .goals) :
    past dirty t.stop = true ∧ ∀ e ∈ errors, e.meets t = false :=
  Tuned.LeanLens.goals_are_current dirty errors t h

open Tuned.LeanLens in
theorem lens_before_is_current (dirty : Option Pos) (errors : List Span)
    (t : Span) (h : after dirty errors t ≠ .unread) :
    clean dirty t.start = true :=
  Tuned.LeanLens.before_is_current dirty errors t h

open Tuned.LeanLens in
theorem lens_table_agrees (text : List Char) (es : List Event) (b : List Char)
    (d : Option Nat) (h : (run (init text) es).table = some (b, d)) :
    Agree b (run (init text) es).text d :=
  Tuned.LeanLens.table_agrees text es b d h

open Tuned.LeanLens in
theorem lens_chain_connected (rows : List (List Char × List Char))
    (cur : List Char) : Connected rows cur (chain cur rows) :=
  Tuned.LeanLens.chain_connected rows cur

open Tuned.LeanLens in
theorem lens_shown_internal (os : List (List Char)) :
    (∀ o ∈ (shown os).dropLast, internal o = false) ∧
    (∀ o, (shown os).head? = some o → internal o = false) :=
  Tuned.LeanLens.shown_internal os

open Tuned.LeanLens in
theorem lens_operator_alone_hidden (o : List Char) (os : List (List Char))
    (h : internal o = true) : shown (o :: os) = [] :=
  Tuned.LeanLens.operator_alone_hidden o os h

open Tuned.LeanLens in
theorem lens_pick_macro_sound (c : Pos) (ms : List Span) (m : Span)
    (h : pickMacro c ms = some m) : m ∈ ms ∧ m.has c = true :=
  Tuned.LeanLens.pickMacro_sound c ms m h

open Tuned.LeanLens in
theorem lens_hidden_iff (isBlock : Bool) (before after : List String) :
    result isBlock before after = .hidden ↔
      isBlock = true ∧ after = ["no goals"] :=
  Tuned.LeanLens.hidden_iff isBlock before after

open Tuned.LeanLens in
theorem lens_changed_differs (isBlock : Bool) (before after : List String)
    (h : result isBlock before after = .changed) : after ≠ before :=
  Tuned.LeanLens.changed_differs isBlock before after h

open Tuned.LeanLens in
theorem lens_fresh_iff (before after : List String) (i : Nat)
    (h : i < after.length) :
    (fresh before after)[i]'(by simpa [fresh_length] using h) = true ↔
      after[i] ∉ before :=
  Tuned.LeanLens.fresh_iff before after i h

open Tuned.DiredReveal in
theorem reveal_unlisted_focuses (found center : Bool) :
    plan false found center = some (if center then .focusCenter else .focus) :=
  Tuned.DiredReveal.unlisted_focuses found center

open Tuned.DiredReveal in
theorem reveal_listed_found_gotos (center : Bool) :
    plan true true center = some (if center then .gotoCenter else .goto) :=
  Tuned.DiredReveal.listed_found_gotos center

open Tuned.DiredReveal in
theorem reveal_listed_missing_leaves_point (center : Bool) :
    plan true false center = none :=
  Tuned.DiredReveal.listed_missing_leaves_point center

open Tuned.DiredReveal in
theorem reveal_plan_sound (listed found center : Bool) (p : Plan)
    (h : plan listed found center = some p) :
    (listed = false ∧ (p = .focus ∨ p = .focusCenter) ∧
      ((p = .focusCenter) ↔ center = true)) ∨
    (listed = true ∧ found = true ∧ (p = .goto ∨ p = .gotoCenter) ∧
      ((p = .gotoCenter) ↔ center = true)) :=
  Tuned.DiredReveal.plan_sound listed found center p h

open Tuned.DiredReveal in
theorem reveal_missing_never_acts (center : Bool) (p : Plan) :
    plan true false center ≠ some p :=
  Tuned.DiredReveal.missing_never_acts center p

open Tuned.DiredReveal in
theorem reveal_center_only_with_an_action (listed found : Bool) :
    plan listed found true = none ↔ plan listed found false = none :=
  Tuned.DiredReveal.center_only_with_an_action listed found

/-! ### What the window says of a `rw`, a `simp` and an `omega` -/

open Tuned.LeanLensOmega in
theorem lens_groups_flatten (cont : String → Bool) (ls : List String) :
    (groups cont ls).flatten = ls :=
  Tuned.LeanLensOmega.groups_flatten cont ls

open Tuned.LeanLensOmega in
theorem lens_groups_nonempty (cont : String → Bool) (ls : List String) :
    ∀ g ∈ groups cont ls, g ≠ [] :=
  Tuned.LeanLensOmega.groups_nonempty cont ls

open Tuned.LeanLensOmega in
theorem lens_groups_tail_cont (cont : String → Bool) (ls : List String) :
    ∀ g ∈ groups cont ls, ∀ x ∈ g.tail, cont x = true :=
  Tuned.LeanLensOmega.groups_tail_cont cont ls

open Tuned.LeanLensOmega in
theorem lens_groups_head_free (cont : String → Bool) (ls : List String) :
    ∀ gs, groups cont ls = gs →
      ∀ g ∈ gs.tail, ∀ h ∈ g.head?, cont h = false :=
  Tuned.LeanLensOmega.groups_head_free cont ls

open Tuned.LeanLensOmega in
theorem lens_differing_sub (cont : String → Bool) (previous lines : List String) :
    ∀ x ∈ differing cont previous lines, x ∈ lines :=
  Tuned.LeanLensOmega.differing_sub cont previous lines

open Tuned.LeanLensOmega in
theorem lens_differing_keeps_heads (cont : String → Bool) (previous lines : List String) :
    ∀ g ∈ shownGroups cont previous lines, ∀ x ∈ g.tail, cont x = true :=
  Tuned.LeanLensOmega.differing_keeps_heads cont previous lines

open Tuned.LeanLensOmega in
theorem lens_differing_nonempty (cont : String → Bool) (previous lines : List String)
    (h : lines ≠ []) : differing cont previous lines ≠ [] :=
  Tuned.LeanLensOmega.differing_nonempty cont previous lines h

open Tuned.LeanLensOmega in
theorem lens_shown_new (cont : String → Bool) (previous lines : List String)
    (h : ∃ g ∈ groups cont lines, g ∉ groups cont previous) :
    ∀ g ∈ shownGroups cont previous lines, g ∉ groups cont previous :=
  Tuned.LeanLensOmega.shown_new cont previous lines h

open Tuned.LeanLensOmega in
theorem lens_shown_all (cont : String → Bool) (previous lines : List String)
    (h : ∀ g ∈ groups cont lines, g ∈ groups cont previous) :
    shownGroups cont previous lines = groups cont lines :=
  Tuned.LeanLensOmega.shown_all cont previous lines h

open Tuned.LeanLensOmega in
theorem lens_number_paren (ok : Char → Bool) (n : Nat) (h : 9 < n) :
    number ok n = s!"({n})" :=
  Tuned.LeanLensOmega.number_paren ok n h

open Tuned.LeanLensOmega in
theorem lens_digits_nodup : digits.Nodup := Tuned.LeanLensOmega.digits_nodup

open Tuned.LeanLensOmega in
theorem lens_split_join (s : List Char) :
    List.intercalate [','] (splitRaw 0 [] s) = s := by
  simpa using Tuned.LeanLensOmega.splitRaw_join s 0 []

open Tuned.LeanLensOmega in
theorem lens_terms_value (v : String → Int) (cs : List Int) (atoms : List String)
    (c : Int) : sumTerms v (terms cs atoms c) = dot v cs atoms + c :=
  Tuned.LeanLensOmega.terms_value v cs atoms c

open Tuned.LeanLensOmega in
theorem lens_terms_nonzero (cs : List Int) (atoms : List String) (c : Int) :
    ∀ t ∈ terms cs atoms c, t.1 ≠ 0 :=
  Tuned.LeanLensOmega.terms_nonzero cs atoms c

open Tuned.LeanLensOmega in
theorem lens_piece_faithful (t : Term) :
    (if (piece t).1 then -(((piece t).2.1 : Nat) : Int) else (((piece t).2.1 : Nat) : Int)) = t.1 :=
  Tuned.LeanLensOmega.piece_faithful t

open Tuned.LeanLensOmega in
theorem lens_read_length (len : Nat) (items : List Item) :
    (readItems len items).1.length = len :=
  Tuned.LeanLensOmega.read_length len items

open Tuned.LeanLensOmega in
theorem lens_read_get (len : Nat) (items : List Item) (k : Nat) (hk : k < len) :
    (readItems len items).1[k]? = some ((lastCoef (k + 1) items).getD 0) :=
  Tuned.LeanLensOmega.read_get len items k hk

open Tuned.LeanLensOmega in
theorem lens_read_const (len : Nat) (items : List Item) :
    (readItems len items).2 = (lastConst items).getD 0 :=
  Tuned.LeanLensOmega.read_const len items

open Tuned.LeanLensOmega in
theorem lens_scan_raw {α : Type} (find : List Char → Option (Nat × α)) (f : Nat)
    (l : List Char) : ((scan find f l).map Piece.raw).flatten = l :=
  Tuned.LeanLensOmega.scan_raw find f l

open Tuned.LeanLensOmega in
theorem lens_isort_sorted (l : List Nat) : List.Pairwise (· < ·) (isort l) :=
  Tuned.LeanLensOmega.isort_sorted l

open Tuned.LeanLensOmega in
theorem lens_mem_isort (l : List Nat) (x : Nat) : x ∈ isort l ↔ x ∈ l :=
  Tuned.LeanLensOmega.mem_isort l x

open Tuned.LeanLensOmega in
theorem lens_settle_prefix (c : Nat) (st : List Lv) (f : List String) :
    (settle c st f).2 <+: f :=
  Tuned.LeanLensOmega.settle_prefix c st f

open Tuned.LeanLensOmega in
theorem lens_settle_sorted (c : Nat) (st : List Lv) (f : List String) (h : Sorted st) :
    Sorted (settle c st f).1 :=
  Tuned.LeanLensOmega.settle_sorted c st f h

open Tuned.LeanLensOmega in
theorem lens_case_forgotten (c1 c2 : Nat) (l : Lv) (ls : List Lv) (f g : List String)
    (hl : l.col ≤ c1) (h12 : c1 < c2) :
    let e := enter c2 (l :: ls) f
    (enter c1 e.1 (e.2 ++ g)).2 = f :=
  Tuned.LeanLensOmega.case_forgotten c1 c2 l ls f g hl h12

open Tuned.LeanLensOmega in
theorem lens_omega_step_keeps_out (ok : Char → Bool) (st : St) (g : List String) :
    st.out <+: (step ok st g).out :=
  Tuned.LeanLensOmega.step_out_prefix ok st g

open Tuned.LeanLensOmega Tuned.LeanLens in
theorem lens_layout_ordered (above : Bool) (st : After) (res : Result) (steps said : Bool) :
    (layout above st res steps said).Pairwise (fun a b => rank a ≤ rank b) :=
  Tuned.LeanLensOmega.layout_ordered above st res steps said

open Tuned.LeanLensOmega Tuned.LeanLens in
theorem lens_layout_nodup (above : Bool) (st : After) (res : Result) (steps said : Bool) :
    (layout above st res steps said).Nodup :=
  Tuned.LeanLensOmega.layout_nodup above st res steps said

open Tuned.LeanLensOmega Tuned.LeanLens in
theorem lens_layout_suggestion_needs_goals (above : Bool) (st : After) (res : Result)
    (steps said : Bool) (h : Part.suggestion ∈ layout above st res steps said) :
    st = .goals ∧ said = true :=
  Tuned.LeanLensOmega.layout_suggestion_needs_goals above st res steps said h

open Tuned.LeanLensOmega Tuned.LeanLens in
theorem lens_layout_after_needs_change (above : Bool) (st : After) (res : Result)
    (steps said : Bool) (h : Part.after ∈ layout above st res steps said) :
    st = .goals ∧ res = .changed :=
  Tuned.LeanLensOmega.layout_after_needs_change above st res steps said h

open Tuned.LeanLensOmega Tuned.LeanLens in
theorem lens_layout_unread_stale_failed (above : Bool) (res : Result) (steps said : Bool) :
    layout above .unread res steps said = [.note] ∧
    layout above .stale res steps said = [.before, .note] ∧
    layout above .failed res steps said = [.before, .failed] :=
  Tuned.LeanLensOmega.layout_unread_stale_failed above res steps said

/-! ## The role of a buffer -/

theorem window_role_of_first (b : Tuned.WindowRole.Buffer)
    (before after : List Tuned.WindowRole.Tool) (t : Tuned.WindowRole.Tool)
    (hb : ∀ s ∈ before, s.owns b = false) (ht : t.owns b = true) :
    Tuned.WindowRole.role (before ++ t :: after) b = t.role :=
  Tuned.WindowRole.role_of_first b before after t hb ht

theorem window_tool_mode_not_source (ts : List Tuned.WindowRole.Tool)
    (b : Tuned.WindowRole.Buffer) (t : Tuned.WindowRole.Tool) (ht : t ∈ ts)
    (h : t.hasMode b = true) : Tuned.WindowRole.isSource ts b = false :=
  Tuned.WindowRole.tool_mode_not_source ts b t ht h

theorem window_source_is_source (b : Tuned.WindowRole.Buffer)
    (hm : b.modes.head? ≠ some "source")
    (h : Tuned.WindowRole.role Tuned.WindowRole.tools b = "source") :
    Tuned.WindowRole.isSource Tuned.WindowRole.tools b = true :=
  Tuned.WindowRole.source_is_source b hm h

/-! ## The loader of a blank window -/

theorem center_loader_fits (width text : Nat) (h : text ≤ width) :
    Tuned.CenterLoader.pad width text + text ≤ width :=
  Tuned.CenterLoader.fits width text h

theorem center_loader_centred (width text : Nat) (h : text ≤ width) :
    let right := width - text - Tuned.CenterLoader.pad width text
    Tuned.CenterLoader.pad width text ≤ right ∧
      right ≤ Tuned.CenterLoader.pad width text + 1 :=
  Tuned.CenterLoader.centred width text h

theorem center_loader_wide_starts_at_edge (width text : Nat) (h : width ≤ text) :
    Tuned.CenterLoader.pad width text = 0 :=
  Tuned.CenterLoader.wide_starts_at_edge width text h

theorem center_loader_row_on_screen (height : Nat) (h : 0 < height) :
    Tuned.CenterLoader.row height < height :=
  Tuned.CenterLoader.row_on_screen height h

/-! ## Which program evaluates a form -/

open Tuned.AsyncProgram in
theorem async_program_symbols (usable bare : Bool) (budget : Nat) (f : Form)
    (h : choose usable bare budget f = .fast) (s : Sym) (o : Occurs (.sym s) f) :
    s.interned = true ∧ (s.known = true → s.constant = true ∨ s.allowed = true ∨ s.definer = true) ∧
      (s.reserved = true → s.constant = true ∨ s.allowed = true ∨ s.definer = true) :=
  fast_symbols usable bare budget f h s o

open Tuned.AsyncProgram in
theorem async_program_definitions (usable bare : Bool) (budget : Nat) (f : Form)
    (h : choose usable bare budget f = .fast) (s : Sym) (d : Form) (hs : s.definer = true)
    (o : Occurs (.cons (.sym s) d) f) : ∃ n rest, d = .cons (.sym n) rest ∧ isNew n = true :=
  fast_definitions usable bare budget f h s d hs o

open Tuned.AsyncProgram in
theorem async_program_readable (usable bare : Bool) (budget : Nat) (f : Form)
    (h : choose usable bare budget f = .fast) : ¬ Occurs .other f :=
  fast_readable usable bare budget f h

open Tuned.AsyncProgram in
theorem async_program_emacs_unless_asked (usable bare : Bool) (budget : Nat) (f : Form)
    (h : usable = false ∨ bare = false) : choose usable bare budget f = .emacs :=
  emacs_unless_asked usable bare budget f h

open Tuned.AsyncProgram in
theorem async_program_fits_iff (budget : Nat) (f : Form) (h : f.size ≤ budget) :
    fits budget f = true ↔ Good f :=
  fits_iff budget f h

end Tuned.Spec
