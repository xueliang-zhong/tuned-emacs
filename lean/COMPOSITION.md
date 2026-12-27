# Composition and timing specification

Goal: show that the features of `lisp/` work together under any order of
events.  The proofs are in [`Tuned/Composition.lean`](Tuned/Composition.lean).
Scope: every file of `lisp/` (section 7).  Proved first: spinner slot, mode
line columns, asynchronous results, Git status's stop rule and the shared Org
clock.

## 1. State

| Part | Contents |
|---|---|
| Buffer | alive or not, repository, cached branch, major mode |
| Window | ordered list: buffer shown, width, panel or not, selected, `winum` number |
| Spinner slot | per buffer: none, waiting, shown or lingering; label, frame limit |
| Clock | at most one timer per buffer, and **who owns it** |
| Async task | number, owner buffer, queue key, running, stopping or finished |
| Repository | the HEAD on disk |

## 2. Events

- User: switch buffer; split, close or resize a window; open or close a
  panel; kill a buffer; C-g.
- Async: task start, output, exit, timeout, cancel.
- Timers: spinner appears, frame tick, frame limit, delayed hide.
- Outside: another process checks out a branch; Emacs gets the focus back.

## 3. Properties

**Spinner**

- S1 While a buffer has unfinished work, its slot stays.
- S2 A shown slot is drawn, and the buffer's clock is its own.
- S3 When all work has ended, a bounded number of timer events leaves the slot
  empty, the tint removed and no timer.
- S4 Killing a buffer leaves no repeating timer.

**Asynchronous results**

- A1 A result reaches only the buffer that asked for it; a dead buffer gets
  none.
- A2 The result of an older request never overwrites a newer one.
- A3 At most one live process per queue key (proved in `Tuned.AsyncQueue`).

**Mode line**

- M1 At any width, the window number, the state and the spinner are kept
  before the branch and the file type.
- M2 As a window narrows, sections disappear in a fixed order.
- M3 With several windows the numbers differ; with one, none is shown.
- M4 Windows showing one buffer draw the same spinner state.
- M5 After a refresh event (visit, save, mode change, window buffer change,
  Magit refresh, focus) the branch equals the repository's HEAD.  Between
  refreshes it may be stale.

**Windows**

- W1 After any event there is at least one editing window.
- W2 Opening and then closing a panel restores the editing layout.

## 4. Gaps found, and what became of them

| Behaviour | Broke | Now |
|---|---|---|
| `org-indent` finishing stopped a running Babel block's clock, and a block started during indenting got no frames | S2 | fixed: a loader per feature in each buffer |
| Another loader blanked or stopped a shown slot | S2 | fixed with the above |
| A slot past `:limit` stayed busy, tinted and blank | S2 | fixed: the slot goes |
| A long branch or name pushed the loader out of the window | M1 | fixed: the name is cut, then the branch dropped |
| The help list showed a command the key did not run | | fixed |
| `tuned-worker--stamp` without a table returned nil | | fixed |
| A refresh during a commit or push left "Refreshing" on the busy queue | | fixed |
| Two repositories of one directory name shared a status buffer, watching only the first | | fixed: a buffer each |
| A file switched to in a filled frame left the screen when the panels came back | W2 | fixed |
| Deleting the window that filled the frame lost a panel and the source buffer | W2 | fixed: the next toggle recovers |
| Two operations in one buffer, the first to end stopping the slot | S1 | open; no feature was found to reach it |

Checked and not a gap, and replayed against real processes in
`tuned-pure-model-results-agree`: a process that has exited but whose sentinel has not
run is still cancelled by a newer request, because `tuned-async-live-p` asks
the task's status.

## 5. Assumptions about Emacs, to be checked in a real Emacs

- H1 Timers and process callbacks run only between commands, or while a
  command waits.
- H2 C-g may interrupt any code not under `inhibit-quit`.
- H3 A process sentinel may be lost or late (`tuned-async` has a reaper).
- H4 Redisplay reads state and does not change it.

## 6. Method

1. A state machine per group of interacting features.
2. Each property is an invariant, proved for every event.
3. Replay generated event sequences in Emacs and compare the states.
4. Where a proof fails, give the event sequence and reproduce it; ask before
   changing Lisp.

## 7. Every file of `lisp/`

Status: **seq** = has a proof over event sequences in `Tuned.Composition`;
**fn** = only single functions are modelled, in the audited list
(`Tuned/Spec.lean`); **fn\*** = models exist but are **not** in the audited
list or the manifest, so nothing checks that they still match the Lisp;
**none** = nothing yet.

### Asynchronous work and loaders

Properties: A1, A2, A3, S1 to S4.

| File | Shares | To prove together | Status |
|---|---|---|---|
| `tuned-async` | processes, queues, timers | every end flow runs once; cancel, timeout and queue in any order | seq (slot, queue); more fn* |
| `tuned-async-evaluate` | child Emacs, request ids | a reply reaches its own request; a dead child fails each once | none |
| `tuned-git-core` | Git processes, queue key | reads never overwrite newer reads; one writer per repository | fn (more open) |
| `tuned-git-status` | queue, slot, windows | refresh during a write queue; point and folds survive a redraw | seq |
| `tuned-git-commands` | async, slot, windows | blame buffer killed or re-run while loading | fn |
| `tuned-git-show` | async slot, own clock | a newer commit cancels the older; loader ends | fn |
| `tuned-spinner` | one clock per buffer | S2 to S4 | seq (slot); more fn* |
| `tuned-ivy-spinner` | minibuffer clock, search process | only the newest search stops the loader | none |
| `tuned-org-babel-async` | overlays, clock, processes | several blocks, edits and kills while running | seq (clock) |
| `tuned-lookup` | async, slot, window | a later lookup wins | fn |
| `tuned-spell` | async, ivy | text edited before the answer arrives | fn |
| `tuned-package-install`, `tuned-package-fetch` | processes, package list | install during another install | fn* (fetch only) |
| `tuned-native-compile` | processes, queue, list buffer | cancel and retry while running | none |
| `tuned-worker` | child Emacs, doc cache | a stale or partial file never enters the cache | fn |
| `tuned-jobs` | registry of all tasks | the list matches the live processes after any order | fn; more fn* |
| `tuned-languages` | grammar processes, mode switch | install finishing after the buffer changed | fn |

### Windows, panels and buffers

Properties: W1, W2.

| File | Shares | To prove together | Status |
|---|---|---|---|
| `tuned-windows` | display policy | every opener keeps panels out of editing | fn |
| `tuned-panel` | side windows, tabs, maximize | any order of toggle, tab switch, maximize and kill restores the layout | seq (filled frame); fn |
| `tuned-quickfix` | a panel, result buffer | next and previous after the list changes | fn |
| `tuned-dired` | listing, preview, timers, two loaders | a preview never shows an entry point has left | fn; more fn* |
| `tuned-tagbar` | side window, timers, hooks | follows the current buffer across switches and kills | fn |
| `tuned-eshell`, `tuned-scratch-buffer` | panel tabs | killed tab leaves no placeholder | none |
| `tuned-home` | startup window, recent files, timer | files opened before the home screen is drawn | fn |

### Input, minibuffer and display

Properties: M1 to M5, plus input order.

| File | Shares | To prove together | Status |
|---|---|---|---|
| `tuned-modeline` | mode line format, hooks | M1 to M5 | seq (columns) |
| `tuned-completion` | post-command hook, timer, overlay | keys typed while the menu is stale | fn |
| `tuned-ivy` | minibuffer keys, advice | input before candidates arrive | fn |
| `tuned-key-bindings`, `tuned-help` | keymaps | what help lists is what the key runs | fn (proved) |
| `tuned-org-indent` | idle timer, advice, overlays | edits while a buffer is still being indented | fn* |
| `tuned-tmux-terminal` | focus, clipboard, file revert | a file changed while it has unsaved edits | fn |
| `tuned-themes` | faces | theme change while a mode line is tinted | none |

### Startup, diagnosis and the rest

| File | Shares | To prove together | Status |
|---|---|---|---|
| `tuned-early`, `tuned-bootstrap`, `tuned-core`, `tuned-crafted`, `tuned-idle-preload` | load order, idle timers | a key typed before preload finishes does the same thing | fn |
| `tuned-perf-trace`, `tuned-perf-probes` | advice on other features | tracing on or off changes no result | fn* (ring buffer) |
| `tuned-doctor`, `tuned-parity` | read only | no shared state | fn; more fn* |
| `tuned-lean`, `tuned-gpu-metal` | font lock | no shared state | not needed |

### Models outside the audited list

`AsyncAttempts`, `DiredProbe`, `DiredReveal`, `DoctorVersion`, `FetchJobs`, `OrgIndent`,
`OrgIndentRuns`, `RingBuffer`, `Spinner`, `SpinnerModeLine`, `SpinnerTiming`.

## 8. Order of work

0. Bring those 10 into `Spec.lean` and the manifest, with differential tests,
   and fix whatever no longer matches the Lisp.
1. Git status with `tuned-git-core` and the queue: busiest shared state.
2. Panels with `tuned-windows`, quickfix, Dired and Tagbar.
3. The other asynchronous users, on the `Results` model.
4. Input order: completion, ivy, org-indent, startup.
