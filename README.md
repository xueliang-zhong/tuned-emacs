# tuned-emacs
An Emacs distribution focused on a snappy, responsive user experience, tuned with trace-guided optimizations.

Each optimization starts from a Perfetto trace of a slow path: record it, find
the block that holds the UI thread, and change that. The trace below is one of
those recordings.

![Perfetto trace of Emacs with tuned-emacs](emacs-trace-example.png)

## Features and Optimizations

Each item links to the report that describes the measurement and the change.

- **All optimizations are implemented in Emacs Lisp.**
- Blocking operations are found with **Perfetto trace analysis** and
  fixed with asynchronous rewrites or configuration changes. The
  analyses are in [reports/](reports/).
- **Perfetto tracing support.** `tuned-perf-trace-start` and
  `tuned-perf-trace-stop` record commands, timers, process callbacks,
  GC and redisplay frames (with jank marks) to a JSON file that can be
  analyzed in the Perfetto UI or by agents. See
  [lisp/tuned-perf-trace.el](lisp/tuned-perf-trace.el).
- **Avoid native-compile everything, allow the user to choose what to
  native-compile.**  `tuned-native-compile-selection` lists the
  packages and tuned-emacs modules worth native-compiling. Evaluate
  the lines you want; each one compiles in the background.
- **Byte-compile in the background, on any Emacs.**
  `tuned-byte-compile-selection` does the same with byte compilation,
  and works without native compilation. The Home screen's [N] link opens
  whichever selection this Emacs supports. Both share one queue and
  monitor, so one child Emacs runs at a time.
- **Help keys: `?` in tuned-emacs buffers, `SPC ?` anywhere, and no Vim key
  taken.** In Evil's normal state, `?` in Dired, Git status, the jobs list,
  the doctor, the tagbar and every other tuned-emacs buffer lists the keys
  that work there, each with what it does. `SPC ?` is the universal help key
  and works in every buffer: in a tuned-emacs buffer it opens the same list
  as `?`, and anywhere else it lists every key bound now, from the `SPC`
  tree, Evil's states and the global keys. Type to filter either list, RET
  runs the command picked, and C-g leaves. On the Home screen `?` lists
  every key binding. Ordinary
  file buffers keep Vim's `?` (search backward). A test checks that every
  tuned-emacs mode binds `?`. See [lisp/tuned-help.el](lisp/tuned-help.el).
- **One quickfix list, as in Vim (`tuned-quickfix`).** C-c C-o in any ivy
  list (swiper, ripgrep, M-x and the rest) puts its candidates in the one
  quickfix window at the bottom of the frame. The new list replaces the last
  one, instead of opening another *ivy-occur* buffer each time. RET opens an
  item, `:cn` and `:cp` or `]q` and `[q` step through the list from any
  window, and `:copen` and `:cclose` show and hide it. See
  [lisp/tuned-quickfix.el](lisp/tuned-quickfix.el).
- **Tools in a side panel with tabs (`tuned-panel-mode`).** Dired, Git
  status, the tagbar and eshell share one panel on the right of the frame
  (`tuned-panel-side` can put it on the left, top or bottom),
  as in an IDE, and the source windows keep the rest. A tab line at the top
  of the panel has a tab per tool buffer; click one, or press C-<tab> or
  `gt`, to switch. As in Chrome on Windows, C-PgDn and C-PgUp switch too
  and C-t opens a new tab. The + at its end opens a page in the panel, as
  the new tab of the Claude app does: every tool with the keys that open it, and
  RET or a click opens one. The x on the selected tab closes it. `SPC .`
  (or the Home screen's link) hides and shows the panel.
  Files opened from the panel go to a source window. The mode is off by default. See
  [lisp/tuned-panel.el](lisp/tuned-panel.el).
- **Async Git status (`tuned-git-status`).** A git status buffer that
  works like magit-status, so opening it does not block the UI. The
  git commands run in parallel, and only the render runs on the UI
  thread. See [magit-status-perf-tuning](reports/magit-status-perf-tuning.md).
- **Background package install.** `tuned-package-install` - a
  `package-install` rewrite, which runs the install in a child Emacs,
  so the network wait and unpacking no longer freeze the editor.  See
  [package-install-perf-tuning](reports/package-install-perf-tuning.md).
- **Async man lookup (`tuned-lookup`) - an `evil-lookup` rewrite.**
  The page is fetched with `man` in the background, and a newer lookup
  cancels an older one. Emacs Lisp symbols open `describe-symbol`
  immediately. See [evil-lookup-perf-tuning](reports/evil-lookup-perf-tuning.md).
- **Faster large Org files opening.** Large org files are tuned for
  opening speed: e.g. buffers over 1 MB open unfolded instead of
  folding every heading, and `org-indent` works in short idle slices
  with a visible spinner. See [org-perf-tuning](reports/org-perf-tuning.md).
- **Less garbage collection while typing.** The allocation budget is raised
  after startup, and collections run when Emacs is idle.
- **Background Org shell blocks.** Org code blocks with `:async yes`
  run in the background, stream their output and can be cancelled. See
  [lisp/tuned-org-babel-async.el](lisp/tuned-org-babel-async.el).

## Installing

```bash
bash bin/tuned install
bash bin/tuned sync
bash bin/tuned doctor
bash bin/tuned run
bash bin/tuned bench startup
```

`install` sets up the profile, `sync` fetches and compiles packages, `doctor`
checks the setup, and `run` starts Emacs with it. `bench startup` measures
startup over repeated batch starts and writes a median/p95 report under
`reports/startup/`; CI runs it measure-only. `install/emacs-setup.sh`
is a compatibility shim for the old command names.

## CI status

| Platform | Status |
|----------|--------|
| Linux | [![tuned-emacs (Linux)](https://github.com/xueliang-zhong/tuned-emacs/actions/workflows/tuned-emacs-linux.yml/badge.svg)](https://github.com/xueliang-zhong/tuned-emacs/actions/workflows/tuned-emacs-linux.yml) |
| Windows | [![tuned-emacs (Windows)](https://github.com/xueliang-zhong/tuned-emacs/actions/workflows/tuned-emacs-windows.yml/badge.svg)](https://github.com/xueliang-zhong/tuned-emacs/actions/workflows/tuned-emacs-windows.yml) |

Each badge shows the latest run of that platform's workflow on `main`: install
and the unit tests in `tests/`.
