# How to analyse the perf traces

Each `emacs-trace-YYYYMMDD-HHMMSS.json` in this folder is one
recording made by `tuned-perf-trace-start` / `tuned-perf-trace-stop`
commands. The timestamp in the name is when the recording started, The
files stay on this machine; nothing is uploaded.

## Open a trace in the Perfetto UI

1. In Emacs, run `M-x tuned-perf-trace-browse`. This shows this folder in
   Dired with the newest trace selected; in a graphical Emacs it also opens
   <https://ui.perfetto.dev>. The `P` key on the Home Screen only shows the
   folder.
2. In the Perfetto page, choose **Open trace file** and pick the selected
   JSON file, or drag it into the page.

The trace shows the main thread, timers, commands, redisplay frames (with
jank marks), completion, file opens and garbage collection on a timeline.

## Ask an AI agent to analyse the newest trace

Give the agent this prompt, from the tuned-emacs checkout:

```
Analyse the newest trace file in the traces folder and give a detailed analysis:
overall busy and idle time, the longest main-thread blocks, redisplay jank,
timers, commands, completion, file opens and GC. Name the newest file you used,
and suggest what to measure next. Do not change any files.
```

The agent should read the JSON directly: `traceEvents` holds the events, and
the `metadata` object holds the Emacs version and the frame and jank counts.
