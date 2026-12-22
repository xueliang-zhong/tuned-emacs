# What `lean-cover` found in `lisp/`

An entry is here when it is false and somebody showed it in a real Emacs.

## A child of a finished task could block Emacs

Fixed 2026-12-22. Found by the rule `ends`, in `tuned-async--reap-task`:

```elisp
(while (and (not (process-get proc 'tuned-async-finished))
            (accept-process-output proc 0 nil 1)))
```

The loop took for granted that a dead process stops giving output. A child may
still hold the pipe and write to it, and Emacs waited for as long as it did.

**Shown:** a shell that exits and leaves `yes` running for 4 seconds.

| Emacs is blocked for         | Before | After  |
|------------------------------|--------|--------|
| reaper, after a lost sentinel | 2.5 to 4 s | 0.02 s |
| the usual way, by the sentinel | 3.8 s  | 0.06 s |

The usual way was not what the rule pointed at. It has the same fault, and it is
the one that a user would meet.

**The first fix was proved and did not work.** It put a limit on the Lisp loop,
and Lean showed that the loop ends. But one single `accept-process-output` reads
from a dead process, in C, until the pipe is empty. The proof rests on "an unknown
call comes back", and that was what failed. Timing the new code showed it.

**The fix** is in the filter, the only Lisp that runs inside that C loop
(`tuned-async--count-leftover`). What a process wrote itself is in the pipe when it
exits, so after as much as a pipe holds, all of it has been read, and the filter
stops the reading. Nothing of the task's own output is lost.

**What changed here:** a call to `accept-process-output` now has an entry `ends` of
its own, which no proof closes.
