#!/usr/bin/env python3
"""Type the same keys into `emacs -nw' and `lemacs -nw' and compare what comes of them.

keys.py [-v] [SUITE...]   suites: plain, evil (needs EVIL=directory of evil), tuned (needs PROFILE=directory with an
init.el, which is copied for each case; links in it stay links)
ONLY=file limits it to the cases whose keys are lines of the file.  JOBS=2 runs two cases at a time;
the cases mostly wait, but each has two editors.  CACHE=directory keeps what Emacs did, which
is the same as long as Emacs, evil, the text and the keys are.
The terminal is called `linux', because Emacs asks an xterm questions and waits for the answers.
Each case is a text, and keys as in `key-description'.  Compared are the file that is saved at the
end, point, the kill ring, the windows and, for evil, the state."""
import codecs, fcntl, hashlib, json, os, pty, re, select, shutil, signal, struct, subprocess, sys, tempfile, termios, time
from concurrent.futures import ThreadPoolExecutor
here = os.path.dirname(os.path.abspath(__file__))
LEMACS = os.environ.get('BIN', here + '/../.lake/build/bin/lemacs')
EMACS = os.environ.get('EMACS', 'emacs')
NAMED = {'RET': b'\r', 'TAB': b'\t', 'ESC': b'\x1b', 'SPC': b' ', 'DEL': b'\x7f', '<up>': b'\x1b[A', '<down>': b'\x1b[B', '<right>': b'\x1b[C',
         '<left>': b'\x1b[D', '<home>': b'\x1b[H', '<end>': b'\x1b[F', '<delete>': b'\x1b[3~', '<next>': b'\x1b[6~', '<prior>': b'\x1b[5~'}

def key(w):
    if w in NAMED: return NAMED[w]
    m = re.match(r'(C-|M-|C-M-)(.+)$', w)
    if m:
        k = key(m.group(2))
        if 'C-' in m.group(1): k = b'\0' if k in b'@ ' else bytes([ord(k.upper()) & 31])
        return b'\x1b' + k if 'M-' in m.group(1) else k
    return w.encode()

def run(argv, keys, env):
    pid, fd = pty.fork()
    if pid == 0:
        time.sleep(.05); os.execvpe(argv[0], argv, dict(os.environ, TERM='linux', LC_ALL='en_US.UTF-8', **env))
    fcntl.ioctl(fd, termios.TIOCSWINSZ, struct.pack('HHHH', 24, 80, 0, 0))
    alive = True
    def pump(quiet, limit):
        """Wait until nothing was written for QUIET seconds."""
        nonlocal alive
        end = time.time() + limit
        while alive and time.time() < end:
            if not select.select([fd], [], [], quiet)[0]: return
            try: d = os.read(fd, 65536)
            except OSError: d = b''
            if not d: alive = False
    # Both programs write a file when they are about to read keys.
    end = time.time() + 90   # a busy computer needs long; an idle one goes on at once
    while alive and time.time() < end and not os.path.exists(env['KEYS_REPORT'] + '.ready'): pump(.05, .1)
    pump(.15, 2)
    for w in keys:
        if not alive: break
        # An ESC by itself has to stand alone for a while.
        os.write(fd, key(w)); pump(.15 if w == 'ESC' else .03, 2)
    end = time.time() + 60
    while alive and time.time() < end: pump(.2, 1)
    if alive: os.kill(pid, signal.SIGKILL)
    os.waitpid(pid, 0); os.close(fd)
    return not alive

REPORT = '''(progn (setq make-backup-files nil create-lockfiles nil auto-save-default nil inhibit-startup-screen t kill-buffer-query-functions nil)
 (add-hook 'window-setup-hook (lambda () (run-with-timer 0 nil (lambda () (write-region "" nil (concat (getenv "KEYS_REPORT") ".ready") nil 'quiet)))))
 (add-hook 'kill-emacs-hook (lambda () (let ((s (format "point %S kill %S windows %d buffer %s mark %S%s" (point) (and kill-ring (substring-no-properties (car kill-ring))) (length (window-list)) (buffer-name) mark-active
   (if (bound-and-true-p evil-mode) (format " state %s" evil-state) "")))) (write-region s nil (getenv "KEYS_REPORT") nil 'quiet)))))'''

def case(suite, text, keys):
    d = tempfile.mkdtemp(); out = []
    try:
        # No native compilation: it goes on in the background, long after the Emacs that began it has ended.
        args = ['-Q', '-nw', '--eval', '(setq native-comp-jit-compilation nil native-comp-enable-subr-trampolines nil)']
        if suite == 'evil': args += ['-L', os.environ['EVIL'], '--eval', "(progn (setq evil-undo-system 'undo-redo evil-search-module 'evil-search) (require 'evil) (evil-mode 1))"]
        if suite == 'tuned': args = ['-nw'] + args[2:]
        end = (['ESC', 'ESC'] if suite == 'tuned' else ['ESC'] if suite == 'evil' else []) + ['C-x', 'C-s', 'C-x', 'C-c']
        kept = None
        if 'CACHE' in os.environ:
            kept = os.path.join(os.environ['CACHE'], hashlib.sha256(json.dumps([VERSION, args, REPORT, text, keys, end]).encode()).hexdigest())
        for name, prog in (('emacs', EMACS), ('lemacs', LEMACS)):
            if name == 'emacs' and kept and os.path.exists(kept): out.append(tuple(json.load(open(kept)))); continue
            f = f'{d}/{name}/a.txt'; os.mkdir(f'{d}/{name}'); open(f, 'w').write(text)
            env = {'KEYS_REPORT': f'{d}/{name}/report'}
            if name == 'lemacs': env['EMACSLOADPATH'] = LIB
            more = []
            if suite == 'tuned':
                shutil.copytree(os.environ['PROFILE'], f'{d}/{name}/profile', symlinks=True); more = [f'--init-directory={d}/{name}/profile']
            done = run([prog] + args + more + ['--eval', REPORT, f], keys.split() + end, env)
            r = open(f'{d}/{name}/report').read() if os.path.exists(f'{d}/{name}/report') else 'no report'
            out.append((open(f).read(), r if done else 'did not end; ' + r))
            if name == 'emacs' and kept and done:
                os.makedirs(os.environ['CACHE'], exist_ok=True); json.dump(out[0], open(kept, 'w'))
        return out
    finally: shutil.rmtree(d)

def suite(name):
    return [c.split('\t') for c in (l.rstrip('\n') for l in open(f'{here}/keys/{name}.txt')) if c and not c.startswith('#')]

LIB = subprocess.run([EMACS, '-Q', '--batch', '--eval', '(princ (mapconcat (function identity) (seq-filter (function file-directory-p) load-path) ":"))'], capture_output=True, text=True).stdout
VERSION = subprocess.run([EMACS, '--version'], capture_output=True, text=True).stdout
verbose = '-v' in sys.argv; names = [a for a in sys.argv[1:] if a != '-v'] or ['plain'] + (['evil'] if 'EVIL' in os.environ else [])
bad = 0
for n in names:
    cases = suite(n)
    if 'ONLY' in os.environ: only = open(os.environ['ONLY']).read().split('\n'); cases = [c for c in cases if c[1] in only]
    with ThreadPoolExecutor(int(os.environ.get('JOBS', 1))) as p: results = list(p.map(lambda c: case(n, codecs.decode(c[0], 'unicode_escape').encode('latin1').decode(), c[1]), cases))
    good = 0
    for c, (e, l) in zip(cases, results):
        if e == l: good += 1
        else: bad = 1; print(f'{c[1]}\n  text   {c[0]!r}\n  emacs  {e}\n  lemacs {l}')
        if verbose and e == l: print('ok', c[1], e)
    print(f'{n}: {good} of {len(cases)} agree')
    sys.stdout.flush()
sys.exit(bad)
