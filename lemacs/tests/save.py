#!/usr/bin/env python3
"""Save files with `emacs -nw` and `lemacs -nw`: what stands in the directory afterwards must be the same,
texts, backups and permissions.  Names of cases as arguments limit it to these.  LAZY=2 waits twice as long."""
import fcntl, getpass, os, pty, select, shutil, signal, socket, struct, sys, tempfile, termios, threading, time

BIN = os.environ.get('BIN') or os.path.join(os.path.dirname(os.path.abspath(__file__)), '../.lake/build/bin/lemacs')
EMACS = os.environ.get('EMACS', 'emacs')
LAZY = float(os.environ.get('LAZY', 1))
SAVE, QUIT = b'\x18\x13', b'\x18\x03'

def drive(argv, keys):
    pid, fd = pty.fork()
    if pid == 0: os.execvpe(argv[0], argv, dict(os.environ, TERM='linux', LC_ALL='en_US.UTF-8'))
    fcntl.ioctl(fd, termios.TIOCSWINSZ, struct.pack('HHHH', 24, 80, 0, 0))
    def pump(t):
        end = time.time() + t * LAZY
        while time.time() < end:
            if select.select([fd], [], [], max(0, end - time.time()))[0]:
                try:
                    if not os.read(fd, 65536): return
                except OSError: return
    pump(1.3)
    for k in keys:
        if isinstance(k, float): pump(k)
        else:
            try: os.write(fd, k)
            except OSError: break
            pump(.25)
    pump(.4)
    try: os.kill(pid, signal.SIGKILL)
    except ProcessLookupError: pass
    os.waitpid(pid, 0); os.close(fd)

def write(text):
    def f(name):
        with open(name, 'wb') as h: h.write(text if isinstance(text, bytes) else text.encode())
    return f

def lock(name):
    """As if this process edited the file."""
    os.symlink(f'{getpass.getuser()}@{socket.gethostname()}.{os.getpid()}', os.path.join(os.path.dirname(name), '.#f.txt'))

# NAME: keys, what is done to the file before, and (SECONDS, what is done to it) while the editor runs.
CASES = {
    'plain': ([b'X', SAVE, .4, QUIT], None, None),
    'twice': ([b'X', SAVE, .4, b'Y', SAVE, .4, QUIT], None, None),
    'narrowed': ([b'\x0e\x00\x0e\x18nn', .3, b'y', .2, b' ', .2, b'Z', SAVE, .5, QUIT], None, None),
    'read-only': ([b'X', .2], lambda f: os.chmod(f, 0o440), None),
    'changed outside': ([2.0, b'X', .5, b'y', .3, SAVE, .5, b'yes\r', .5], None, (2.2, write('from outside\n'))),
    'asked at the end': ([b'X', QUIT, .4, b'y', .5], None, None),
    'no newline': ([b'X', SAVE, .5], write('no newline'), None),
    'saved by itself': ([b'\x1b:(setq auto-save-timeout 1)\r', .3, b'X', 2.2, b'Y', .2], None, None),
    'recovered': ([b'\x1bxrecover-this-file\r', .8, b'yes\r', .6, SAVE, .5], lambda f: (os.utime(f, (1, 1)), write('from the crash\n')(os.path.join(os.path.dirname(f), '#f.txt#'))), None),
    'auto-save file goes': ([b'\x1b:(setq auto-save-timeout 1)\r', .3, b'X', 2.2, SAVE, .4], None, None),
    'reverted': ([2.2, b'\x1bxrevert-buffer\r', .5, b'yes\r', .4, b'X', SAVE, .4], None, (2.0, write('from outside\n'))),
    'ends of line of Windows': ([b'X\r', SAVE, .4], write(b'one\r\ntwo\r\n'), None),
    'both ends of line': ([b'X\r', SAVE, .4], write(b'one\r\ntwo\nthree\n'), None),
    'Latin-1': ([b'X\r', SAVE, .4], write(b'caf\xe9\nna\xefve\r\n'), None),
    'bytes': ([b'X\r', SAVE, .4], write(b'a\x81\xff\n\x00\x01\r\n'), None),
    'no text at all': ([b'X\r', SAVE, .4], write(b'\x81\x82\xff\r\n\xc3\xa9\r\n'), None),
    'UTF-8': ([b'X\r', SAVE, .4], write('h\u00e9llo \u4f60\u597d \U0001f600\n'), None),
    'locked, not edited': ([b'X', .6, b'q', .3, SAVE, .4], lock, None),
    'locked, edited': ([b'X', .6, b'p', .3, SAVE, .6, b'p', .5], lock, None),
    'where backups are off': ([b'X', SAVE, .4], None, None),
    'other name': ([b'X', b'\x18\x17', .3, b'g.txt\r', .6], None, None),
}

def case(prog, name, keys, before, during):
    d = tempfile.mkdtemp(dir=None if 'off' in name else DIR)   # no backups are made where TMPDIR says
    f = os.path.join(d, 'f.txt'); write('one\ntwo\nthree\n')(f); os.chmod(f, 0o640)
    if before: before(f)
    t = during and threading.Timer(during[0] * LAZY, lambda: during[1](f))
    if t: t.start()
    drive([prog, '-nw', '-Q', f], keys)
    if t: t.join()
    r = {}
    for x in sorted(os.listdir(d)):
        if x.startswith('.#'): continue   # a lock of an editor that was killed
        p = os.path.join(d, x); mode = os.stat(p).st_mode & 0o777; os.chmod(p, mode | 0o400)
        with open(p, 'rb') as h: r[x] = (oct(mode), h.read())
    shutil.rmtree(d)
    return r

DIR = tempfile.mkdtemp(dir=os.path.dirname(os.path.abspath(__file__)))
bad = 0
names = sys.argv[1:] or list(CASES)
for name in names:
    got = {}
    ts = [threading.Thread(target=lambda p=p: got.__setitem__(p, case(p, name, *CASES[name]))) for p in (EMACS, BIN)]
    for t in ts: t.start()
    for t in ts: t.join()
    if got[EMACS] != got[BIN]: bad += 1; print(f'{name}\n  emacs  {got[EMACS]}\n  lemacs {got[BIN]}')
shutil.rmtree(DIR, ignore_errors=True)
print(f'save: {len(names) - bad} of {len(names)} agree')
sys.exit(bad > 0)
