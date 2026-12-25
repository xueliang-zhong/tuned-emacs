/-! MD5 (RFC 1321), for cache keys and `md5` in Lisp; not for security. -/
namespace Md5

def shifts : Array UInt32 := #[7, 12, 17, 22, 5, 9, 14, 20, 4, 11, 16, 23, 6, 10, 15, 21]

/-- The integer part of 2^32 times the absolute sine of 1, 2, ... -/
def sines : Array UInt32 := (Array.range 64).map fun i => (Float.floor (Float.abs (Float.sin (i + 1).toFloat) * 4294967296.0)).toUInt32

structure State where
  (a b c d : UInt32)

/-- The message with a one bit, zeros up to 56 bytes modulo 64, and its length in bits. -/
def pad (m : ByteArray) : ByteArray :=
  let m1 := m.push 0x80
  let m2 := (List.range ((120 - m1.size % 64) % 64)).foldl (fun b _ => b.push 0) m1
  (List.range 8).foldl (fun b i => b.push (((m.size * 8) >>> (8 * i)) % 256).toUInt8) m2

def word (m : ByteArray) (i : Nat) : UInt32 :=
  let b (k : Nat) : UInt32 := (m.get! (i + k)).toUInt32
  b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24)

def round (m : ByteArray) (at_ : Nat) (s : State) (i : Nat) : State :=
  let (f, g) :=
    if i < 16 then ((s.b &&& s.c) ||| ((~~~ s.b) &&& s.d), i)
    else if i < 32 then ((s.d &&& s.b) ||| ((~~~ s.d) &&& s.c), (5 * i + 1) % 16)
    else if i < 48 then (s.b ^^^ s.c ^^^ s.d, (3 * i + 5) % 16)
    else (s.c ^^^ (s.b ||| (~~~ s.d)), (7 * i) % 16)
  let x := f + s.a + sines[i]! + word m (at_ + 4 * g)
  let r := shifts[i / 16 * 4 + i % 4]!
  { a := s.d, d := s.c, c := s.b, b := s.b + ((x <<< r) ||| (x >>> (32 - r))) }

def digest (m : ByteArray) : String :=
  let p := pad m
  let s := (List.range (p.size / 64)).foldl (init := State.mk 0x67452301 0xefcdab89 0x98badcfe 0x10325476) fun s k =>
    let t := (List.range 64).foldl (round p (64 * k)) s
    ⟨s.a + t.a, s.b + t.b, s.c + t.c, s.d + t.d⟩
  let hex (w : UInt32) := String.join ((List.range 4).map fun i =>
    let b := (w.toNat >>> (8 * i)) % 256
    String.ofList [Nat.digitChar (b / 16), Nat.digitChar (b % 16)])
  hex s.a ++ hex s.b ++ hex s.c ++ hex s.d

end Md5
