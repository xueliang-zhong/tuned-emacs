/-! # Characters: case and syntax, for ASCII, Latin, Greek and Cyrillic -/

namespace Chars

/-- Codes from here on stand for single bytes, 128 to 255, that are no characters. -/
def rawByte : Nat := 0x3FFF00

/-- The bytes of a text: in UTF-8, or with `bytes` as they are. -/
def encode (s : Array Nat) (bytes : Bool := false) : ByteArray :=
  s.foldl (init := ByteArray.emptyWithCapacity s.size) fun o c =>
    let p (o : ByteArray) (n : Nat) := o.push n.toUInt8
    if c < 128 || bytes || c ≥ rawByte then p o (c % 256)
    else if c < 0x800 then p (p o (192 + c / 64)) (128 + c % 64)
    else if c < 0x10000 then p (p (p o (224 + c / 4096)) (128 + c / 64 % 64)) (128 + c % 64)
    else p (p (p (p o (240 + c / 0x40000)) (128 + c / 4096 % 64)) (128 + c / 64 % 64)) (128 + c % 64)

/-- Bytes among characters. -/
def widen (s : Array Nat) : Array Nat := if s.any (· > 127) then s.map fun c => if c > 127 then rawByte + c else c else s

/-- The characters of a text in UTF-8, byte by byte: most are ASCII. -/
def codes (b : ByteArray) : Array Nat := go b.size 0 (Array.mkEmpty b.size)
where
  low (i : Nat) : Nat := (b.get! i).toNat % 64
  go : (fuel i : Nat) → Array Nat → Array Nat
    | 0, _, r => r
    | f + 1, i, r =>
      if h : i < b.size then
        let c := (b.get i h).toNat
        if c < 128 then go f (i + 1) (r.push c)
        else if c < 224 then go f (i + 2) (r.push (c % 32 * 64 + low (i + 1)))
        else if c < 240 then go f (i + 3) (r.push ((c % 16 * 64 + low (i + 1)) * 64 + low (i + 2)))
        else go f (i + 4) (r.push (((c % 8 * 64 + low (i + 1)) * 64 + low (i + 2)) * 64 + low (i + 3)))
      else r

def downcase (c : Nat) : Nat :=
  if 65 ≤ c ∧ c ≤ 90 then c + 32 else if c < 0xC0 then c else
  if 0xC0 ≤ c ∧ c ≤ 0xDE ∧ c ≠ 0xD7 then c + 32
  else if 0x100 ≤ c ∧ c ≤ 0x137 ∧ c % 2 = 0 ∧ c ≠ 0x130 then c + 1
  else if 0x139 ≤ c ∧ c ≤ 0x147 ∧ c % 2 = 1 then c + 1
  else if 0x14A ≤ c ∧ c ≤ 0x176 ∧ c % 2 = 0 then c + 1
  else if 0x391 ≤ c ∧ c ≤ 0x3A9 ∧ c ≠ 0x3A2 then c + 32
  else if 0x410 ≤ c ∧ c ≤ 0x42F then c + 32 else if 0x400 ≤ c ∧ c ≤ 0x40F then c + 80 else c

def upcase (c : Nat) : Nat :=
  if 97 ≤ c ∧ c ≤ 122 then c - 32 else if c < 0xE0 then c else
  if 0xE0 ≤ c ∧ c ≤ 0xFE ∧ c ≠ 0xF7 then c - 32
  else if 0x101 ≤ c ∧ c ≤ 0x137 ∧ c % 2 = 1 ∧ c ≠ 0x131 then c - 1
  else if 0x13A ≤ c ∧ c ≤ 0x148 ∧ c % 2 = 0 then c - 1
  else if 0x14B ≤ c ∧ c ≤ 0x177 ∧ c % 2 = 1 then c - 1
  else if 0x3B1 ≤ c ∧ c ≤ 0x3C9 ∧ c ≠ 0x3C2 then c - 32
  else if 0x430 ≤ c ∧ c ≤ 0x44F then c - 32 else if 0x450 ≤ c ∧ c ≤ 0x45F then c - 80 else c

/-- Bytes that are not UTF-8 stay bytes, all of them, so that `encode` gives back what was read. -/
def decode (b : ByteArray) : Array Nat := if b.validateUTF8 then codes b else widen (b.data.map (·.toNat))

/-- Like `decode`, but character by character: compiled files have single bytes in their strings. -/
def decodeMixed (b : ByteArray) : Array Nat := if b.validateUTF8 then codes b else go b.size 0 (Array.mkEmpty b.size)
where
  more (i n : Nat) : Bool := (List.range n).all fun k => i + k < b.size && (b.get! (i + k)).toNat / 64 = 2
  low (i : Nat) : Nat := (b.get! i).toNat % 64
  go : (fuel i : Nat) → Array Nat → Array Nat
    | 0, _, r => r
    | f + 1, i, r =>
      if i ≥ b.size then r else
      let c := (b.get! i).toNat
      if c < 128 then go f (i + 1) (r.push c)
      else if 194 ≤ c ∧ c < 224 ∧ more (i + 1) 1 then go f (i + 2) (r.push (c % 32 * 64 + low (i + 1)))
      else if 224 ≤ c ∧ c < 240 ∧ more (i + 1) 2 then go f (i + 3) (r.push ((c % 16 * 64 + low (i + 1)) * 64 + low (i + 2)))
      else if 240 ≤ c ∧ c < 248 ∧ more (i + 1) 3 then go f (i + 4) (r.push (((c % 8 * 64 + low (i + 1)) * 64 + low (i + 2)) * 64 + low (i + 3)))
      else go f (i + 1) (r.push (rawByte + c))

/-- What kind of text it is: whether there are bytes, some of 128 to 159, characters after ASCII, a null; and
how many ends of line are CR LF, LF alone, CR alone. -/
structure Kind where
  raw : Bool := false
  c1 : Bool := false
  multi : Bool := false
  null : Bool := false
  crlf : Nat := 0
  lf : Nat := 0
  cr : Nat := 0

def kind (s : Array Nat) : Kind :=
  let (k, last) := s.foldl (init := (({} : Kind), 0)) fun (k, last) c =>
    let k := if last = 13 ∧ c ≠ 10 then { k with cr := k.cr + 1 } else k
    let k :=
      if c = 10 then (if last = 13 then { k with crlf := k.crlf + 1 } else { k with lf := k.lf + 1 })
      else if c = 0 then { k with null := true }
      else if c < 128 then k
      else if c ≥ rawByte then { k with raw := true, c1 := k.c1 || c < rawByte + 160 }
      else { k with multi := true }
    (k, c)
  if last = 13 then { k with cr := k.cr + 1 } else k

/-- 1: bytes as Latin-1; 2: back; 3: LF for CR LF; 4: back; 5: LF for CR; 6: back; 7: characters
where the bytes are UTF-8, one by one. -/
def recode (s : Array Nat) (how : Nat) : Array Nat :=
  match how with
  | 1 => s.map fun c => if c ≥ rawByte then c - rawByte else c
  | 2 => s.map fun c => if 128 ≤ c ∧ c < 256 then c + rawByte else c
  | 3 => s.foldl (init := Array.mkEmpty s.size) fun o c => if c = 10 ∧ o.back? = some 13 then o.pop.push 10 else o.push c
  | 4 => s.foldl (init := Array.mkEmpty s.size) fun o c => if c = 10 then (o.push 13).push 10 else o.push c
  | 5 => s.map fun c => if c = 13 then 10 else c
  | 6 => s.map fun c => if c = 10 then 13 else c
  | 7 => decodeMixed (encode s)
  | _ => s

def isUpper (c : Nat) : Bool := downcase c != c
def isLower (c : Nat) : Bool := upcase c != c
def isDigit (c : Nat) : Bool := 48 ≤ c && c ≤ 57
def isAlpha (c : Nat) : Bool :=
  (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) || c == 0xAA || c == 0xB5 || c == 0xBA ||
  (0xC0 ≤ c && c ≤ 0x2FF && c != 0xD7 && c != 0xF7) || (0x370 ≤ c && c < 0x2000) || (0x3040 ≤ c && c ≤ 0xD7FF) ||
  (0xF900 ≤ c && c ≤ 0xFAFF) || (0x20000 ≤ c && c ≤ 0x3FFFF)
def isAlnum (c : Nat) : Bool := isAlpha c || isDigit c

/-- Classes of the standard syntax table. -/
def isWord (c : Nat) : Bool := isAlnum c || c == 36 || c == 37
def isSymbolPart (c : Nat) : Bool :=
  isWord c || c == 95 || c == 45 || c == 43 || c == 42 || c == 47 || c == 38 || c == 124 || c == 60 || c == 62 || c == 61
def isBlank (c : Nat) : Bool := c == 32 || c == 9 || c == 10 || c == 13 || c == 12 || c == 0xA0
def isPunct (c : Nat) : Bool := !isWord c && 32 < c && c != 127

/-- Where a class begins after ASCII: sixteen times the character, plus the class. -/
def classStarts : Array Nat := #[
  0x802, 0xa00, 0xa11, 0xa23, 0xa52, 0xa63, 0xa71, 0xa83, 0xab1, 0xac3, 0xb22, 0xb43, 0xb52, 0xb63, 0xb92,
  0xba3, 0xbb1, 0xbc3, 0xbf1, 0xc02, 0xd73, 0xd82, 0xf73, 0xf82, 0x2c73, 0x2c82, 0x2c93, 0x2ca2, 0x2d03,
  0x2d12, 0x2d83, 0x2dc2, 0x2dd3, 0x2de2, 0x3843, 0x3862, 0x5be1, 0x5bf2, 0x5c01, 0x5c12, 0x5c31, 0x5c42,
  0x5c61, 0x5c72, 0x5f31, 0x5f52, 0xe2f3, 0xe302, 0xe3f3, 0xe402, 0xe463, 0xe472, 0xe4f3, 0xe502, 0xe5a3,
  0xe5c2, 0xeaf3, 0xeb02, 0xec63, 0xec72, 0xf001, 0xf0c2, 0xf0d1, 0xf192, 0xf1a1, 0xf202, 0xf341, 0xf352,
  0xf361, 0xf372, 0xf381, 0xf402, 0xf7f1, 0xf802, 0xf851, 0xf862, 0xfbe1, 0xfd02, 0x13611, 0x13692, 0x18001,
  0x180b2, 0x20000, 0x200c1, 0x20282, 0x202f0, 0x20301, 0x20393, 0x203b1, 0x20443, 0x20454, 0x20465, 0x20471,
  0x20523, 0x20531, 0x205f0, 0x20602, 0x207d4, 0x207e5, 0x207f2, 0x208d4, 0x208e5, 0x208f2, 0x20ac3, 0x20ad2,
  0x21033, 0x21042, 0x21093, 0x210a2, 0x21161, 0x21172, 0x21213, 0x21232, 0x21533, 0x21552, 0x215b3, 0x215f2,
  0x21903, 0x23294, 0x232a5, 0x232b3, 0x23b44, 0x23b55, 0x23b63, 0x24502, 0x24603, 0x246f2, 0x24743, 0x24b62,
  0x25003, 0x254c2, 0x25923, 0x25932, 0x25a03, 0x25a22, 0x25a33, 0x25aa2, 0x25b23, 0x25b42, 0x25b63, 0x25b82,
  0x25bc3, 0x25be2, 0x25c03, 0x25c22, 0x25c63, 0x25c92, 0x25cb3, 0x25cc2, 0x25ce3, 0x25d22, 0x25ef3, 0x25f02,
  0x26053, 0x26072, 0x260e3, 0x26102, 0x261c3, 0x261d2, 0x261e3, 0x261f2, 0x26403, 0x26412, 0x26423, 0x26432,
  0x26603, 0x26622, 0x26633, 0x26662, 0x26673, 0x266b2, 0x266c3, 0x266e2, 0x266f3, 0x26702, 0x27684, 0x27695,
  0x276a4, 0x276b5, 0x276c4, 0x276d5, 0x276e2, 0x27704, 0x27715, 0x27724, 0x27735, 0x27744, 0x27755, 0x27762,
  0x27e64, 0x27e75, 0x27e84, 0x27e95, 0x27ea4, 0x27eb5, 0x27ec2, 0x29834, 0x29845, 0x29854, 0x29865, 0x29874,
  0x29885, 0x29894, 0x298a5, 0x298b4, 0x298c5, 0x298d4, 0x298e5, 0x298f4, 0x29905, 0x29914, 0x29925, 0x29934,
  0x29945, 0x29954, 0x29965, 0x29974, 0x29985, 0x29992, 0x29fc4, 0x29fd5, 0x29fe2, 0x2a003, 0x2c002, 0x2e001,
  0x2e802, 0x30000, 0x30011, 0x30042, 0x30084, 0x30095, 0x300a4, 0x300b5, 0x300c4, 0x300d5, 0x300e4, 0x300f5,
  0x30104, 0x30115, 0x30123, 0x30144, 0x30155, 0x30164, 0x30175, 0x30184, 0x30195, 0x301a4, 0x301b5, 0x301c3,
  0x301d2, 0x30fb1, 0x30fc2, 0x32003, 0x321d2, 0x32203, 0x322a2, 0x32603, 0x327c2, 0x327e3, 0x32802, 0x33803,
  0x33852, 0x33883, 0x33cb2, 0x33cf3, 0x33d12, 0x33d33, 0x33d42, 0x33d63, 0x33d72, 0x33d83, 0x33d92, 0x33db3,
  0x33de2, 0xaadb3, 0xaae02, 0xfd3e4, 0xfd3f5, 0xfd402, 0xfe354, 0xfe365, 0xfe374, 0xfe385, 0xfe394, 0xfe3a5,
  0xfe3b4, 0xfe3c5, 0xfe3d4, 0xfe3e5, 0xfe3f4, 0xfe405, 0xfe414, 0xfe425, 0xfe434, 0xfe445, 0xfe452, 0xfe594,
  0xfe5a5, 0xfe5b4, 0xfe5c5, 0xfe5d4, 0xfe5e5, 0xfe5f2, 0xff011, 0xff043, 0xff051, 0xff084, 0xff095, 0xff0a1,
  0xff0b3, 0xff0c1, 0xff102, 0xff1a1, 0xff1c3, 0xff1f1, 0xff212, 0xff3b4, 0xff3c3, 0xff3d5, 0xff3e3, 0xff412,
  0xff5b4, 0xff5c3, 0xff5d5, 0xff5e3, 0xff5f4, 0xff605, 0xff611, 0xff624, 0xff635, 0xff641, 0xff662, 0xffe03,
  0xffe42, 0xffe53, 0xffe62, 0x116601, 0x1166d2, 0x1fb003, 0x1fbcb1, 0x1fc002]

def classIn (c : Nat) : (fuel lo hi : Nat) → Nat
  | 0, lo, _ => classStarts.getD lo 1 % 16
  | f + 1, lo, hi =>
    if hi ≤ lo + 1 then classStarts.getD lo 1 % 16 else
    let m := (lo + hi) / 2
    if classStarts.getD m 0 / 16 ≤ c then classIn c f m hi else classIn c f lo m

/-- The class of a character in the standard syntax table, by the numbers of Emacs. -/
def cls (c : Nat) : Nat :=
  if 128 ≤ c then classIn c 64 0 classStarts.size else
  if isWord c then 2 else if isBlank c then 0 else if isSymbolPart c then 3
  else if c == 40 || c == 91 || c == 123 then 4 else if c == 41 || c == 93 || c == 125 then 5
  else if c == 34 then 7 else if c == 92 then 9 else 1

/-- Columns a character takes on a terminal. -/
def width (c : Nat) : Nat :=
  if c < 0x300 then 1 else if (0x300 ≤ c ∧ c ≤ 0x36F) ∨ (0x200B ≤ c ∧ c ≤ 0x200F) then 0
  else if (0x1100 ≤ c ∧ c ≤ 0x115F) ∨ (0x2E80 ≤ c ∧ c ≤ 0xA4CF ∧ c ≠ 0x303F) ∨ (0xAC00 ≤ c ∧ c ≤ 0xD7A3) ∨
    (0xF900 ≤ c ∧ c ≤ 0xFAFF) ∨ (0xFE30 ≤ c ∧ c ≤ 0xFE6F) ∨ (0xFF00 ≤ c ∧ c ≤ 0xFF60) ∨
    (0x1F300 ≤ c ∧ c ≤ 0x1F64F) ∨ (0x1F900 ≤ c ∧ c ≤ 0x1F9FF) ∨ (0x20000 ≤ c ∧ c ≤ 0x3FFFD) then 2 else 1

end Chars
