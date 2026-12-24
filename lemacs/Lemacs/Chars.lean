/-! # Characters: case and syntax, for ASCII, Latin, Greek and Cyrillic -/

namespace Chars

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

/-- Columns a character takes on a terminal. -/
def width (c : Nat) : Nat :=
  if c < 0x300 then 1 else if (0x300 ≤ c ∧ c ≤ 0x36F) ∨ (0x200B ≤ c ∧ c ≤ 0x200F) then 0
  else if (0x1100 ≤ c ∧ c ≤ 0x115F) ∨ (0x2E80 ≤ c ∧ c ≤ 0xA4CF ∧ c ≠ 0x303F) ∨ (0xAC00 ≤ c ∧ c ≤ 0xD7A3) ∨
    (0xF900 ≤ c ∧ c ≤ 0xFAFF) ∨ (0xFE30 ≤ c ∧ c ≤ 0xFE6F) ∨ (0xFF00 ≤ c ∧ c ≤ 0xFF60) ∨
    (0x1F300 ≤ c ∧ c ≤ 0x1F64F) ∨ (0x1F900 ≤ c ∧ c ≤ 0x1F9FF) ∨ (0x20000 ≤ c ∧ c ≤ 0x3FFFD) then 2 else 1

end Chars
