import LeanElc.Semantics.Heap

namespace LeanElc

/-- Heap abstraction: `v` is a proper cons list whose elements are `xs`. -/
inductive IsList (h : Heap) : Val → List Val → Prop where
  | nil : IsList h .nil []
  | cons {p : Ptr} {a d : Val} {xs : List Val} :
      h[p]? = some (.cons a d) →
      IsList h d xs →
      IsList h (.ref p) (a :: xs)

@[simp] theorem isList_nil (h : Heap) : IsList h .nil [] := IsList.nil

theorem isList_cons_iff {h : Heap} {v : Val} {x : Val} {xs : List Val} :
    IsList h v (x :: xs) ↔
      ∃ p d, v = .ref p ∧ h[p]? = some (.cons x d) ∧ IsList h d xs := by
  constructor
  · intro hL
    cases hL with
    | cons hp hd => exact ⟨_, _, rfl, hp, hd⟩
  · rintro ⟨p, d, rfl, hp, hd⟩
    exact IsList.cons hp hd

/-- A value is a string object with the given bytes and multibyte flag. -/
def IsStringAt (h : Heap) (v : Val) (bytes : ByteArray) (multibyte : Bool) : Prop :=
  ∃ p, v = .ref p ∧ h[p]? = some (.str bytes multibyte)

/-- Association list abstraction: a proper list of cons pairs. -/
inductive IsAlist (h : Heap) : Val → List (Val × Val) → Prop where
  | nil : IsAlist h .nil []
  | cons {p q : Ptr} {k v d : Val} {rest : List (Val × Val)} :
      h[q]? = some (.cons k v) →
      h[p]? = some (.cons (.ref q) d) →
      IsAlist h d rest →
      IsAlist h (.ref p) ((k, v) :: rest)

end LeanElc
