import Mathlib

/-!
# Isotopy invariance of the left and right Bol identities

Source: MathOverflow question 401128, Is the (left or right) Bol property Isotopy-invariant?,
https://mathoverflow.net/questions/401128. A loop satisfying both Bol identities is Moufang,
and the Moufang property is preserved by loop isotopies. Are the left and right Bol identities
preserved individually by loop isotopies?

The statement asserts that both are: any loop isotopic to a left (right) Bol loop is again a
left (right) Bol loop.
-/

namespace OMA.S_mo_401128

/-- `mul` with neutral element `e` is a loop: `e` is a two-sided identity and all left and
right divisions are uniquely solvable. -/
structure IsLoop {G : Type} (mul : G → G → G) (e : G) : Prop where
  one_mul : ∀ x, mul e x = x
  mul_one : ∀ x, mul x e = x
  left_div : ∀ a b, ∃! x, mul a x = b
  right_div : ∀ a b, ∃! y, mul y a = b

/-- The left Bol identity `x(y(xz)) = (x(yx))z`. -/
def LeftBol {G : Type} (mul : G → G → G) : Prop :=
  ∀ x y z, mul x (mul y (mul x z)) = mul (mul x (mul y x)) z

/-- The right Bol identity `((zx)y)x = z((xy)x)`. -/
def RightBol {G : Type} (mul : G → G → G) : Prop :=
  ∀ x y z, mul (mul (mul z x) y) x = mul z (mul (mul x y) x)

/-- An isotopy from `(G, mulG)` to `(H, mulH)`: bijections `α β γ` with
`α x * β y = γ (x * y)`. -/
def Isotopic {G H : Type} (mulG : G → G → G) (mulH : H → H → H) : Prop :=
  ∃ α β γ : G ≃ H, ∀ x y, mulH (α x) (β y) = γ (mulG x y)

theorem main :
    (∀ (G H : Type) (mulG : G → G → G) (eG : G) (mulH : H → H → H) (eH : H),
      IsLoop mulG eG → IsLoop mulH eH → Isotopic mulG mulH → LeftBol mulG → LeftBol mulH) ∧
    (∀ (G H : Type) (mulG : G → G → G) (eG : G) (mulH : H → H → H) (eH : H),
      IsLoop mulG eG → IsLoop mulH eH → Isotopic mulG mulH → RightBol mulG → RightBol mulH) := by
  sorry

end OMA.S_mo_401128
