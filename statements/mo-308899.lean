import Mathlib

/-! The coefficient-one alternative asked in MathOverflow 308899.
The primitivity condition is pairwise coprimality of the signed integers.
The complete classification includes zero coordinates and both signs of z.
Source: https://mathoverflow.net/questions/308899/on-x416zn-y2-and-x4zn-y2
-/

namespace OMA.S_mo_308899

def primitive (x y z : ℤ) : Prop :=
  IsCoprime x y ∧ IsCoprime x z ∧ IsCoprime y z

def solutions (n : ℕ) (x y z : ℤ) : Prop :=
  (z = 0 ∧ x.natAbs = 1 ∧ y.natAbs = 1) ∨
  (x = 0 ∧ y.natAbs = 1 ∧ (z = 1 ∨ (z = -1 ∧ Even n))) ∨
  (y = 0 ∧ x.natAbs = 1 ∧ z = -1 ∧ Odd n) ∨
  (n = 5 ∧ x.natAbs = 11 ∧ y.natAbs = 122 ∧ z = 3) ∨
  (n = 5 ∧ x.natAbs = 3 ∧ y.natAbs = 7 ∧ z = -2)

theorem main :
    ∀ n : ℕ, 4 < n → ∀ x y z : ℤ,
      (primitive x y z ∧ x ^ 4 + z ^ n = y ^ 2) ↔ solutions n x y z := by
  sorry

end OMA.S_mo_308899

