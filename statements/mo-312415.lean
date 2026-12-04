import Mathlib

/-!
# Conjectural bound on gaps between values assumed by quadratic forms

Source: https://mathoverflow.net/questions/312415
Credit: @King-ty

The final sentence of the source asks for an element of `S(D)` in each interval
(the preceding phrase “cover all primes” is a slip, as the displayed interval
question itself makes explicit).
-/

namespace OMA.S_mo_312415

/-- Integers occurring as the discriminant of a binary quadratic form. -/
def IsDiscriminant (D : ℤ) : Prop := D % 4 = 0 ∨ D % 4 = 1

/-- `n` is represented by some integral binary quadratic form of discriminant `D`. -/
def Represented (D : ℤ) (n : ℕ) : Prop :=
  ∃ a b c x y : ℤ,
    b ^ 2 - 4 * a * c = D ∧
      a * x ^ 2 + b * x * y + c * y ^ 2 = (n : ℤ)

/-- The positive integers represented by integral binary quadratic forms of discriminant `D`. -/
def S (D : ℤ) : Set ℕ := {n | 0 < n ∧ Represented D n}

theorem main : ∀ D : ℤ, IsDiscriminant D →
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℝ, 0 < X →
      ∃ n : ℕ, n ∈ S D ∧ X ≤ (n : ℝ) ∧
        (n : ℝ) ≤ X + c * (Real.log X) ^ 2 := by
  sorry

end OMA.S_mo_312415
