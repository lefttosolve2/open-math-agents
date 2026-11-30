import Mathlib

/-!
# Extremal determinants of random matrices with entries in `[a, b]`

Source: https://mathoverflow.net/questions/153545
-- Credit: @max-otc

Let `0 < a ≤ b`, and consider `n × n` real matrices whose entries all lie in `[a, b]`.
The maximal determinant `D_n` is `D_1 = b`, `D_2 = (b + a)(b - a)`,
`D_3 = (2b + a)(b - a)^2`, `D_4 = (3b + 2a)(b - a)^3`, `D_5 = (5b + 4a)(b - a)^4`.
For `n ≥ 2` the minimal determinant is `-D_n`.
-/

namespace OMA.S_mo_153545

/-- The set of determinants of `n × n` real matrices with all entries in `[a, b]`. -/
def detValues (n : ℕ) (a b : ℝ) : Set ℝ :=
  {x | ∃ A : Matrix (Fin n) (Fin n) ℝ, (∀ i j, A i j ∈ Set.Icc a b) ∧ x = A.det}

theorem main : ∀ a b : ℝ, 0 < a → a ≤ b →
    IsGreatest (detValues 1 a b) b ∧
    IsGreatest (detValues 2 a b) ((b + a) * (b - a)) ∧
    IsGreatest (detValues 3 a b) ((2 * b + a) * (b - a) ^ 2) ∧
    IsGreatest (detValues 4 a b) ((3 * b + 2 * a) * (b - a) ^ 3) ∧
    IsGreatest (detValues 5 a b) ((5 * b + 4 * a) * (b - a) ^ 4) ∧
    IsLeast (detValues 2 a b) (-((b + a) * (b - a))) ∧
    IsLeast (detValues 3 a b) (-((2 * b + a) * (b - a) ^ 2)) ∧
    IsLeast (detValues 4 a b) (-((3 * b + 2 * a) * (b - a) ^ 3)) ∧
    IsLeast (detValues 5 a b) (-((5 * b + 4 * a) * (b - a) ^ 4)) := by
  sorry

end OMA.S_mo_153545
