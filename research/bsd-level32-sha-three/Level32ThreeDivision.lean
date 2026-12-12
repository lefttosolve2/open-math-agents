import Mathlib.Data.Rat.Sqrt
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.LinearCombination

/-!
# The three-division polynomial of the conductor-32 curve

Research by Ilakkuvaselvi Manoharan, Independent Researcher, Naperville, Illinois, USA.
ORCID 0009-0008-8073-5416. Lean drafting assisted by OpenAI Codex.
-/

namespace Level32BSD

/-- The three-division polynomial of `y² = x³ - x` has no rational root. -/
theorem threeDivisionPolynomial_ne_zero (x : ℚ) :
    3 * x ^ 4 - 6 * x ^ 2 - 1 ≠ 0 := by
  intro hx
  have hns : ¬ IsSquare ((3 : ℕ) : ℚ) :=
    fun h => Nat.prime_three.not_isSquare (Rat.isSquare_natCast_iff.mp h)
  apply hns
  refine ⟨(3 * x ^ 2 - 3) / 2, ?_⟩
  change (3 : ℚ) = ((3 * x ^ 2 - 3) / 2) * ((3 * x ^ 2 - 3) / 2)
  linear_combination -(3 / 4 : ℚ) * hx

#print axioms threeDivisionPolynomial_ne_zero

end Level32BSD
