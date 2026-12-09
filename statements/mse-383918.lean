import Mathlib

/-!
# The minimum of (4 + 3abc)/(ab + bc + ca) for a + b + c = 1 is 37/3

The question: for nonnegative `a, b, c` with `a + b + c = 1`, find the minimum of `(4 + 3abc)/(ab + bc + ac)`. It is `37/3`, at `a = b = c = 1/3`. Added hypothesis: `ab + bc + ac > 0`, so that the quotient is defined. Stated as: the bound holds for all such triples, and the value `37/3` is taken. Proof: Schur's inequality gives `9abc ≥ 4q − 1` with `q = ab + bc + ca`, and `q ≤ 1/3`.

Source: https://math.stackexchange.com/questions/383918
-/

namespace OMA.S_mse_383918

theorem main : (∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 → 0 < a * b + b * c + a * c → 37 / 3 ≤ (4 + 3 * a * b * c) / (a * b + b * c + a * c)) ∧ ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧ 0 < a * b + b * c + a * c ∧ (4 + 3 * a * b * c) / (a * b + b * c + a * c) = 37 / 3 := by
  sorry

end OMA.S_mse_383918
