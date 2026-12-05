import Mathlib

/-!
# p, p + 2, p + 6, p + 8, p + 12, p + 14 all prime only for p = 5

The question asks to find all numbers `p` such that `p, p + 2, p + 6, p + 8, p + 12, p + 14` are all prime. Formalized for natural numbers `p`; the answer is `p = 5`, since the six numbers cover every residue class mod `5`.

Source: https://math.stackexchange.com/questions/265950
-/

namespace OMA.S_mse_265950

theorem main : ∀ p : ℕ, (p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime ∧ (p + 8).Prime ∧ (p + 12).Prime ∧ (p + 14).Prime) ↔ p = 5 := by
  sorry

end OMA.S_mse_265950
