import Mathlib

/-!
# n, n+2, n+6, n+8, n+12, n+14 are all prime only for n = 5

The question asks for all natural numbers `n` such that `n, n + 2, n + 6, n + 8, n + 12, n + 14` are all prime; the only one is `n = 5`.

Source: https://math.stackexchange.com/questions/3227300
-/

namespace OMA.S_mse_3227300

theorem main : ∀ n : ℕ, (n.Prime ∧ (n + 2).Prime ∧ (n + 6).Prime ∧ (n + 8).Prime ∧ (n + 12).Prime ∧ (n + 14).Prime) ↔ n = 5 := by
  sorry

end OMA.S_mse_3227300
