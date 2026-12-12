import Mathlib

/-!
# k | n iff k | n^2 is false in general

The question asks for a counterexample to "`k ∣ n` if and only if `k ∣ n²`".
Formalized here: `¬ ∀ k n : ℕ, (k ∣ n ↔ k ∣ n ^ 2)` (for `k = 4`, `n = 2`).

Source: https://math.stackexchange.com/questions/688874
-/

namespace OMA.S_mse_688874

theorem main : ¬ ∀ k n : ℕ, (k ∣ n ↔ k ∣ n ^ 2) := by
  sorry

end OMA.S_mse_688874
