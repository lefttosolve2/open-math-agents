import Mathlib

/-!
# Closed form of s_k = s_{k-1} + 6k with s_0 = 7

The question asks for the closed formula of the sequence `s_k = s_{k-1} + 6k`, `s_0 = 7`, with an induction proof.
Formalized here: for any such sequence of naturals, `s n = 3 n (n+1) + 7`.

Source: https://math.stackexchange.com/questions/3193879
-/

namespace OMA.S_mse_3193879

theorem main : ∀ s : ℕ → ℕ, s 0 = 7 → (∀ n, s (n + 1) = s n + 6 * (n + 1)) → ∀ n, s n = 3 * n * (n + 1) + 7 := by
  sorry

end OMA.S_mse_3193879
