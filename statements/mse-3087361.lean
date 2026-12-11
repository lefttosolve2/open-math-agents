import Mathlib

/-!
# m!/n! ≥ n^{m−n} for n ≤ m

The question asks how to prove `m!/n! ≥ n^{m−n}`.
Formalized here for natural `n ≤ m`, with natural-number division (exact here, since `n! ∣ m!`).

Source: https://math.stackexchange.com/questions/3087361
-/

namespace OMA.S_mse_3087361

theorem main : ∀ m n : ℕ, n ≤ m → Nat.factorial m / Nat.factorial n ≥ n ^ (m - n) := by
  sorry

end OMA.S_mse_3087361
