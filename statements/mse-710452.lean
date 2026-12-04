import Mathlib

/-!
# 1^2 + 2^2 + ... + n^2 = C(n+1, 2) + 2 C(n+1, 3)

The question asks to prove `1^2 + 2^2 + ⋯ + n^2 = C(n+1, 2) + 2 C(n+1, 3)`.
Formalized here for every natural `n` with `Nat.choose`.

Source: https://math.stackexchange.com/questions/710452
-/

namespace OMA.S_mse_710452

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, i ^ 2 = (n + 1).choose 2 + 2 * (n + 1).choose 3 := by
  sorry

end OMA.S_mse_710452
