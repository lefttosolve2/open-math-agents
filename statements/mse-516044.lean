import Mathlib

/-!
# 1^3 + ... + n^3 = (1 + ... + n)^2

The question asks to prove `1^3 + ... + n^3 = (1 + ... + n)^2`.
Formalized here for every natural `n`.

Source: https://math.stackexchange.com/questions/516044
-/

namespace OMA.S_mse_516044

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, k ^ 3 = (∑ k ∈ Finset.Icc 1 n, k) ^ 2 := by
  sorry

end OMA.S_mse_516044
