import Mathlib

/-!
# 1·2 + 2·3 + ⋯ + n(n+1) = n(n+1)(n+2)/3

The question asks to prove `1·2 + 2·3 + 3·4 + ⋯ + n(n+1) = n(n+1)(n+2)/3`.
Formalized here over the naturals for every `n`, with the sum over `i ∈ Icc 1 n` and natural division on the right (it is exact).

Source: https://math.stackexchange.com/questions/1916505
-/

namespace OMA.S_mse_1916505

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, i * (i + 1) = n * (n + 1) * (n + 2) / 3 := by
  sorry

end OMA.S_mse_1916505
