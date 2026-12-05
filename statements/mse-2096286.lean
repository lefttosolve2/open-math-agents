import Mathlib

/-!
# Least rational bound for 1 + 1/(1+2) + ... + 1/(1+2+...+n)

The question asks for the least rational `r` with `S_n < r` for all `n ∈ ℕ`, where `S_n = 1 + 1/(1+2) + ⋯ + 1/(1+2+⋯+n)`.
Formalized here over `ℚ` for `n ≥ 1`: the least such `r` is `2`.

Source: https://math.stackexchange.com/questions/2096286
-/

namespace OMA.S_mse_2096286

theorem main : IsLeast {r : ℚ | ∀ n : ℕ, 1 ≤ n → (∑ k ∈ Finset.Icc 1 n, 1 / (∑ j ∈ Finset.Icc 1 k, (j : ℚ))) < r} 2 := by
  sorry

end OMA.S_mse_2096286
