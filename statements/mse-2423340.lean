import Mathlib

/-!
# C(0,8) + C(1,8) + ... + C(n,8) = C(n+1,9)

The question asks to prove `C(0,8) + C(1,8) + ⋯ + C(n,8) = C(n+1,9)` for all `n ∈ ℕ`.

Source: https://math.stackexchange.com/questions/2423340
-/

namespace OMA.S_mse_2423340

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), k.choose 8 = (n + 1).choose 9 := by
  sorry

end OMA.S_mse_2423340
