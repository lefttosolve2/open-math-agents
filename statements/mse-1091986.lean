import Mathlib

/-!
# 3^(n-2) <= (n-1)! for n >= 6

The question asks for an induction proof of `3^(n-2) ≤ (n-1)!` for all `n ≥ 6`.
Formalized here: with `m = n - 2`, `3^m ≤ (m+1)!` for every `m ≥ 4`.

Source: https://math.stackexchange.com/questions/1091986
-/

namespace OMA.S_mse_1091986

theorem main : ∀ m : ℕ, 4 ≤ m → 3 ^ m ≤ (m + 1).factorial := by
  sorry

end OMA.S_mse_1091986
