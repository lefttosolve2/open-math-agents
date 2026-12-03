import Mathlib

/-!
# 7^n - 6n - 1 is a multiple of 36

The question asks for an induction proof that `7ⁿ − 6n − 1 = 36m` for some integer `m`.
Formalized here: for every `n`, `36 ∣ 7 ^ n - 6 * n - 1` in `ℤ`.

Source: https://math.stackexchange.com/questions/632076
-/

namespace OMA.S_mse_632076

theorem main : ∀ n : ℕ, (36 : ℤ) ∣ 7 ^ n - 6 * n - 1 := by
  sorry

end OMA.S_mse_632076
