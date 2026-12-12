import Mathlib

/-!
# F(x+1) = F(x) + F(x-1) on the integers with F(1) = F(4) = 1 gives F(10) = 21

The question asks to compute `F(10)` when `F(x+1) = F(x) + F(x-1)` for every integer `x` and `F(1) = F(4) = 1`.
Formalized here for real-valued `F` on `ℤ`: `F(10) = 21`.

Source: https://math.stackexchange.com/questions/4391755
-/

namespace OMA.S_mse_4391755

theorem main : ∀ F : ℤ → ℝ, (∀ x : ℤ, F (x + 1) = F x + F (x - 1)) → F 1 = 1 → F 4 = 1 → F 10 = 21 := by
  sorry

end OMA.S_mse_4391755
