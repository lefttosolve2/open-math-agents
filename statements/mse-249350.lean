import Mathlib

/-!
# ℤ/4ℤ × ℤ/2ℤ is not isomorphic to ℤ/8ℤ

The question: show that `ℤ/4ℤ × ℤ/2ℤ ≇ ℤ/8ℤ` (as additive groups). Every element of `ℤ/4ℤ × ℤ/2ℤ` is killed by `4`, but `4 · 1 ≠ 0` in `ℤ/8ℤ`.

Source: https://math.stackexchange.com/questions/249350
-/

namespace OMA.S_mse_249350

theorem main : IsEmpty (ZMod 4 × ZMod 2 ≃+ ZMod 8) := by
  sorry

end OMA.S_mse_249350
