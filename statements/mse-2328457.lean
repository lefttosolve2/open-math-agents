import Mathlib

/-!
# 1 + √5 is irreducible in ℤ[√5]

The question: show `1 + √5` is irreducible in `ℤ[√5]` (Mathlib `Zsqrtd 5`, the element `⟨1, 1⟩`). Its norm `a² − 5b²` is `−4`, so it is not a unit. In a factorization the norms multiply to `−4`; a norm `±2` is impossible since `a² − 5b² ≡ a² ≢ ±2 (mod 5)`, so one factor has norm `±1` and is a unit.

Source: https://math.stackexchange.com/questions/2328457
-/

namespace OMA.S_mse_2328457

theorem main : Irreducible (⟨1, 1⟩ : Zsqrtd 5) := by
  sorry

end OMA.S_mse_2328457
