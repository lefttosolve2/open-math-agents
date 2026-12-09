import Mathlib

/-!
# The units of ℤ[i] are exactly ±1 and ±i

The question: show that `±1, ±i` are the only units of the Gaussian integers `ℤ[i]`. Stated: `z ∈ ℤ[i]` is a unit iff `z ∈ {1, −1, i, −i}`, where `i = ⟨0, 1⟩`. A unit has norm `a² + b²` a unit of `ℤ`, hence `a² + b² = 1`, so `(a, b)` is one of `(±1, 0)`, `(0, ±1)`.

Source: https://math.stackexchange.com/questions/108071
-/

namespace OMA.S_mse_108071

theorem main : ∀ z : GaussianInt, IsUnit z ↔ z = 1 ∨ z = -1 ∨ z = ⟨0, 1⟩ ∨ z = ⟨0, -1⟩ := by
  sorry

end OMA.S_mse_108071
