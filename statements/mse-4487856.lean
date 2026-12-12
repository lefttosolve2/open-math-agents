import Mathlib

/-!
# If v is the unique element with uv = 1, then vu = 1

The question: `R` is a ring with unity, `u ∈ R`, and there is a unique `v ∈ R` with `uv = 1`; show `vu = 1` (so `u` is a unit). `u(vu − 1 + v) = uvu − u + uv = 1`, so by uniqueness `vu − 1 + v = v`.

Source: https://math.stackexchange.com/questions/4487856
-/

namespace OMA.S_mse_4487856

theorem main : ∀ (R : Type) [Ring R] (u v : R), u * v = 1 → (∀ w : R, u * w = 1 → w = v) → v * u = 1 := by
  sorry

end OMA.S_mse_4487856
