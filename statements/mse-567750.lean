import Mathlib

/-!
# If u and v are linearly independent then u + v is nonzero

If `u` and `v` are linearly independent vectors, then the single vector `u + v` is linearly
independent, that is, nonzero.

Source: https://math.stackexchange.com/questions/567750
-/

namespace OMA.S_mse_567750

theorem main : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (u v : V), LinearIndependent K ![u, v] → u + v ≠ 0 := by
  sorry

end OMA.S_mse_567750
