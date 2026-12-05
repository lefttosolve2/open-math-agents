import Mathlib

/-!
# ln x + e^x is injective on (0, ∞)

The question asks whether `f(x) = ln x + e^x` is injective on `(0, ∞)`.
Formalized here as `Set.InjOn` on `Set.Ioi 0`; it holds.

Source: https://math.stackexchange.com/questions/3291973
-/

namespace OMA.S_mse_3291973

theorem main : Set.InjOn (fun x : ℝ => Real.log x + Real.exp x) (Set.Ioi 0) := by
  sorry

end OMA.S_mse_3291973
