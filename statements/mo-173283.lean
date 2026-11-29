import Mathlib

/-!
# Grönwall's inequality with a running supremum
Source: https://mathoverflow.net/questions/173283
-/

open MeasureTheory Set

namespace OMA.S_mo_173283

noncomputable def runningMax (f : ℝ → ℝ) (t : ℝ) : ℝ := sSup (f '' Icc 0 t)

theorem main : ∀ (T : ℝ) (f φ : ℝ → ℝ), 0 ≤ T →
    AbsolutelyContinuousOnInterval f 0 T → IntervalIntegrable φ volume 0 T →
    f 0 = 0 → (∀ t ∈ Icc 0 T, 0 ≤ f t) →
    let zero := ∀ t ∈ Icc 0 T, f t = 0
    ((∀ᵐ t ∂volume.restrict (Icc 0 T), deriv f t ≤ φ t * runningMax f t) → zero) ∧
    ((∀ t ∈ Icc 0 T, f t ≤ ∫ s in 0..t, φ s * runningMax f s) → zero) := by sorry

end OMA.S_mo_173283
