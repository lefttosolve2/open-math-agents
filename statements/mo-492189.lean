import Mathlib
/-! # Gromov-Hausdorff distance between the leaves of a foliation
https://mathoverflow.net/questions/492189

Test cylinders with angular coordinate of period one, circumference `f u` and
metric `du² + f(u)² dθ²`. Use the product coordinate `t = T*u`; in that
coordinate the lapse is `1/T`. After integrating out the angular variable
the volume measure is `f(u) du`, and the tensor norm is `|2 f'/ (T f)|`.
-/
namespace OMA.S_mo_492189
open MeasureTheory
open scoped ContDiff
noncomputable section
def vol (f : ℝ → ℝ) : Measure ℝ := volume.withDensity (fun u => ENNReal.ofReal (f u))
def rate (f : ℝ → ℝ) (u : ℝ) := 2 * deriv f u / f u

theorem main : ∀ p : ENNReal, 1 ≤ p → ¬ ∃ C : ℝ, 0 < C ∧
    ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f → (∀ u, 0 < f u) → MemLp (rate f) p (vol f) →
    ∀ T : ℝ, 0 < T → ∀ s t : ℝ, s < t →
    ∀ [Fact (0 < f s)] [Fact (0 < f t)],
    GromovHausdorff.ghDist (AddCircle (f s)) (AddCircle (f t)) ≤
      C * (eLpNorm (T⁻¹ • rate f) p (vol f)).toReal := by sorry
end
end OMA.S_mo_492189
