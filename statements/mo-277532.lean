import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

namespace OMA.S_mo_277532

/-- Let `Ω ⊆ ℝ^n` be an open subset (`n ≥ 1`) and `f : ℝ^n → ℝ` be such that
`x ↦ f x + lam * ‖x‖^2` is convex on `Ω` for some `lam : ℝ`. Assume that at no point `x ∈ Ω`
is the supporting functional `y ↦ 2 * lam * ⟪x, y - x⟫` of `lam * ‖·‖^2` a supporting functional
of `x ↦ f x + lam * ‖x‖^2` on `Ω`. Then every non-empty level set `Ω ∩ f ⁻¹' {c}` has Hausdorff
dimension `n - 1`, and its `(n - 1)`-dimensional Hausdorff measure is locally finite in `Ω`. -/
theorem main :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ),
        IsOpen Ω →
        ConvexOn ℝ Ω (fun x => f x + lam * ‖x‖ ^ 2) →
        (∀ x ∈ Ω, ¬ ∀ y ∈ Ω,
          f x + lam * ‖x‖ ^ 2 + (2 * lam) * inner ℝ x (y - x) ≤ f y + lam * ‖y‖ ^ 2) →
        ∀ c : ℝ, (Ω ∩ f ⁻¹' {c}).Nonempty →
          dimH (Ω ∩ f ⁻¹' {c}) = ((n - 1 : ℕ) : ENNReal) ∧
          ∀ x ∈ Ω, ∃ U ∈ nhds x,
            MeasureTheory.Measure.hausdorffMeasure ((n - 1 : ℕ) : ℝ)
              ((Ω ∩ f ⁻¹' {c}) ∩ U) < ⊤ := by
  sorry

end OMA.S_mo_277532
