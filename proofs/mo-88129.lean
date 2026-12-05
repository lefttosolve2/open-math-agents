import OMAStatements.S_mo_88129
import Mathlib

/-!
(A) Continuity of a family of probability measures is continuity of every integral of a bounded
continuous test function; a test function differs from one vanishing at infinity by a constant,
whose integral against a probability measure is that constant.
(B) Dominated convergence with the constant bound given by the sup norm of the test function.
-/

theorem OMA.solution : type_of% @OMA.S_mo_88129.main := by
  intro E _ _ _ _
  let _ : MeasurableSpace (OnePoint E) := borel _
  have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  refine ⟨fun μ => ?_, ?_⟩
  · have key : Continuous μ ↔ ∀ f : BoundedContinuousFunction (OnePoint E) ℝ,
        Continuous (fun x : E => ∫ y, f y ∂(μ x : MeasureTheory.Measure (OnePoint E))) := by
      simp only [continuous_iff_continuousAt, ContinuousAt,
        MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
      exact forall_comm
    rw [key]
    refine ⟨fun h f _ => h f, fun H f => ?_⟩
    let g := f - BoundedContinuousFunction.const (OnePoint E) (f OnePoint.infty)
    have hg : g OnePoint.infty = 0 := by simp [g]
    refine ((H g hg).add (continuous_const (y := f OnePoint.infty))).congr fun x => ?_
    show (∫ y, g y ∂(μ x : MeasureTheory.Measure (OnePoint E))) + f OnePoint.infty = _
    simp only [g, BoundedContinuousFunction.coe_sub, Pi.sub_apply,
      BoundedContinuousFunction.const_apply']
    rw [MeasureTheory.integral_sub (f.integrable _) (MeasureTheory.integrable_const _)]
    simp
  · intro Ω _ P _ X hX hc f _
    exact MeasureTheory.continuous_of_dominated
      (fun p => (f.continuous.measurable.comp (hX p.1 p.2)).aestronglyMeasurable)
      (fun _ => Filter.Eventually.of_forall fun _ => f.norm_coe_le_norm _)
      (MeasureTheory.integrable_const _)
      (hc.mono fun _ hω => f.continuous.comp hω)
