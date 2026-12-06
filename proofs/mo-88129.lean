import OMAStatements.S_mo_88129
import Mathlib

open MeasureTheory Topology Filter in
theorem Y1 {E : Type*} [TopologicalSpace E] {ms : MeasurableSpace (OnePoint E)}
    {ho : OpensMeasurableSpace (OnePoint E)}
    (hb' : ms = borel (OnePoint E)) :
    ∀ μ : E → ProbabilityMeasure (OnePoint E),
      Continuous μ ↔ ∀ f : BoundedContinuousFunction (OnePoint E) ℝ, f OnePoint.infty = 0 →
        Continuous (fun x : E => ∫ y, f y ∂(μ x : Measure (OnePoint E))) := by
  intro μ
  refine ⟨fun hμ f _ => ?_, fun h => ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 (hμ.continuousAt) f
  · rw [continuous_iff_continuousAt]
    intro x
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 (fun f => ?_)
    set c := f OnePoint.infty
    let h0 : BoundedContinuousFunction (OnePoint E) ℝ := f - BoundedContinuousFunction.const _ c
    have hh0 : h0 OnePoint.infty = 0 := by simp [h0, c]
    have hrw : ∀ ν : ProbabilityMeasure (OnePoint E),
        ∫ y, f y ∂(ν : Measure (OnePoint E)) = (∫ y, h0 y ∂(ν : Measure (OnePoint E))) + c := by
      intro ν
      have e : ∀ y, h0 y = f y - c := fun y => by simp [h0]
      simp only [e]
      rw [integral_sub (f.integrable _) (integrable_const c)]
      simp
    simp only [hrw]
    exact ((h h0 hh0).continuousAt.tendsto).add tendsto_const_nhds

open MeasureTheory Topology Filter in
theorem Y2 {E : Type*} [TopologicalSpace E] [SecondCountableTopology E] {ms : MeasurableSpace (OnePoint E)}
    (hb' : ms = borel (OnePoint E)) :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : NNReal → E → Ω → OnePoint E),
      (∀ t x, Measurable (X t x)) →
      (∀ᵐ ω ∂P, Continuous (fun p : NNReal × E => X p.1 p.2 ω)) →
      ∀ f : BoundedContinuousFunction (OnePoint E) ℝ, f OnePoint.infty = 0 →
        Continuous (fun p : NNReal × E => ∫ ω, f (X p.1 p.2 ω) ∂P) := by
  haveI hb : BorelSpace (OnePoint E) := ⟨hb'⟩
  intro Ω _ P _ X hX hcont f _
  refine continuous_of_dominated (bound := fun _ => ‖f‖)
    (fun p => (f.continuous.measurable.comp (hX p.1 p.2)).aestronglyMeasurable)
    (fun p => Eventually.of_forall (fun ω => f.norm_coe_le_norm _))
    (integrable_const _) ?_
  exact hcont.mono (fun ω hω => f.continuous.comp hω)

theorem OMA.solution : type_of% @OMA.S_mo_88129.main := by
  intro E _ _ _ _
  refine ⟨Y1 ?_, Y2 ?_⟩ <;> rfl
