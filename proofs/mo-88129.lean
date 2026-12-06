import OMAStatements.S_mo_88129

open MeasureTheory Topology

local instance {E : Type*} [TopologicalSpace E] : MeasurableSpace (OnePoint E) := borel _
local instance {E : Type*} [TopologicalSpace E] : BorelSpace (OnePoint E) := ⟨rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_88129.main := by
  intro E _ _ _ _
  constructor
  · intro μ
    rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
    constructor
    · intro h f _
      exact h f
    · intro h g
      let c : ℝ := g OnePoint.infty
      let f : BoundedContinuousFunction (OnePoint E) ℝ :=
        g - BoundedContinuousFunction.const (OnePoint E) c
      have hf0 : f OnePoint.infty = 0 := by
        simp [f, c]
      have hfc : Continuous fun x : E => ∫ y, f y ∂(μ x : Measure (OnePoint E)) := h f hf0
      have heq :
          (fun x : E => ∫ y, g y ∂(μ x : Measure (OnePoint E))) =
            fun x : E => (∫ y, f y ∂(μ x : Measure (OnePoint E))) + c := by
        ext x
        have hg_int : Integrable g (μ x : Measure (OnePoint E)) :=
          BoundedContinuousFunction.integrable (μ x : Measure (OnePoint E)) g
        have hc_int : Integrable (fun _ : OnePoint E => c) (μ x : Measure (OnePoint E)) :=
          integrable_const c
        have hsub :
            (∫ y, f y ∂(μ x : Measure (OnePoint E))) =
              (∫ y, g y ∂(μ x : Measure (OnePoint E))) -
                ∫ _y, c ∂(μ x : Measure (OnePoint E)) :=
          integral_sub hg_int hc_int
        have hconst : (∫ _y, c ∂(μ x : Measure (OnePoint E))) = c := by
          simp
        linarith
      rw [heq]
      exact hfc.add continuous_const
  · intro Ω _ P _ X hX_meas hX_cont f _
    refine MeasureTheory.continuous_of_dominated (bound := fun _ : Ω => ‖f‖) ?_ ?_ ?_ ?_
    · intro p
      exact (f.continuous.measurable.comp (hX_meas p.1 p.2)).aestronglyMeasurable
    · intro p
      exact Filter.Eventually.of_forall fun ω => f.norm_coe_le_norm (X p.1 p.2 ω)
    · exact integrable_const ‖f‖
    · filter_upwards [hX_cont] with ω hω
      exact f.continuous.comp hω
