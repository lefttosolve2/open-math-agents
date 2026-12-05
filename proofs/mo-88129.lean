import OMAStatements.S_mo_88129

-- Credit: @menelikbaye-digitalmethod

open MeasureTheory Filter Topology

local instance {E : Type*} [TopologicalSpace E] : MeasurableSpace (OnePoint E) := borel _
local instance {E : Type*} [TopologicalSpace E] : BorelSpace (OnePoint E) := ⟨rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_88129.main := by
  intro E _ _ _ _
  constructor
  · intro μ
    rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
    constructor
    · exact fun h f _ => h f
    · intro h f
      let c := f OnePoint.infty
      let g := f - BoundedContinuousFunction.const (OnePoint E) c
      have hg := h g (by simp [g, c])
      have eq (x : E) : (∫ y, f y ∂(μ x : Measure (OnePoint E))) =
          (∫ y, g y ∂(μ x : Measure (OnePoint E))) + c := by
        change _ = (∫ y, f y - c ∂(μ x : Measure (OnePoint E))) + c
        rw [integral_sub (f.integrable _) (integrable_const _), integral_const]
        simp
      simp_rw [eq]
      exact hg.add continuous_const
  · intro Ω _ P _ X hmeas hpath f _
    apply continuous_iff_continuousAt.mpr
    intro p
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
    · exact Eventually.of_forall fun q =>
        (f.continuous.measurable.comp (hmeas q.1 q.2)).aestronglyMeasurable
    · exact Eventually.of_forall fun q => Eventually.of_forall fun ω => f.norm_coe_le_norm (X q.1 q.2 ω)
    · exact integrable_const _
    · filter_upwards [hpath] with ω hω
      exact (f.continuous.comp hω).continuousAt
