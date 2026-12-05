import OMAStatements.S_mo_88129

open MeasureTheory Topology

local instance {E : Type*} [TopologicalSpace E] : MeasurableSpace (OnePoint E) := borel _
local instance {E : Type*} [TopologicalSpace E] : BorelSpace (OnePoint E) := ⟨rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_88129.main := by
  intro E _ _ _ _
  refine ⟨fun μ => ?_, ?_⟩
  · rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
    refine ⟨fun h f _ => h f, fun h f => ?_⟩
    let g : BoundedContinuousFunction (OnePoint E) ℝ :=
      f - BoundedContinuousFunction.const _ (f OnePoint.infty)
    have hg : g OnePoint.infty = 0 := by simp [g]
    have key : ∀ x : E, ∫ ω, f ω ∂(μ x : Measure (OnePoint E))
        = (∫ ω, g ω ∂(μ x : Measure (OnePoint E))) + f OnePoint.infty := by
      intro x
      have : ∀ ω, g ω = f ω - f OnePoint.infty := fun ω => rfl
      simp_rw [this]
      rw [integral_sub (f.integrable _) (integrable_const _)]
      simp
    simp_rw [key]
    exact (h g hg).add continuous_const
  · intro Ω _ P _ X hX hcont f _
    refine continuous_of_dominated (bound := fun _ => ‖f‖) ?_ ?_ (integrable_const _) ?_
    · intro p
      exact (f.continuous.measurable.comp (hX p.1 p.2)).aestronglyMeasurable
    · intro p
      exact Filter.Eventually.of_forall (fun ω => f.norm_coe_le_norm _)
    · filter_upwards [hcont] with ω hω
      exact f.continuous.comp hω
