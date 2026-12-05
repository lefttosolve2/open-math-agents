import OMAStatements.S_mo_347840
open OMA.S_mo_347840
namespace OMAAux_S_mo_347840

theorem main_aux :
    ∃ (A B : Type) (tA : TopologicalSpace A) (tB : TopologicalSpace B),
      letI := tA
      letI := tB
      LocallyCompactSpace A ∧ LocallyCompactSpace B ∧ T2Space A ∧ T2Space B ∧
        ¬ DiscreteTopology A ∧ ¬ DiscreteTopology B ∧
        ∃ f : C(A, B), ∀ (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X]
          (K : Set C(A, X)), IsCompact K →
            IsCompact ((fun g : C(B, X) => g.comp f) ⁻¹' K)  := by
  have nd : ¬ DiscreteTopology ℝ := by
    intro h
    have := isOpen_discrete ({0} : Set ℝ)
    exact not_isOpen_singleton (0:ℝ) this
  refine ⟨ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    nd, nd, ContinuousMap.id ℝ, fun X _ _ _ K hK => ?_⟩
  have : (fun g : C(ℝ, X) => g.comp (ContinuousMap.id ℝ)) ⁻¹' K = K := by
    ext g
    simp
  rw [this]
  exact hK
end OMAAux_S_mo_347840

theorem OMA.solution : type_of% @OMA.S_mo_347840.main := by exact @OMAAux_S_mo_347840.main_aux
