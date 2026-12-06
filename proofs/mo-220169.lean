import OMAStatements.S_mo_220169
import Mathlib

open scoped commutatorElement

theorem OMA.solution : type_of% @OMA.S_mo_220169.main := by
  have hn : ∀ i, (OMA.S_mo_220169.N i).Normal := fun i => Subgroup.normalClosure_normal
  refine ⟨fun i => ?_, ?_⟩
  · haveI : (OMA.S_mo_220169.N i).Normal := hn i
    apply le_antisymm
    · apply Subgroup.normalClosure_le_normal
      intro g hg
      rw [Set.mem_singleton_iff] at hg
      subst hg
      simp [OMA.S_mo_220169.kill]
    · intro g hg
      have key : (QuotientGroup.mk' (OMA.S_mo_220169.N i)).comp (OMA.S_mo_220169.kill i)
          = QuotientGroup.mk' (OMA.S_mo_220169.N i) := by
        apply FreeGroup.ext_hom
        intro j
        by_cases h : j = i
        · subst h
          simp only [MonoidHom.comp_apply, OMA.S_mo_220169.kill, FreeGroup.lift_apply_of,
            if_pos rfl, map_one]
          symm
          exact (QuotientGroup.eq_one_iff _).2
            (Subgroup.subset_normalClosure (Set.mem_singleton _))
        · simp [OMA.S_mo_220169.kill, h]
      have h1 := congrArg (fun f => f g) key
      simp only [MonoidHom.comp_apply, MonoidHom.mem_ker.mp hg, map_one] at h1
      exact (QuotientGroup.eq_one_iff _).1 h1.symm
  · intro u hu v hv w hw
    haveI := hn 0
    haveI := hn 1
    haveI := hn 2
    have hc : ⁅v, w⁆ ∈ OMA.S_mo_220169.N 1 ⊓ OMA.S_mo_220169.N 2 :=
      ⟨Subgroup.commutator_le_left _ _ (Subgroup.commutator_mem_commutator hv hw),
       Subgroup.commutator_le_right _ _ (Subgroup.commutator_mem_commutator hv hw)⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact Subgroup.commutator_le_left _ _ (Subgroup.commutator_mem_commutator hu hc.1)
    · exact Subgroup.commutator_le_right _ _ (Subgroup.commutator_mem_commutator hu hc.1)
    · exact Subgroup.commutator_le_right _ _ (Subgroup.commutator_mem_commutator hu hc.2)
