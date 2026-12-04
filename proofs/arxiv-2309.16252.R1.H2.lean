import OMAReductions.R_arxiv_2309_16252_R1
import Mathlib

-- Step arxiv-2309.16252.R1.H2: hypothesis H2 of reduction arxiv-2309.16252.R1
-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_arxiv_2309_16252_R1.H2 := by
  intro n w R
  have hrel : ∀ i, PresentedGroup.mk R (FreeGroup.of i) = PresentedGroup.mk R (w i).val :=
    fun i => PresentedGroup.mk_eq_mk_of_mul_inv_mem ⟨i, rfl⟩
  refine ⟨?_, ?_⟩
  · have hmap : (commutator (FreeGroup (Fin n))).map (PresentedGroup.mk R) ≤
        commutator (PresentedGroup R) := by
      rw [commutator_def, commutator_def, Subgroup.map_commutator]
      exact Subgroup.commutator_mono le_top le_top
    rw [eq_top_iff, ← PresentedGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    show PresentedGroup.mk R (FreeGroup.of i) ∈ commutator (PresentedGroup R)
    rw [hrel i]
    exact hmap ⟨(w i).val, (w i).property, rfl⟩
  · intro H _ f hf hfw
    have hker : Subgroup.normalClosure R ≤ f.ker := by
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hfw i, mul_inv_cancel]
    let g : PresentedGroup R →* H := QuotientGroup.lift (Subgroup.normalClosure R) f hker
    refine ⟨g, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨PresentedGroup.mk R x, rfl⟩
