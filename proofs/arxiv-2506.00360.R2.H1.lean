import OMAReductions.R_arxiv_2506_00360_R2

-- Step arxiv-2506.00360.R2.H1: hypothesis H1 of reduction arxiv-2506.00360.R2

open Equiv OMA.S_arxiv_2506_00360

theorem OMA.solution : OMA.R_arxiv_2506_00360_R2.H1 := by
  intro n m T Y hY f0 f s
  classical
  have key : ∀ t ∈ T, ∀ y ∈ Y, (hY (t * y)).exists.choose = (t, y) := fun t ht y hy =>
    ((hY (t * y)).unique (hY (t * y)).exists.choose_spec ⟨ht, hy, rfl⟩)
  rw [finsum_mem_eq_toFinset_sum]
  simp only [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  have hmaps : ∀ g ∈ (Finset.univ.filter fun g : SymmetricGroup n =>
      f ∘ ⇑g = f0 ∧ Perm.sign g = s), (hY g).exists.choose.1 ∈ T.toFinset := by
    intro g _
    exact Set.mem_toFinset.2 (hY g).exists.choose_spec.1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t ∈ T := Set.mem_toFinset.1 ht
  refine Finset.card_nbij' (fun y => t * y) (fun g => t⁻¹ * g) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
    obtain ⟨hyY, hf, hs⟩ := hy
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Perm.coe_mul]; exact hf
    · rw [map_mul, hs]; group
    · rw [key t ht' y hyY]
  · intro g hg
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
    obtain ⟨⟨hf, hs⟩, hg1⟩ := hg
    have hspec := (hY g).exists.choose_spec
    obtain ⟨h1, h2, h3⟩ := hspec
    rw [hg1] at h1 h3
    have : t⁻¹ * g = (hY g).exists.choose.2 := inv_mul_eq_iff_eq_mul.mpr h3.symm
    refine ⟨this ▸ h2, ?_, ?_⟩
    · rw [Function.comp_assoc, ← Perm.coe_mul, mul_inv_cancel_left]; exact hf
    · rw [map_mul, hs, map_inv]
  · intro y _
    simp
  · intro g _
    simp
