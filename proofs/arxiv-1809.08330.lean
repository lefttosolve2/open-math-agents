import OMAStatements.S_arxiv_1809_08330

open Finset OMA.S_arxiv_1809_08330

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_08330.main := by
  classical
  intro n p hp α hα i
  dsimp only
  let p' := Function.update p i 0
  let r := rejectionCount p α
  let r' := rejectionCount p' α
  change (p i ≤ threshold n α r ↔ p i ≤ threshold n α r') ∧
    (p i ≤ threshold n α r' ↔ r' = r)
  have hmono : Monotone (threshold n α) := by
    intro a b hab
    unfold threshold
    gcongr
    exact hα.1.le
  have hsub (t : ℝ) : below p t ⊆ below p' t := by
    intro j hj
    simp only [below,mem_filter,mem_univ,true_and] at hj ⊢
    by_cases h : j = i
    · subst j
      simpa [p'] using (hp i).1.trans hj
    · simpa [p',Function.update_of_ne h] using hj
  have hr : r ∈ eligible p α := max'_mem _ _
  have hr' : r' ∈ eligible p' α := max'_mem _ _
  have hrr : r ≤ r' := by
    apply le_max'
    rw [eligible,mem_filter] at hr ⊢
    exact ⟨hr.1,hr.2.trans (card_le_card (hsub _))⟩
  have hback : p i ≤ threshold n α r' → r' = r := by
    intro hi
    have heq : below p' (threshold n α r') = below p (threshold n α r') := by
      apply Subset.antisymm _ (hsub _)
      intro j hj
      simp only [below,mem_filter,mem_univ,true_and] at hj ⊢
      by_cases h : j = i
      · rwa [h]
      · simpa [p',Function.update_of_ne h] using hj
    have hle : r' ≤ r := by
      apply le_max'
      rw [eligible,mem_filter] at hr' ⊢
      exact ⟨hr'.1,heq ▸ hr'.2⟩
    exact le_antisymm hle hrr
  have horig : r' = r → p i ≤ threshold n α r' := by
    intro heq
    by_contra! hni
    have hn : r < n := by
      rw [eligible,mem_filter] at hr
      have hlt : (below p (threshold n α r)).card < n := by
        have hlt : below p (threshold n α r) ⊂ univ := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,?_⟩
          intro h
          have hi : i ∈ below p (threshold n α r) := h.symm ▸ mem_univ i
          exact (heq ▸ hni).not_ge ((mem_filter.mp hi).2)
        simpa using card_lt_card hlt
      exact hr.2.trans_lt hlt
    have hsub' : insert i (below p (threshold n α r)) ⊆ below p' (threshold n α (r+1)) := by
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simp only [below,mem_filter,mem_univ,true_and,p',Function.update_self]
        unfold threshold
        exact div_nonneg (mul_nonneg hα.1.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      · have hmem := hsub _ hj
        simp only [below,mem_filter,mem_univ,true_and] at hmem ⊢
        exact hmem.trans (hmono (by omega))
    have hne : i ∉ below p (threshold n α r) := fun h => (heq ▸ hni).not_ge (mem_filter.mp h).2
    have hcard := card_le_card hsub'
    rw [card_insert_of_notMem hne] at hcard
    have hel : r+1 ∈ eligible p' α := by
      rw [eligible, mem_filter, mem_range]
      refine ⟨by omega,?_⟩
      exact (Nat.add_le_add_right (mem_filter.mp hr).2 1).trans hcard
    have hlt : r+1 ≤ r' := le_max' _ _ hel
    omega
  exact ⟨⟨fun h => h.trans (hmono hrr),fun h => hback h ▸ h⟩,⟨hback,horig⟩⟩
