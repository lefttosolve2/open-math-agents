import OMAStatements.S_wp_minimum_overlap_problem

theorem OMA.solution : type_of% @OMA.S_wp_minimum_overlap_problem.main := by
  refine ⟨⟨{0, 1, 3, 7}, by decide, by decide⟩, ?_⟩
  intro A hA
  have hcardA : A.card = 4 := (Finset.mem_powersetCard.mp hA).2
  have hcardB : (Finset.univ \ A).card = 4 := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    simp only [Finset.card_univ, Fintype.card_fin, hcardA] at this
    omega
  by_contra h
  push Not at h
  have hle1 : ∀ k : Fin 15, OMA.S_wp_minimum_overlap_problem.overlap A k ≤ 1 := fun k => Nat.lt_succ_iff.mp (h k)
  have h7 : OMA.S_wp_minimum_overlap_problem.overlap A 7 = 0 := by
    unfold OMA.S_wp_minimum_overlap_problem.overlap
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨a, b⟩ hab heq
    simp only [Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and] at hab
    have hval : a.val = b.val := by
      have ha := a.isLt; have hb := b.isLt
      have h7v : (7 : Fin 15).val = 7 := rfl
      dsimp only at heq; rw [h7v] at heq
      omega
    exact hab.2 (Fin.ext hval ▸ hab.1)
  have hsum : ∑ k : Fin 15, OMA.S_wp_minimum_overlap_problem.overlap A k = 16 := by
    have hmaps : ∀ p ∈ A ×ˢ (Finset.univ \ A),
        ∃ k : Fin 15, (p.1.val : ℤ) - (p.2.val : ℤ) + 7 = k.val := by
      rintro ⟨a, b⟩ _
      have ha := a.isLt; have hb := b.isLt
      exact ⟨⟨a.val + 7 - b.val, by omega⟩, by dsimp only; omega⟩
    have hpart : ∑ k : Fin 15, OMA.S_wp_minimum_overlap_problem.overlap A k = (A ×ˢ (Finset.univ \ A)).card := by
      unfold OMA.S_wp_minimum_overlap_problem.overlap
      rw [← Finset.card_biUnion]
      · congr 1
        ext ⟨a, b⟩
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨_, hab, _⟩; exact hab
        · intro hab
          obtain ⟨k, hk⟩ := hmaps (a, b) hab
          exact ⟨k, hab, hk⟩
      · intro k1 _ k2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ h1 h2
        simp only [Finset.mem_filter] at h1 h2
        have ha := a.isLt; have hb := b.isLt; exact hne (Fin.ext (by omega))
    rw [hpart, Finset.card_product, hcardA, hcardB]
  have hbound : ∑ k : Fin 15, OMA.S_wp_minimum_overlap_problem.overlap A k ≤ 14 := by
    have hsplit : ∑ k : Fin 15, OMA.S_wp_minimum_overlap_problem.overlap A k =
        OMA.S_wp_minimum_overlap_problem.overlap A 7 +
        ∑ k ∈ Finset.univ.erase (7 : Fin 15), OMA.S_wp_minimum_overlap_problem.overlap A k :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (7 : Fin 15))).symm
    rw [hsplit, h7, zero_add]
    calc ∑ k ∈ Finset.univ.erase (7 : Fin 15), OMA.S_wp_minimum_overlap_problem.overlap A k
        ≤ ∑ _k ∈ Finset.univ.erase (7 : Fin 15), 1 := Finset.sum_le_sum fun k _ => hle1 k
      _ = 14 := by simp
  omega
