import OMAStatements.S_arxiv_2609_20422
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_20422.main := by
  intro k hk M hM h1 h2
  have memP : ∀ i ∈ M, ∀ x, (x = i - 1 ∨ x = i) →
      x ∈ M.biUnion (fun i => ({i - 1, i} : Finset ℕ)) := by
    intro i hi x hx
    rw [Finset.mem_biUnion]
    refine ⟨i, hi, ?_⟩
    rcases hx with rfl | rfl <;> simp
  by_cases hkM : k ∈ M
  · have hS : (Finset.Icc 1 k \ M).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hM]
      simp
      omega
    set g := (Finset.Icc 1 k \ M).max' hS with hg
    have hgS : g ∈ Finset.Icc 1 k \ M := Finset.max'_mem _ _
    rw [Finset.mem_sdiff, Finset.mem_Icc] at hgS
    have hgk : g ≠ k := by
      intro e
      exact hgS.2 (e ▸ hkM)
    have habove : ∀ j, g < j → j ≤ k → j ∈ M := by
      intro j hgj hjk
      by_contra hj
      have : j ∈ Finset.Icc 1 k \ M := by
        rw [Finset.mem_sdiff, Finset.mem_Icc]
        exact ⟨⟨by omega, hjk⟩, hj⟩
      have := Finset.le_max' _ _ this
      omega
    apply Finset.card_le_card_of_injOn (fun i => if g < i then i - 1 else i)
    · intro i hi
      have hi' := Finset.mem_Icc.mp (hM hi)
      by_cases hgi : g < i
      · simp only [hgi, if_true]
        rw [Finset.mem_coe, Finset.mem_inter, Finset.mem_Icc]
        exact ⟨memP i hi _ (Or.inl rfl), by omega, by omega⟩
      · simp only [hgi, if_false]
        have hne : i ≠ g := by
          intro e
          exact hgS.2 (e ▸ hi)
        rw [Finset.mem_coe, Finset.mem_inter, Finset.mem_Icc]
        exact ⟨memP i hi _ (Or.inr rfl), by omega, by omega⟩
    · intro a ha b hb hab
      have ha' := Finset.mem_Icc.mp (hM ha)
      have hb' := Finset.mem_Icc.mp (hM hb)
      have hna : a ≠ g := by
        intro e
        exact hgS.2 (e ▸ ha)
      have hnb : b ≠ g := by
        intro e
        exact hgS.2 (e ▸ hb)
      simp only at hab
      split_ifs at hab <;> omega
  · apply Finset.card_le_card
    intro i hi
    have hi' := Finset.mem_Icc.mp (hM hi)
    have hne : i ≠ k := by
      intro e
      exact hkM (e ▸ hi)
    rw [Finset.mem_inter, Finset.mem_Icc]
    exact ⟨memP i hi _ (Or.inr rfl), by omega, by omega⟩
