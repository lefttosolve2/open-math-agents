import OMAReductions.R_arxiv_2603_17434_R3

-- Step arxiv-2603.17434.R3.H1: hypothesis H1 of reduction arxiv-2603.17434.R3
-- Credit: @autoashandrew
-- H1 := ∀ n : ℕ, n.Prime → (OMA.S_arxiv_2603_17434.setA n).card ≤ 3

theorem OMA.solution : OMA.R_arxiv_2603_17434_R3.H1 := by
  intro p hp
  have hsub : OMA.S_arxiv_2603_17434.setA p ⊆ {1, p - 1} := by
    intro a ha
    have ha2 : a ∈ (Finset.Ico 1 p).filter (fun a => p ∣ a ^ 2 - 1 ∧ a ∣ p ^ 2 - 1) := ha
    rw [Finset.mem_filter, Finset.mem_Ico] at ha2
    obtain ⟨⟨h1a, hap⟩, hdvd, -⟩ := ha2
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    have hfact : (b + 1) ^ 2 - 1 = b * (b + 2) := by
      have h : (b + 1) ^ 2 = b * (b + 2) + 1 := by ring
      rw [h]; exact Nat.add_sub_cancel _ _
    rw [hfact] at hdvd
    rcases (Nat.Prime.dvd_mul hp).mp hdvd with hb | hb
    · have hb0 : b = 0 := by
        rcases Nat.eq_zero_or_pos b with h | h
        · exact h
        · have hle := Nat.le_of_dvd h hb; omega
      subst hb0; simp
    · have hle : p ≤ b + 2 := Nat.le_of_dvd (by omega) hb
      apply Finset.mem_insert.mpr; right
      rw [Finset.mem_singleton]; omega
  refine le_trans (Finset.card_le_card hsub) ?_
  refine le_trans (Finset.card_insert_le _ _) ?_
  simp
