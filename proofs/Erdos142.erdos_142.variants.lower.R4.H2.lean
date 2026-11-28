import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R4.H2
  intro N
  apply csSup_le'
  rintro x ⟨S, _, hfree, rfl⟩
  by_contra h
  push_neg at h
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · have hsub : ({a, b} : Set ℕ) ⊆ (S : Set ℕ) := by
      intro y hy
      rcases hy with rfl | rfl
      · exact ha
      · exact hb
    have := hfree {a, b} hsub (by simpa using Nat.isAPOfLength_pair hlt)
    norm_num at this
  · have hsub : ({b, a} : Set ℕ) ⊆ (S : Set ℕ) := by
      intro y hy
      rcases hy with rfl | rfl
      · exact hb
      · exact ha
    have := hfree {b, a} hsub (by simpa using Nat.isAPOfLength_pair hlt)
    norm_num at this
