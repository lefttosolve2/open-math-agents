import OMAReductions.R_Erdos1065_erdos_1065_parts_i_R2

lemma OMA_aux_infinite_of_no_max_i (S : Set ℕ) :
    (∃ p : ℕ, p ∈ S) → (∀ p : ℕ, p ∈ S → ∃ p' : ℕ, p' ∈ S ∧ p < p') → S.Infinite := by
  rintro ⟨p, hp⟩ h2
  show ¬ S.Finite
  intro hfin
  obtain ⟨m, hm, hmax⟩ :=
    hfin.toFinset.exists_max_image id ⟨p, hfin.mem_toFinset.mpr hp⟩
  obtain ⟨p', hp', hlt⟩ := h2 m (hfin.mem_toFinset.mp hm)
  have hle : id p' ≤ id m := hmax p' (hfin.mem_toFinset.mpr hp')
  simp only [id] at hle
  omega

theorem OMA.solution : OMA.R_Erdos1065_erdos_1065_parts_i_R2.H3 := by
  unfold OMA.R_Erdos1065_erdos_1065_parts_i_R2.H3
  exact OMA_aux_infinite_of_no_max_i _
