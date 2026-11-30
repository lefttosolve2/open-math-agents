import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R2.H2 := by
  intro N S hN hS
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
  · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
  · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
  · let F0 := (Finset.Icc 1 (N / 2)).filter (fun j => 0 + j * 1 ∈ S)
    let F1 := (Finset.Icc 1 (N / 2)).filter (fun j => N / 2 + j * 1 ∈ S)
    let A0 := F0.image (fun j => 0 + j * 1)
    let A1 := F1.image (fun j => N / 2 + j * 1)
    have hcov : S ⊆ (A0 ∪ A1) ∪ ({N} : Finset ℕ) := by
      intro x hx
      have hxIcc := Finset.mem_Icc.mp (hS hx)
      by_cases htop : x = N
      · exact Finset.mem_union_right _ (by simp [htop])
      · refine Finset.mem_union_left _ ?_
        by_cases hlo : x ≤ N / 2
        · refine Finset.mem_union_left _ ?_
          refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hlo⟩, ?_⟩, by omega⟩
          simpa using hx
        · refine Finset.mem_union_right _ ?_
          refine Finset.mem_image.mpr ⟨x - N / 2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
          have : N / 2 + (x - N / 2) * 1 = x := by omega
          rw [this]; exact hx
    have hc0 : A0.card ≤ F0.card := Finset.card_image_le
    have hc1 : A1.card ≤ F1.card := Finset.card_image_le
    have hu1 : ((A0 ∪ A1) ∪ ({N} : Finset ℕ)).card ≤ (A0 ∪ A1).card + 1 := by
      simpa using Finset.card_union_le (A0 ∪ A1) ({N} : Finset ℕ)
    have hu2 : (A0 ∪ A1).card ≤ A0.card + A1.card := Finset.card_union_le A0 A1
    have hle := Finset.card_le_card hcov
    change S.card ≤ F0.card + F1.card + 1
    omega
