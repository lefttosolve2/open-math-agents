import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R2.H3 := by
  intro N S hN hSsub
  constructor
  · intro r hr j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    simp only [Finset.mem_Icc] at hj ⊢
    rcases hr with rfl | rfl | rfl <;> omega
  · let F0 := (Finset.Icc 1 (N / 3)).filter (fun j => 0 + 3 * j ∈ S)
    let F1 := (Finset.Icc 1 ((N - 1) / 3)).filter (fun j => 1 + 3 * j ∈ S)
    let F2 := (Finset.Icc 1 ((N - 2) / 3)).filter (fun j => 2 + 3 * j ∈ S)
    let A0 := F0.image (fun j => 0 + 3 * j)
    let A1 := F1.image (fun j => 1 + 3 * j)
    let A2 := F2.image (fun j => 2 + 3 * j)
    have hcov : S ⊆ ((A0 ∪ A1) ∪ A2) ∪ ({1, 2} : Finset ℕ) := by
      intro x hx
      have hxIcc := Finset.mem_Icc.mp (hSsub hx)
      by_cases hx2 : x ≤ 2
      · refine Finset.mem_union_right _ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      · refine Finset.mem_union_left _ ?_
        have hmod : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
        rcases hmod with h0 | h1 | h2
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
          refine Finset.mem_image.mpr ⟨x / 3, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
          have : 0 + 3 * (x / 3) = x := by omega
          rw [this]; exact hx
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          refine Finset.mem_image.mpr ⟨x / 3, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
          have : 1 + 3 * (x / 3) = x := by omega
          rw [this]; exact hx
        · refine Finset.mem_union_right _ ?_
          refine Finset.mem_image.mpr ⟨x / 3, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
          have : 2 + 3 * (x / 3) = x := by omega
          rw [this]; exact hx
    have h12 : ({1, 2} : Finset ℕ).card ≤ 2 := by simp
    have hc0 : A0.card ≤ F0.card := Finset.card_image_le
    have hc1 : A1.card ≤ F1.card := Finset.card_image_le
    have hc2 : A2.card ≤ F2.card := Finset.card_image_le
    have hu1 : (((A0 ∪ A1) ∪ A2) ∪ ({1, 2} : Finset ℕ)).card ≤ ((A0 ∪ A1) ∪ A2).card + ({1, 2} : Finset ℕ).card :=
      Finset.card_union_le _ _
    have hu2 : ((A0 ∪ A1) ∪ A2).card ≤ (A0 ∪ A1).card + A2.card := Finset.card_union_le _ _
    have hu3 : (A0 ∪ A1).card ≤ A0.card + A1.card := Finset.card_union_le _ _
    have hS_le := Finset.card_le_card hcov
    change S.card ≤ F0.card + F1.card + F2.card + 2
    omega
