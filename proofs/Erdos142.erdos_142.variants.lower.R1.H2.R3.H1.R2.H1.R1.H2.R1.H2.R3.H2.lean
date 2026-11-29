import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R3

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R3.H2 := by
  intro N S hN hS
  constructor
  · intro r hr j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    simp only [Finset.mem_Icc] at hj ⊢
    rcases hr with rfl | rfl | rfl <;> omega
  · let F : ℕ → Finset ℕ := fun r => (Finset.Icc 1 ((N - r) / 3)).filter (fun j => r + j * 3 ∈ S)
    let B : ℕ → Finset ℕ := fun r => (F r).image (fun j => r + j * 3)
    have hcov : S ⊆ (Finset.range 3).biUnion B ∪ ({1, 2} : Finset ℕ) := by
      intro x hx
      have hxIcc := Finset.mem_Icc.mp (hS hx)
      by_cases hx2 : x ≤ 2
      · refine Finset.mem_union_right _ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      · refine Finset.mem_union_left _ ?_
        refine Finset.mem_biUnion.mpr ⟨x % 3, Finset.mem_range.mpr (by omega), ?_⟩
        refine Finset.mem_image.mpr ⟨x / 3, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
        have : x % 3 + (x / 3) * 3 = x := by omega
        rw [this]; exact hx
    have h12 : ({1, 2} : Finset ℕ).card ≤ 2 := by simp
    have hsum : ((Finset.range 3).biUnion B).card ≤ ∑ r ∈ Finset.range 3, (F r).card := by
      calc
        ((Finset.range 3).biUnion B).card ≤ ∑ r ∈ Finset.range 3, (B r).card := Finset.card_biUnion_le
        _ ≤ ∑ r ∈ Finset.range 3, (F r).card := Finset.sum_le_sum fun r _ => Finset.card_image_le
    calc
      S.card ≤ ((Finset.range 3).biUnion B ∪ ({1, 2} : Finset ℕ)).card := Finset.card_le_card hcov
      _ ≤ ((Finset.range 3).biUnion B).card + ({1, 2} : Finset ℕ).card := Finset.card_union_le _ _
      _ ≤ (∑ r ∈ Finset.range 3, (F r).card) + 2 := Nat.add_le_add hsum h12
