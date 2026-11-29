import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H1_R3

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H1_R3.H2 := by
  intro N A hN hA
  constructor
  · intro t ht
    have htle : t ≤ 3 := by omega
    have hmul : t * (N / 4) ≤ 3 * (N / 4) := Nat.mul_le_mul_right (N / 4) htle
    omega
  · let M := N / 4
    let F : ℕ → Finset ℕ := fun t => (Finset.range M).filter (fun i => t * M + i * 1 ∈ A)
    let B : ℕ → Finset ℕ := fun t => (F t).image (fun i => t * M + i * 1)
    let T : Finset ℕ := Finset.Ico (4 * M) N
    have hcov : A ⊆ (Finset.range 4).biUnion B ∪ T := by
      intro x hx
      have hxlt : x < N := Finset.mem_range.mp (hA hx)
      by_cases htop : 4 * M ≤ x
      · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨htop, hxlt⟩)
      · refine Finset.mem_union_left _ ?_
        have hMpos : 0 < M := by omega
        let t := x / M
        let i := x % M
        have hdm : M * t + i = x := Nat.div_add_mod x M
        have hmod : i < M := Nat.mod_lt x hMpos
        have ht4 : t < 4 := by
          by_contra hge
          have : 4 * M ≤ M * t := by nlinarith
          omega
        have heq : t * M + i * 1 = x := by linarith
        refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr ht4, ?_⟩
        refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmod, ?_⟩, heq⟩
        rw [heq]; exact hx
    have hT : T.card ≤ 3 := by
      simp only [T, Nat.card_Ico]
      omega
    have hsum : ((Finset.range 4).biUnion B).card ≤ ∑ t ∈ Finset.range 4, (F t).card := by
      calc
        ((Finset.range 4).biUnion B).card ≤ ∑ t ∈ Finset.range 4, (B t).card := Finset.card_biUnion_le
        _ ≤ ∑ t ∈ Finset.range 4, (F t).card := Finset.sum_le_sum fun t _ => Finset.card_image_le
    calc
      A.card ≤ ((Finset.range 4).biUnion B ∪ T).card := Finset.card_le_card hcov
      _ ≤ ((Finset.range 4).biUnion B).card + T.card := Finset.card_union_le _ _
      _ ≤ (∑ t ∈ Finset.range 4, (F t).card) + 3 := Nat.add_le_add hsum hT
