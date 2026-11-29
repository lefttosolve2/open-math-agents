import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R3

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R3.H2 := by
  intro N S hN hSsub
  constructor
  · intro q hq j hj
    simp only [Finset.mem_Icc] at hj ⊢
    have hqle : q ≤ 3 := by omega
    have hmul : q * (N / 4) ≤ 3 * (N / 4) := Nat.mul_le_mul_right (N / 4) hqle
    omega
  · let M := N / 4
    let F : ℕ → Finset ℕ := fun q => (Finset.Icc 1 M).filter (fun j => q * M + 1 * j ∈ S)
    let A : ℕ → Finset ℕ := fun q => (F q).image (fun j => q * M + 1 * j)
    let T : Finset ℕ := Finset.Icc (4 * M + 1) N
    have hcov : S ⊆ (Finset.range 4).biUnion A ∪ T := by
      intro x hx
      have hxIcc := Finset.mem_Icc.mp (hSsub hx)
      by_cases htop : 4 * M + 1 ≤ x
      · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨htop, hxIcc.2⟩)
      · refine Finset.mem_union_left _ ?_
        have hMpos : 0 < M := by omega
        let q := (x - 1) / M
        let j := (x - 1) % M + 1
        have hdm : M * q + (x - 1) % M = x - 1 := Nat.div_add_mod (x - 1) M
        have hmod : (x - 1) % M < M := Nat.mod_lt (x - 1) hMpos
        have hq4 : q < 4 := by
          by_contra hge
          have h4q : 4 ≤ q := by omega
          have : 4 * M ≤ M * q := by nlinarith
          omega
        have heq : q * M + 1 * j = x := by
          have : q * M + (x - 1) % M = x - 1 := by linarith
          omega
        refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_range.mpr hq4, ?_⟩
        refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, heq⟩
        rw [heq]; exact hx
    have hT : T.card ≤ 3 := by
      simp only [T, Nat.card_Icc]
      omega
    have hsum : ((Finset.range 4).biUnion A).card ≤ ∑ q ∈ Finset.range 4, (F q).card := by
      calc
        ((Finset.range 4).biUnion A).card ≤ ∑ q ∈ Finset.range 4, (A q).card := Finset.card_biUnion_le
        _ ≤ ∑ q ∈ Finset.range 4, (F q).card := Finset.sum_le_sum fun q _ => Finset.card_image_le
    calc
      S.card ≤ ((Finset.range 4).biUnion A ∪ T).card := Finset.card_le_card hcov
      _ ≤ ((Finset.range 4).biUnion A).card + T.card := Finset.card_union_le _ _
      _ ≤ (∑ q ∈ Finset.range 4, (F q).card) + 3 := Nat.add_le_add hsum hT
