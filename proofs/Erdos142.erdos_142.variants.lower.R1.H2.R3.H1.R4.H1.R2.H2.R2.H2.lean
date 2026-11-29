import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R2

private lemma block_inter_card_le_three (S : Finset ℕ) (hfree : (S : Set ℕ).IsAPOfLengthFree 4) (q : ℕ) :
    (S ∩ Finset.Icc (4 * q + 1) (4 * q + 4)).card ≤ 3 := by
  let B : Finset ℕ := Finset.Icc (4 * q + 1) (4 * q + 4)
  change (S ∩ B).card ≤ 3
  have hBcard : B.card = 4 := by
    simp only [B, Nat.card_Icc]
    omega
  by_contra hgt
  have hge4 : 4 ≤ (S ∩ B).card := by omega
  have heq : S ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  have hBsubS : (B : Set ℕ) ⊆ (S : Set ℕ) := by
    intro x hx
    have hx' : x ∈ S ∩ B := by rw [heq]; exact hx
    exact (Finset.mem_inter.mp hx').1
  have hB_ap : (B : Set ℕ).IsAPOfLength 4 := by
    refine ⟨4 * q + 1, 1, ?_, ?_⟩
    · rw [ENat.card_coe_set_eq]
      simp [hBcard]
    · ext x
      simp only [Finset.mem_coe, Finset.mem_Icc, Set.mem_setOf_eq, B, smul_eq_mul, mul_one]
      constructor
      · intro hx
        refine ⟨x - (4 * q + 1), ?_, by omega⟩
        have hlt : x - (4 * q + 1) < 4 := by omega
        exact_mod_cast hlt
      · rintro ⟨n, hn, rfl⟩
        have hn4 : n < 4 := by exact_mod_cast hn
        omega
  have h41 : (4 : ℕ∞) ≤ 1 := hfree (B : Set ℕ) hBsubS hB_ap
  norm_num at h41

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R2.H2 := by
  intro N S hSsub hfree
  let Q := (N + 3) / 4
  have hcov : S ⊆ (Finset.range Q).biUnion (fun q => S ∩ Finset.Icc (4 * q + 1) (4 * q + 4)) := by
    intro x hx
    have hxIcc := Finset.mem_Icc.mp (hSsub hx)
    refine Finset.mem_biUnion.mpr ⟨(x - 1) / 4, ?_, ?_⟩
    · rw [Finset.mem_range]
      omega
    · refine Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hcard : S.card ≤ 3 * Q := by
    calc
      S.card ≤ ((Finset.range Q).biUnion (fun q => S ∩ Finset.Icc (4 * q + 1) (4 * q + 4))).card :=
        Finset.card_le_card hcov
      _ ≤ ∑ q ∈ Finset.range Q, (S ∩ Finset.Icc (4 * q + 1) (4 * q + 4)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ Finset.range Q, 3 :=
        Finset.sum_le_sum fun q _ => block_inter_card_le_three S hfree q
      _ = 3 * Q := by simp [mul_comm]
  have h4Q : 4 * Q ≤ N + 3 := by omega
  omega
