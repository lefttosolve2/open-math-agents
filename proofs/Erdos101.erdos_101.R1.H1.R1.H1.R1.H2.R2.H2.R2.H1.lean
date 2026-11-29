import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R2

-- Credit: @DPS0340

namespace OMA.Proof_Erdos101_Gem1

open EuclideanGeometry
open scoped Classical BigOperators

private lemma mem_line_collinear {a b : ℝ²} {S : Set ℝ²}
    (hS : ∀ p ∈ S, p ∈ line[ℝ, a, b]) : Collinear ℝ S := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b -ᵥ a, fun p hp => ?_⟩
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hS p hp)
  exact ⟨r, by simpa [AffineMap.lineMap_apply] using hr.symm⟩

theorem solution_aux : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R2.H1 := by
  intro η hη
  refine ⟨1, ?_⟩
  intro W1 W2 W3 hd12 hd13 hd23 hN hcap C P _ hPfib hCprop ab hab
  let L : AffineSubspace ℝ ℝ² := line[ℝ, (ab.1 : ℝ²), (ab.2 : ℝ²)]
  let Z : Finset W3 := (Finset.univ : Finset W3).filter (fun z => (z : ℝ²) ∈ L)
  have hZ_le : Z.card ≤ 2 := by
    by_contra hlt
    push_neg at hlt
    have hZ3 : 3 ≤ Z.card := hlt
    let Z_img : Finset ℝ² := Z.image (Subtype.val : W3 → ℝ²)
    have hZimg_card : Z_img.card = Z.card :=
      Finset.card_image_of_injective Z Subtype.val_injective
    have hab_ne : (ab.1 : ℝ²) ≠ (ab.2 : ℝ²) := fun eq =>
      Finset.disjoint_left.mp hd12 ab.1.property (eq ▸ ab.2.property)
    have ha_not : (ab.1 : ℝ²) ∉ Z_img := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨z, _, hz⟩
      exact Finset.disjoint_left.mp hd13 ab.1.property (hz ▸ z.property)
    have hb_not : (ab.2 : ℝ²) ∉ Z_img := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨z, _, hz⟩
      exact Finset.disjoint_left.mp hd23 ab.2.property (hz ▸ z.property)
    let A : Finset ℝ² := insert (ab.1 : ℝ²) (insert (ab.2 : ℝ²) Z_img)
    have ha_not2 : (ab.1 : ℝ²) ∉ insert (ab.2 : ℝ²) Z_img := by
      simp [hab_ne, ha_not]
    have hA_card : 5 ≤ A.card := by
      have : A.card = Z.card + 2 := by
        rw [Finset.card_insert_of_notMem ha_not2, Finset.card_insert_of_notMem hb_not, hZimg_card]
      omega
    obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq hA_card
    have hB_sub : (B : Set ℝ²) ⊆ ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²) := by
      intro p hp
      have hpA : p ∈ A := hBA hp
      simp only [A, Finset.mem_insert, Z_img, Finset.mem_image] at hpA
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
      rcases hpA with rfl | rfl | ⟨z, _, rfl⟩
      · exact Or.inl (Or.inl ab.1.property)
      · exact Or.inl (Or.inr ab.2.property)
      · exact Or.inr z.property
    have hB_line : ∀ p ∈ (B : Set ℝ²), p ∈ line[ℝ, (ab.1 : ℝ²), (ab.2 : ℝ²)] := by
      intro p hp
      have hpA : p ∈ A := hBA hp
      simp only [A, Finset.mem_insert, Z_img, Finset.mem_image] at hpA
      rcases hpA with rfl | rfl | ⟨z, hz, rfl⟩
      · exact left_mem_affineSpan_pair ℝ (ab.1 : ℝ²) (ab.2 : ℝ²)
      · exact right_mem_affineSpan_pair ℝ (ab.1 : ℝ²) (ab.2 : ℝ²)
      · exact (Finset.mem_filter.mp hz).2
    have hB_ncard : (B : Set ℝ²).ncard = 5 := by
      rw [Set.ncard_coe_finset, hBcard]
    exact hcap (B : Set ℝ²) hB_sub B.finite_toSet hB_ncard (mem_line_collinear hB_line)
  let F : Finset W3 := (Finset.univ : Finset W3).filter (fun c => (ab.1, ab.2, c) ∈ C)
  let S : W3 → Finset W3 := fun z => F.filter (fun c =>
    ∃ x : W1, ∃ y : W2,
      (x : ℝ²) ∈ line[ℝ, (ab.2 : ℝ²), (c : ℝ²)] ∧
      (y : ℝ²) ∈ line[ℝ, (ab.1 : ℝ²), (c : ℝ²)] ∧
      (z : ℝ²) ∉ line[ℝ, (x : ℝ²), (y : ℝ²)])
  have hF_sub : F ⊆ Z.biUnion S := by
    intro c hc
    have hcC : (ab.1, ab.2, c) ∈ C := (Finset.mem_filter.mp hc).2
    obtain ⟨_, x, y, z, hx, hy, hz, hxy⟩ := hCprop _ hcC
    refine Finset.mem_biUnion.mpr ⟨z, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩
    · exact Finset.mem_filter.mpr ⟨hc, x, y, hx, hy, hxy⟩
  have hF_le_sum : F.card ≤ ∑ z ∈ Z, (S z).card :=
    (Finset.card_le_card hF_sub).trans Finset.card_biUnion_le
  have hF_pos : (0 : ℝ) < (F.card : ℝ) := by
    have hWpos : (0 : ℝ) < ((W1 ∪ W2 ∪ W3).card : ℝ) := by
      exact_mod_cast (show 0 < (W1 ∪ W2 ∪ W3).card by omega)
    exact lt_of_lt_of_le (mul_pos hη hWpos) (hPfib ab hab)
  have hZ_ne : Z.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    rw [hEmpty, Finset.sum_empty] at hF_le_sum
    have hF0 : F.card = 0 := Nat.eq_zero_of_le_zero hF_le_sum
    rw [hF0, Nat.cast_zero] at hF_pos
    exact lt_irrefl 0 hF_pos
  obtain ⟨z, hzZ, hz_max⟩ := Finset.exists_max_image Z (fun z => (S z).card) hZ_ne
  have hsum_le : ∑ z' ∈ Z, (S z').card ≤ Z.card * (S z).card := by
    calc ∑ z' ∈ Z, (S z').card
        ≤ ∑ _z' ∈ Z, (S z).card := Finset.sum_le_sum (fun z' hz' => hz_max z' hz')
      _ = Z.card * (S z).card := by simp
  have hF_le_2S : F.card ≤ 2 * (S z).card :=
    hF_le_sum.trans (hsum_le.trans (Nat.mul_le_mul_right _ hZ_le))
  have hF_le_2S_real : (F.card : ℝ) ≤ 2 * ((S z).card : ℝ) := by
    exact_mod_cast hF_le_2S
  have hSz_ge : (η / 2) * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤ ((S z).card : ℝ) := by
    have hfib := hPfib ab hab
    linarith
  refine ⟨z, (Finset.mem_filter.mp hzZ).2, S z, hSz_ge, ?_⟩
  intro c hcS
  rcases Finset.mem_filter.mp hcS with ⟨hcF, hxy⟩
  exact ⟨(Finset.mem_filter.mp hcF).2, hxy⟩

end OMA.Proof_Erdos101_Gem1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R2.H1 :=
  OMA.Proof_Erdos101_Gem1.solution_aux
