import OMAStatements.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines

theorem OMA.solution : type_of% @OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines.main := by
  intro n i j hij hjn
  have horient : ∀ k : ℕ, OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines.orient i j k =
      ((j : ℤ) - i) * (((k : ℤ) - i) * ((k : ℤ) - j)) := by
    intro k
    unfold OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines.orient
    ring
  have hji : (0 : ℤ) < (j : ℤ) - i := by omega
  have hbelow : OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines.below n i j =
      Finset.Ioo i j := by
    ext k
    simp only [OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines.below,
      Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo, horient]
    constructor
    · rintro ⟨_, hlt⟩
      have hprod : ((k : ℤ) - i) * ((k : ℤ) - j) < 0 := by nlinarith
      constructor <;> by_contra h <;> nlinarith
    · rintro ⟨hik, hkj⟩
      refine ⟨by omega, mul_neg_of_pos_of_neg hji (mul_neg_of_pos_of_neg (by omega) (by omega))⟩
  have habove : OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines.above n i j =
      Finset.range i ∪ Finset.Ioo j (2 * n) := by
    ext k
    simp only [OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines.above,
      Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ioo, horient]
    constructor
    · rintro ⟨hkn, hgt⟩
      have hprod : 0 < ((k : ℤ) - i) * ((k : ℤ) - j) := by nlinarith
      by_cases hki : k < i
      · exact Or.inl hki
      · right; refine ⟨?_, hkn⟩; by_contra hle; nlinarith
    · rintro (hki | ⟨hjk, hkn⟩)
      · refine ⟨by omega, mul_pos hji (mul_pos_of_neg_of_neg (by omega) (by omega))⟩
      · refine ⟨hkn, mul_pos hji (mul_pos (by omega) (by omega))⟩
  have hcb : (OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines.below n i j).card = j - i - 1 := by
    rw [hbelow, Nat.card_Ioo]
  have hca : (OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines.above n i j).card = i + (2 * n - (j + 1)) := by
    have hdisj : Disjoint (Finset.range i) (Finset.Ioo j (2 * n)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_range, Finset.mem_Ioo] at hk1 hk2
      omega
    rw [habove, Finset.card_union_of_disjoint hdisj, Finset.card_range, Nat.card_Ioo]
    omega
  refine ⟨hcb, hca, ?_⟩
  rw [hcb, hca]
  omega
