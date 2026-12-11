import OMAReductions.R_Erdos542_erdos_542_variants_one_add_little_o_R2_H2_R2

open Finset

theorem OMA.solution : OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R2_H2_R2.H2 := by
  intro K hK ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt ((K : ℝ)^2 / ε)
  let e := m + 1
  refine ⟨e, by dsimp [e]; omega, ?_⟩
  intro n hn A hA hcut hlarge
  classical
  let S := Icc 2 K
  let B := fun p : ℕ => (Ioc 0 n).filter (fun x => p ^ e ∣ x)
  have hcover : A ⊆ S.biUnion B := by
    intro a ha
    obtain ⟨p, hp, hd⟩ := hlarge a ha
    exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨mem_Ioc.mpr (mem_Icc.mp (hA ha)), hd⟩⟩
  have hc : A.card ≤ S.card * (n / 2 ^ e) := calc
    A.card ≤ (S.biUnion B).card := card_le_card hcover
    _ ≤ ∑ p ∈ S, (B p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ S, n / 2 ^ e := sum_le_sum (by
      intro p hp
      rw [show (B p).card = n / p ^ e from Nat.Ioc_filter_dvd_card_eq_div _ _]
      exact Nat.div_le_div_left (Nat.pow_le_pow_left (mem_Icc.mp hp).1 _) (by positivity))
    _ = _ := by simp
  have hsize : S.card ≤ K := by simp [S, Nat.card_Icc]
  have hnat : A.card * 2 ^ e ≤ K * n := calc
    _ ≤ (K * (n / 2 ^ e)) * 2 ^ e := Nat.mul_le_mul_right _ (hc.trans (Nat.mul_le_mul_right _ hsize))
    _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  have hreal : (A.card : ℝ) * (2 : ℝ)^e ≤ K * (n : ℝ) := by exact_mod_cast hnat
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow : (m : ℝ) ≤ (2 : ℝ)^e := by
    exact_mod_cast (show m ≤ 2 ^ e from (Nat.le_succ m).trans e.lt_two_pow_self.le)
  have hbudget : (K : ℝ)^2 ≤ ε * (2 : ℝ)^e := by
    have := (div_lt_iff₀ hε).mp hm
    nlinarith [mul_le_mul_of_nonneg_left hpow hε.le]
  calc
    ∑ a ∈ A, (1 : ℝ) / a ≤ ∑ _a ∈ A, (K : ℝ) / n := sum_le_sum (by
      intro a ha
      have ha' : (0 : ℝ) < a := by exact_mod_cast (mem_Icc.mp (hA ha)).1
      apply (div_le_div_iff₀ ha' hn').mpr
      simpa using (show (n : ℝ) ≤ (K : ℝ) * a by exact_mod_cast (hcut a ha).le))
    _ = (A.card : ℝ) * K / n := by simp [mul_div_assoc]
    _ ≤ ε := by
      apply (div_le_iff₀ hn').mpr
      apply le_of_mul_le_mul_right (a := (2 : ℝ)^e) _ (by positivity)
      calc
        (A.card : ℝ) * K * (2 : ℝ)^e = (A.card * (2 : ℝ)^e) * K := by ring
        _ ≤ (K * (n : ℝ)) * K := mul_le_mul_of_nonneg_right hreal (by positivity)
        _ = (K : ℝ)^2 * n := by ring
        _ ≤ _ := by simpa [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_right hbudget hn'.le
