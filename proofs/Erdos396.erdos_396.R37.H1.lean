import OMAReductions.R_Erdos396_erdos_396_R37

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R37.H1 := by
  have hpart1 : ∀ m k n p : ℕ, 1 ≤ m → k < n → p.Prime → 2 * (m + 1) ≤ p → k < p →
      m * p ≤ n → n < (m + 1) * p →
      (n.centralBinom).factorization p = (if (2 * m + 1) * p ≤ 2 * n then 1 else 0) ∧
      (n.descFactorial (k + 1)).factorization p ≤ 1 := by
    intro m k n p hm hkn hp hmp hkp hmn hnm
    haveI : Fact p.Prime := ⟨hp⟩
    have h2n_lt_p2 : 2 * n < p ^ 2 := by
      have h1 : 2 * n < 2 * ((m + 1) * p) := by omega
      have h2 : 2 * (m + 1) * p ≤ p * p := Nat.mul_le_mul_right p hmp
      rw [sq]; linarith
    have hn_lt_p2 : n < p ^ 2 := by omega
    have hcb_mul : n.centralBinom * (n.factorial * n.factorial) = (2 * n).factorial := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
      have hsub : 2 * n - n = n := by omega
      rw [hsub] at h
      linarith [mul_assoc (Nat.choose (2 * n) n) n.factorial n.factorial]
    have hcb_ne : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
    have hfac_cb : (n.centralBinom).factorization p +
        2 * (n.factorial).factorization p = ((2 * n).factorial).factorization p := by
      have h := congrArg (fun f : ℕ →₀ ℕ => f p)
        (Nat.factorization_mul hcb_ne (mul_ne_zero (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)))
      rw [hcb_mul, Nat.factorization_mul (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)] at h
      simp only [Finsupp.add_apply] at h
      omega
    have hlog2n : Nat.log p (2 * n) < 2 := Nat.log_lt_of_lt_pow (by omega) h2n_lt_p2
    have hlogn : Nat.log p n < 2 := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hlog2n
    have hv2n : ((2 * n).factorial).factorization p = (2 * n) / p := by
      rw [Nat.factorization_def _ hp, padicValNat_factorial hlog2n]
      have hIco : Finset.Ico 1 2 = {1} := by decide
      rw [hIco, Finset.sum_singleton, pow_one]
    have hvn : (n.factorial).factorization p = n / p := by
      rw [Nat.factorization_def _ hp, padicValNat_factorial hlogn]
      have hIco : Finset.Ico 1 2 = {1} := by decide
      rw [hIco, Finset.sum_singleton, pow_one]
    have hndiv : n / p = m := by
      apply Nat.div_eq_of_lt_le
      · linarith
      · linarith
    have h2ndiv : (2 * n) / p = 2 * m + if (2 * m + 1) * p ≤ 2 * n then 1 else 0 := by
      split_ifs with h
      · apply Nat.div_eq_of_lt_le <;> linarith
      · apply Nat.div_eq_of_lt_le <;> linarith
    have hcb_eq : (n.centralBinom).factorization p =
        if (2 * m + 1) * p ≤ 2 * n then 1 else 0 := by
      rw [hv2n, hvn, hndiv, h2ndiv] at hfac_cb
      split_ifs at hfac_cb ⊢ <;> omega
    have hdesc_le : (n.descFactorial (k + 1)).factorization p ≤ 1 := by
      rw [Nat.descFactorial_eq_prod_range]
      have hprod_fac : (∏ i ∈ Finset.range (k + 1), (n - i)).factorization p =
          ∑ i ∈ Finset.range (k + 1), (n - i).factorization p := by
        rw [Nat.factorization_prod (fun i hi => by have := Finset.mem_range.mp hi; omega)]
        simp [Finsupp.finset_sum_apply]
      rw [hprod_fac]
      have hterm_le1 : ∀ i ∈ Finset.range (k + 1), (n - i).factorization p ≤ 1 := by
        intro i hi
        have hik : i < k + 1 := Finset.mem_range.mp hi
        have hni_ne : n - i ≠ 0 := by omega
        by_contra hgt
        have h2 : 2 ≤ (n - i).factorization p := by omega
        have hdvd2 : p ^ 2 ∣ n - i := (hp.pow_dvd_iff_le_factorization hni_ne).mpr h2
        have hle := Nat.le_of_dvd (by omega) hdvd2
        omega
      by_cases hex : ∃ i ∈ Finset.range (k + 1), 0 < (n - i).factorization p
      · obtain ⟨i₀, hi₀, hpos⟩ := hex
        have hzero : ∀ i ∈ Finset.range (k + 1), i ≠ i₀ → (n - i).factorization p = 0 := by
          intro i hi hne
          by_contra hne0
          have hi_dvd : p ∣ n - i := Nat.dvd_of_factorization_pos hne0
          have hi0_dvd : p ∣ n - i₀ := Nat.dvd_of_factorization_pos hpos.ne'
          have hik : i < k + 1 := Finset.mem_range.mp hi
          have hi0k : i₀ < k + 1 := Finset.mem_range.mp hi₀
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hsub : (n - i) - (n - i₀) = i₀ - i := by omega
            have hpd : p ∣ i₀ - i := hsub ▸ Nat.dvd_sub hi_dvd hi0_dvd
            have := Nat.le_of_dvd (by omega) hpd; omega
          · have hsub : (n - i₀) - (n - i) = i - i₀ := by omega
            have hpd : p ∣ i - i₀ := hsub ▸ Nat.dvd_sub hi0_dvd hi_dvd
            have := Nat.le_of_dvd (by omega) hpd; omega
        rw [Finset.sum_eq_single i₀ hzero (fun h => absurd hi₀ h)]
        exact hterm_le1 i₀ hi₀
      · push_neg at hex
        have h0 : ∑ i ∈ Finset.range (k + 1), (n - i).factorization p = 0 :=
          Finset.sum_eq_zero (fun i hi => Nat.eq_zero_of_le_zero (hex i hi))
        omega
    exact ⟨hcb_eq, hdesc_le⟩
  refine ⟨hpart1, ?_⟩
  intro M k n hM hkn
  set B := max (max k (2 * (M + 1))) (n / (M + 1))
  have hdesc_ne : n.descFactorial (k + 1) ≠ 0 := by
    have hmul := Nat.factorial_mul_descFactorial (by omega : k + 1 ≤ n)
    intro h0; rw [h0, mul_zero] at hmul; exact Nat.factorial_ne_zero n hmul.symm
  have hcb_ne : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  rw [← Nat.factorization_le_iff_dvd hdesc_ne hcb_ne]
  constructor
  · intro hle
    refine ⟨fun m hm1 hmM p hp hBp hmp h2n hpdvd => ?_, fun p _ _ => hle p⟩
    have hkp : k < p := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hBp
    have h2Mp : 2 * (M + 1) < p := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hBp
    have h2mp : 2 * (m + 1) ≤ p := by omega
    have hnm : n < (m + 1) * p := by nlinarith
    have hcb0 : (n.centralBinom).factorization p = 0 := by
      rw [(hpart1 m k n p hm1 hkn hp h2mp hkp hmp hnm).1, if_neg (by omega)]
    have hpos : 0 < (n.descFactorial (k + 1)).factorization p :=
      hp.factorization_pos_of_dvd hdesc_ne hpdvd
    have := hle p
    omega
  · rintro ⟨hbig, hsmall⟩ p
    by_cases hp : p ∈ (n.descFactorial (k + 1)).primeFactors
    · have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      by_cases hpB : p ≤ B
      · exact hsmall p hpp hpB
      · have hBp : B < p := by omega
        have hkp : k < p := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hBp
        have h2Mp : 2 * (M + 1) < p := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hBp
        have hdivM : n / (M + 1) < p := lt_of_le_of_lt (le_max_right _ _) hBp
        have hn_lt : n < (M + 1) * p := by
          have := Nat.div_add_mod n (M + 1)
          have hmod := Nat.mod_lt n (by omega : 0 < M + 1)
          nlinarith
        set m := n / p
        have hmp : m * p ≤ n := Nat.div_mul_le_self n p
        have hnm : n < (m + 1) * p := by
          have := Nat.lt_div_mul_add hpp.pos (a := n)
          dsimp only [m]; linarith
        by_cases hm0 : m = 0
        · have hnp : n < p := by
            have : (0 + 1) * p = p := by ring
            rw [hm0] at hnm; linarith
          have hpdvd : p ∣ n.descFactorial (k + 1) := Nat.dvd_of_mem_primeFactors hp
          rw [Nat.descFactorial_eq_prod_range] at hpdvd
          obtain ⟨i, hi, hpi⟩ := (hpp.prime.dvd_finset_prod_iff _).mp hpdvd
          have hik : i < k + 1 := Finset.mem_range.mp hi
          have := Nat.le_of_dvd (by omega) hpi
          omega
        · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
          have hmM : m ≤ M := by
            by_contra hgt
            have : (M + 1) * p ≤ m * p := Nat.mul_le_mul_right p (by omega)
            omega
          have h2Mp : 2 * (M + 1) < p := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hBp
          have h2mp : 2 * (m + 1) ≤ p := by omega
          obtain ⟨hcb_eq, hdesc_le1⟩ := hpart1 m k n p hm1 hkn hpp h2mp hkp hmp hnm
          by_cases hcond : (2 * m + 1) * p ≤ 2 * n
          · rw [hcb_eq, if_pos hcond]; exact hdesc_le1
          · exfalso
            exact hbig m hm1 hmM p hpp hBp hmp (by omega) (Nat.dvd_of_mem_primeFactors hp)
    · have h0 : (n.descFactorial (k + 1)).factorization p = 0 := by
        rw [← Nat.support_factorization] at hp
        exact Finsupp.notMem_support_iff.mp hp
      omega
