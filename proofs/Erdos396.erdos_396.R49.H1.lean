import OMAReductions.R_Erdos396_erdos_396_R49

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R49.H1 := by
  have hpart1 : ∀ k n : ℕ, k < n →
      n.descFactorial (k + 1) = (k + 1).factorial * n.choose (k + 1) ∧
      (n.descFactorial (k + 1) ∣ n.centralBinom ↔
        (k + 1).factorial ∣ n.centralBinom ∧
        n.choose (k + 1) ∣ n.centralBinom / (k + 1).factorial) := by
    intro k n hkn
    have heq : n.descFactorial (k + 1) = (k + 1).factorial * n.choose (k + 1) :=
      Nat.descFactorial_eq_factorial_mul_choose n (k + 1)
    refine ⟨heq, ?_⟩
    rw [heq]
    constructor
    · rintro ⟨q, hq⟩
      have hf_dvd : (k + 1).factorial ∣ n.centralBinom := ⟨n.choose (k + 1) * q, by rw [hq]; ring⟩
      refine ⟨hf_dvd, ⟨q, ?_⟩⟩
      have hpos : 0 < (k + 1).factorial := Nat.factorial_pos (k + 1)
      have hmul : (k + 1).factorial * (n.centralBinom / (k + 1).factorial) =
          (k + 1).factorial * (n.choose (k + 1) * q) := by
        rw [Nat.mul_div_cancel' hf_dvd, hq]; ring
      exact Nat.eq_of_mul_eq_mul_left hpos hmul
    · rintro ⟨hf_dvd, ⟨q, hq⟩⟩
      refine ⟨q, ?_⟩
      calc n.centralBinom = (k + 1).factorial * (n.centralBinom / (k + 1).factorial) :=
            (Nat.mul_div_cancel' hf_dvd).symm
        _ = (k + 1).factorial * (n.choose (k + 1) * q) := by rw [hq]
        _ = (k + 1).factorial * n.choose (k + 1) * q := by ring
  refine ⟨hpart1, ?_⟩
  intro k n hkn hdvd2
  set F := (k + 1).factorial
  have hF_ne : F ≠ 0 := Nat.factorial_ne_zero (k + 1)
  have hch_ne : n.choose (k + 1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hrough : ∀ p : ℕ, p.Prime → p ∣ n.choose (k + 1) → k + 1 < p := by
    intro p hp hpdvd
    by_contra hle
    push_neg at hle
    have hpF : p ∣ F := hp.dvd_factorial.mpr hle
    have hfac_eq : (n.descFactorial (k + 1)).factorization p = F.factorization p := by
      have hdesc_n : (n.descFactorial (k + 1)).factorization p =
          ∑ i ∈ Finset.range (k + 1), (n - i).factorization p := by
        rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod]
        · simp only [Finsupp.coe_finset_sum, Finset.sum_apply]
        · intro i hi; have := Finset.mem_range.mp hi; omega
      have hdesc_F : F.factorization p =
          ∑ i ∈ Finset.range (k + 1), (k + 1 - i).factorization p := by
        rw [show F = (k + 1).descFactorial (k + 1) from (Nat.descFactorial_self (k + 1)).symm,
          Nat.descFactorial_eq_prod_range, Nat.factorization_prod]
        · simp only [Finsupp.coe_finset_sum, Finset.sum_apply]
        · intro i hi; have := Finset.mem_range.mp hi; omega
      rw [hdesc_n, hdesc_F]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_lt : i < k + 1 := Finset.mem_range.mp hi
      set m := k + 1 - i
      have hm_pos : 0 < m := by omega
      have hm_le : m ≤ k + 1 := by omega
      have hmF : m ∣ F := Nat.dvd_factorial hm_pos hm_le
      set v := m.factorization p
      have hpv_dvd_F : p ^ v ∣ F := (Nat.ordProj_dvd m p).trans hmF
      have hpv1_dvd_F2 : p ^ (v + 1) ∣ F ^ 2 := by
        rw [pow_succ, sq]
        exact mul_dvd_mul hpv_dvd_F hpF
      have hpv1_dvd_diff : p ^ (v + 1) ∣ n - (k + 1) := hpv1_dvd_F2.trans hdvd2
      have hni_eq : n - i = (n - (k + 1)) + m := by omega
      have hni_ne : n - i ≠ 0 := by omega
      have hv_dvd_ni : p ^ v ∣ n - i := by
        rw [hni_eq]
        exact Nat.dvd_add ((Nat.pow_dvd_pow p (Nat.le_succ v)).trans hpv1_dvd_diff) (Nat.ordProj_dvd m p)
      have hv1_not_ni : ¬ p ^ (v + 1) ∣ n - i := by
        intro hdiv
        rw [hni_eq] at hdiv
        have hm_dvd : p ^ (v + 1) ∣ m := (Nat.dvd_add_right hpv1_dvd_diff).mp hdiv
        have hle_v := (Nat.Prime.pow_dvd_iff_le_factorization hp hm_pos.ne').mp hm_dvd
        omega
      have hge : v ≤ (n - i).factorization p :=
        (Nat.Prime.pow_dvd_iff_le_factorization hp hni_ne).mp hv_dvd_ni
      have hlt2 : (n - i).factorization p < v + 1 := by
        by_contra hnot
        exact hv1_not_ni ((Nat.Prime.pow_dvd_iff_le_factorization hp hni_ne).mpr (by omega))
      omega
    have hmul := Nat.descFactorial_eq_factorial_mul_choose n (k + 1)
    have hadd : (n.descFactorial (k + 1)).factorization p =
        F.factorization p + (n.choose (k + 1)).factorization p := by
      rw [hmul, Nat.factorization_mul hF_ne hch_ne, Finsupp.add_apply]
    have hpos : 0 < (n.choose (k + 1)).factorization p :=
      Nat.Prime.factorization_pos_of_dvd hp hch_ne hpdvd
    omega
  have hcop : Nat.Coprime (n.choose (k + 1)) F := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    have hmin := Nat.minFac_prime hne
    have hdvd_g : Nat.minFac (Nat.gcd (n.choose (k + 1)) F) ∣ Nat.gcd (n.choose (k + 1)) F :=
      Nat.minFac_dvd _
    have hp1 : Nat.minFac (Nat.gcd (n.choose (k + 1)) F) ∣ n.choose (k + 1) :=
      hdvd_g.trans (Nat.gcd_dvd_left _ _)
    have hp2 : Nat.minFac (Nat.gcd (n.choose (k + 1)) F) ∣ F :=
      hdvd_g.trans (Nat.gcd_dvd_right _ _)
    have hgt := hrough _ hmin hp1
    have hle := hmin.dvd_factorial.mp hp2
    omega
  refine ⟨hrough, hcop, ?_⟩
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  constructor
  · intro hd
    exact ⟨(dvd_mul_right F _).trans hd, (dvd_mul_left _ F).trans hd⟩
  · rintro ⟨h1, h2⟩
    exact hcop.symm.mul_dvd_of_dvd_of_dvd h1 h2
