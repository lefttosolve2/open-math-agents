import OMAReductions.R_Erdos396_erdos_396_R41

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R41.H1 := by
  have hultra : ∀ p L q u : ℕ, p.Prime → 0 < u → u < p ^ L →
      u.factorization p < L ∧ (p ^ L * q + u).factorization p = u.factorization p := by
    intro p L q u hp hu huL
    have hu0 : u ≠ 0 := hu.ne'
    have hsum0 : p ^ L * q + u ≠ 0 := by omega
    set v := u.factorization p
    have hv_dvd : p ^ v ∣ u := Nat.ordProj_dvd u p
    have hv_lt : v < L := by
      have hle : p ^ v ≤ u := Nat.le_of_dvd hu hv_dvd
      have hlt : p ^ v < p ^ L := lt_of_le_of_lt hle huL
      exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
    have hv_dvd_sum : p ^ v ∣ p ^ L * q + u := by
      have h1 : p ^ v ∣ p ^ L := Nat.pow_dvd_pow p hv_lt.le
      exact Nat.dvd_add (h1.trans (dvd_mul_right _ _)) hv_dvd
    have hv_not_dvd_u : ¬ p ^ (v + 1) ∣ u := by
      intro hdiv
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp hu0).mp hdiv
      omega
    have hv_not_dvd_sum : ¬ p ^ (v + 1) ∣ p ^ L * q + u := by
      intro hdiv
      have h1 : p ^ (v + 1) ∣ p ^ L := Nat.pow_dvd_pow p (by omega)
      have h2 : p ^ (v + 1) ∣ p ^ L * q := h1.trans (dvd_mul_right _ _)
      exact hv_not_dvd_u ((Nat.dvd_add_right h2).mp hdiv)
    have hge : v ≤ (p ^ L * q + u).factorization p :=
      (Nat.Prime.pow_dvd_iff_le_factorization hp hsum0).mp hv_dvd_sum
    have hlt2 : (p ^ L * q + u).factorization p < v + 1 := by
      by_contra hnot
      have hge1 : v + 1 ≤ (p ^ L * q + u).factorization p := by omega
      exact hv_not_dvd_sum ((Nat.Prime.pow_dvd_iff_le_factorization hp hsum0).mpr hge1)
    exact ⟨hv_lt, by omega⟩
  have hhensel : ∀ p k L q m : ℕ, p.Prime → k < m → m < p ^ L →
      ((p ^ L * q + m).descFactorial (k + 1)).factorization p =
        (m.descFactorial (k + 1)).factorization p := by
    intro p k L q m hp hkm hmL
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
    have hne1 : ∀ i ∈ Finset.range (k + 1), p ^ L * q + m - i ≠ 0 := by
      intro i hi
      have : i < k + 1 := Finset.mem_range.mp hi
      omega
    have hne2 : ∀ i ∈ Finset.range (k + 1), m - i ≠ 0 := by
      intro i hi
      have : i < k + 1 := Finset.mem_range.mp hi
      omega
    rw [Nat.factorization_prod hne1, Nat.factorization_prod hne2]
    simp only [Finsupp.coe_finset_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt : i < k + 1 := Finset.mem_range.mp hi
    have hsub : p ^ L * q + m - i = p ^ L * q + (m - i) := by omega
    rw [hsub]
    exact (hultra p L q (m - i) hp (by omega) (by omega)).2
  refine ⟨hultra, hhensel, ?_⟩
  intro k n hkn
  have hdesc_ne : n.descFactorial (k + 1) ≠ 0 := by
    have hmul := Nat.factorial_mul_descFactorial (by omega : k + 1 ≤ n)
    intro h0; rw [h0, mul_zero] at hmul; exact Nat.factorial_ne_zero n hmul.symm
  have hcb_ne : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  have hfac_le : ∀ p : ℕ, ((k + 1).factorial).factorization p ≤ (n.descFactorial (k + 1)).factorization p := by
    have hdvd : (k + 1).factorial ∣ n.descFactorial (k + 1) :=
      ⟨n.choose (k + 1), by rw [Nat.descFactorial_eq_factorial_mul_choose]⟩
    exact (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) hdesc_ne).mpr hdvd
  have hmod_eq : ∀ p L : ℕ, p.Prime → k + 1 < p ^ L → n % p ^ L = k + 1 →
      (n.descFactorial (k + 1)).factorization p = ((k + 1).factorial).factorization p := by
    intro p L hp hkL hmod
    have hdecomp : p ^ L * (n / p ^ L) + (k + 1) = n := by
      rw [← hmod]; exact Nat.div_add_mod n (p ^ L)
    rw [← hdecomp, hhensel p k L (n / p ^ L) (k + 1) hp (Nat.lt_succ_self k) hkL,
      Nat.descFactorial_self]
  refine ⟨hfac_le, hmod_eq, ?_⟩
  intro hall
  rw [← Nat.factorization_le_iff_dvd hdesc_ne hcb_ne]
  intro p
  by_cases hp : p ∈ (n.descFactorial (k + 1)).primeFactors
  · have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ n.descFactorial (k + 1) := Nat.dvd_of_mem_primeFactors hp
    rcases hall p hpp hpdvd with ⟨L, hkL, hmod, hle⟩ | hle
    · rw [hmod_eq p L hpp hkL hmod]
      exact hle
    · exact hle
  · have h0 : (n.descFactorial (k + 1)).factorization p = 0 := by
      rw [← Nat.support_factorization] at hp
      exact Finsupp.notMem_support_iff.mp hp
    omega
