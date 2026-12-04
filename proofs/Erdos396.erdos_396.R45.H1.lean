import OMAReductions.R_Erdos396_erdos_396_R45

private lemma fact_val_sum (p m b : ℕ) (hp : p.Prime) (hb : Nat.log p m < b) :
    (m.factorial).factorization p = ∑ j ∈ Finset.Ico 1 b, m / p ^ j := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp]
  exact padicValNat_factorial hb

private lemma sum_nat_sub_eq {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (hle : ∀ i ∈ s, g i ≤ f i) :
    ∑ i ∈ s, (f i - g i) = (∑ i ∈ s, f i) - (∑ i ∈ s, g i) := by
  have hadd : (∑ i ∈ s, (f i - g i)) + (∑ i ∈ s, g i) = ∑ i ∈ s, f i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => Nat.sub_add_cancel (hle i hi)
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R45.H1 := by
  have hpart1 : ∀ p k n : ℕ, p.Prime → k < n →
      (∀ j : ℕ, 1 ≤ j →
        (2 * n) / p ^ j - 2 * (n / p ^ j) = (if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0) ∧
        (k + 1 < p ^ j → n / p ^ j - (n - (k + 1)) / p ^ j ≤ 1)) ∧
      (n.centralBinom).factorization p =
        ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ∧
      (n.descFactorial (k + 1)).factorization p =
        ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), (n / p ^ j - (n - (k + 1)) / p ^ j) := by
    intro p k n hp hkn
    have hstep : ∀ j : ℕ, 1 ≤ j →
        (2 * n) / p ^ j - 2 * (n / p ^ j) = (if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0) ∧
        (k + 1 < p ^ j → n / p ^ j - (n - (k + 1)) / p ^ j ≤ 1) := by
      intro j _
      set d := p ^ j
      have hd : 0 < d := pow_pos hp.pos j
      have hdecomp : d * (n / d) + n % d = n := Nat.div_add_mod n d
      have hmod : n % d < d := Nat.mod_lt n hd
      constructor
      · have h2n : 2 * n = d * (2 * (n / d)) + 2 * (n % d) := by linarith
        have hdiv2 : (2 * n) / d = 2 * (n / d) + (2 * (n % d)) / d := by
          rw [h2n, Nat.mul_add_div hd]
        rw [hdiv2, Nat.add_sub_cancel_left]
        split_ifs with hle
        · have hlt : 2 * (n % d) < 2 * d := by omega
          have hge1 : 1 ≤ (2 * (n % d)) / d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
          have hlt2 : (2 * (n % d)) / d < 2 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
          omega
        · exact Nat.div_eq_of_lt (by omega)
      · intro hkd
        by_contra hgt
        have hge2 : (n - (k + 1)) / d + 2 ≤ n / d := by omega
        have h1 : ((n - (k + 1)) / d + 2) * d ≤ (n / d) * d := Nat.mul_le_mul_right d hge2
        have h2 : (n / d) * d ≤ n := Nat.div_mul_le_self n d
        have h3 : n - (k + 1) < ((n - (k + 1)) / d + 1) * d := by
          have := Nat.div_add_mod (n - (k + 1)) d
          have := Nat.mod_lt (n - (k + 1)) hd
          nlinarith
        have hadd : n - (k + 1) + (k + 1) = n := Nat.sub_add_cancel (by omega)
        nlinarith
    set B := Nat.log p (2 * n) + 1
    have hlog2n : Nat.log p (2 * n) < B := Nat.lt_succ_self _
    have hlogn : Nat.log p n < B := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hlog2n
    have hlogsub : Nat.log p (n - (k + 1)) < B := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hlog2n
    have hcb : (n.centralBinom).factorization p =
        ∑ j ∈ Finset.Ico 1 B, ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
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
      have hv_eq : (n.centralBinom).factorization p =
          ((2 * n).factorial).factorization p - 2 * (n.factorial).factorization p := by omega
      rw [hv_eq, fact_val_sum p (2 * n) B hp hlog2n, fact_val_sum p n B hp hlogn, Finset.mul_sum]
      rw [sum_nat_sub_eq]
      intro j _
      have hd : 0 < p ^ j := pow_pos hp.pos j
      have hmul : 2 * (n / p ^ j) * p ^ j ≤ 2 * n := by
        have := Nat.div_mul_le_self n (p ^ j)
        linarith
      exact (Nat.le_div_iff_mul_le hd).mpr hmul
    have hdesc : (n.descFactorial (k + 1)).factorization p =
        ∑ j ∈ Finset.Ico 1 B, (n / p ^ j - (n - (k + 1)) / p ^ j) := by
      have hdesc_mul : n.descFactorial (k + 1) * (n - (k + 1)).factorial = n.factorial := by
        rw [Nat.mul_comm]; exact Nat.factorial_mul_descFactorial (by omega : k + 1 ≤ n)
      have hdesc_ne : n.descFactorial (k + 1) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hdesc_mul; exact Nat.factorial_ne_zero n hdesc_mul.symm
      have hfac_desc : (n.descFactorial (k + 1)).factorization p +
          ((n - (k + 1)).factorial).factorization p = (n.factorial).factorization p := by
        rw [← Finsupp.add_apply, ← Nat.factorization_mul hdesc_ne (Nat.factorial_ne_zero _), hdesc_mul]
      have hv_eq : (n.descFactorial (k + 1)).factorization p =
          (n.factorial).factorization p - ((n - (k + 1)).factorial).factorization p := by omega
      rw [hv_eq, fact_val_sum p n B hp hlogn, fact_val_sum p (n - (k + 1)) B hp hlogsub]
      rw [sum_nat_sub_eq]
      intro j _
      exact Nat.div_le_div_right (by omega)
    exact ⟨hstep, hcb, hdesc⟩
  refine ⟨hpart1, ?_⟩
  intro k n hkn
  have hdesc_ne : n.descFactorial (k + 1) ≠ 0 := by
    have hmul := Nat.factorial_mul_descFactorial (by omega : k + 1 ≤ n)
    intro h0; rw [h0, mul_zero] at hmul; exact Nat.factorial_ne_zero n hmul.symm
  have hcb_ne : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  rw [← Nat.factorization_le_iff_dvd hdesc_ne hcb_ne]
  constructor
  · intro hle p hp _
    have h1 := hpart1 p k n hp hkn
    rw [← h1.2.1, ← h1.2.2]
    exact hle p
  · intro hall p
    by_cases hp : p ∈ (n.descFactorial (k + 1)).primeFactors
    · have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpdvd : p ∣ n.descFactorial (k + 1) := Nat.dvd_of_mem_primeFactors hp
      have h1 := hpart1 p k n hpp hkn
      rw [h1.2.1, h1.2.2]
      exact hall p hpp hpdvd
    · have h0 : (n.descFactorial (k + 1)).factorization p = 0 := by
        rw [← Nat.support_factorization] at hp
        exact Finsupp.notMem_support_iff.mp hp
      omega
