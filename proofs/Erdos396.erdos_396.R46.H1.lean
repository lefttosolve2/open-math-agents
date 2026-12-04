import OMAReductions.R_Erdos396_erdos_396_R46

private lemma legendre_fact (p n : ℕ) (hp : p.Prime) :
    (p - 1) * (n.factorial).factorization p + (p.digits n).sum = n := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp]
  have h := sub_one_mul_padicValNat_factorial (p := p) n
  have hle : (p.digits n).sum ≤ n := by
      clear h
      induction n using Nat.strong_induction_on with
      | h k ih =>
        rcases eq_or_ne k 0 with rfl | hk0
        · simp
        · rw [Nat.digits_def' hp.one_lt (Nat.pos_of_ne_zero hk0), List.sum_cons]
          have hlt : k / p < k := Nat.div_lt_self (Nat.pos_of_ne_zero hk0) hp.one_lt
          have hdiv := Nat.div_add_mod k p
          have := ih (k / p) hlt
          have : k / p ≤ p * (k / p) := Nat.le_mul_of_pos_left _ hp.pos
          linarith
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R46.H1 := by
  have hpart1 : ∀ p k n : ℕ, p.Prime → k < n →
      (p - 1) * (n.descFactorial (k + 1)).factorization p + (p.digits n).sum =
        (k + 1) + (p.digits (n - (k + 1))).sum ∧
      (p - 1) * (n.centralBinom).factorization p + (p.digits (2 * n)).sum =
        2 * (p.digits n).sum ∧
      ((n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p ↔
        (k + 1) + (p.digits (n - (k + 1))).sum + (p.digits (2 * n)).sum ≤
          3 * (p.digits n).sum) ∧
      ((n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p →
        k + 2 ≤ 3 * (p.digits n).sum) := by
    intro p k n hp hkn
    have hp1 : 0 < p - 1 := by have := hp.two_le; omega
    have hdesc_mul : n.descFactorial (k + 1) * (n - (k + 1)).factorial = n.factorial := by
      rw [Nat.mul_comm]; exact Nat.factorial_mul_descFactorial (by omega : k + 1 ≤ n)
    have hdesc_ne : n.descFactorial (k + 1) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hdesc_mul
      exact Nat.factorial_ne_zero n hdesc_mul.symm
    have hfac_desc : (n.descFactorial (k + 1)).factorization p +
        ((n - (k + 1)).factorial).factorization p = (n.factorial).factorization p := by
      rw [← Finsupp.add_apply, ← Nat.factorization_mul hdesc_ne (Nat.factorial_ne_zero _), hdesc_mul]
    have hleg_n := legendre_fact p n hp
    have hleg_sub := legendre_fact p (n - (k + 1)) hp
    have h1 : (p - 1) * (n.descFactorial (k + 1)).factorization p + (p.digits n).sum =
        (k + 1) + (p.digits (n - (k + 1))).sum := by
      have hmul : (p - 1) * (n.descFactorial (k + 1)).factorization p +
          (p - 1) * ((n - (k + 1)).factorial).factorization p =
          (p - 1) * (n.factorial).factorization p := by
        rw [← Nat.mul_add, hfac_desc]
      omega
    have hcb_mul : n.centralBinom * (n.factorial * n.factorial) = (2 * n).factorial := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
      have hsub : 2 * n - n = n := by omega
      rw [hsub] at h
      linarith [mul_assoc (Nat.choose (2 * n) n) n.factorial n.factorial]
    have hcb_ne : n.centralBinom ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hcb_mul
      exact Nat.factorial_ne_zero (2 * n) hcb_mul.symm
    have hfac_cb : (n.centralBinom).factorization p +
        2 * (n.factorial).factorization p = ((2 * n).factorial).factorization p := by
      have h := congrArg (fun f : ℕ →₀ ℕ => f p)
        (Nat.factorization_mul hcb_ne (mul_ne_zero (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)))
      rw [hcb_mul, Nat.factorization_mul (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)] at h
      simp only [Finsupp.add_apply] at h
      omega
    have hleg_2n := legendre_fact p (2 * n) hp
    have h2 : (p - 1) * (n.centralBinom).factorization p + (p.digits (2 * n)).sum =
        2 * (p.digits n).sum := by
      have hmul : (p - 1) * (n.centralBinom).factorization p +
          2 * ((p - 1) * (n.factorial).factorization p) =
          (p - 1) * ((2 * n).factorial).factorization p := by
        have := congrArg ((p - 1) * ·) hfac_cb
        linarith
      omega
    have h3 : (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p ↔
        (k + 1) + (p.digits (n - (k + 1))).sum + (p.digits (2 * n)).sum ≤
          3 * (p.digits n).sum := by
      constructor
      · intro hle
        have hmul := Nat.mul_le_mul_left (p - 1) hle
        omega
      · intro hle
        have hmul : (p - 1) * (n.descFactorial (k + 1)).factorization p ≤
            (p - 1) * (n.centralBinom).factorization p := by omega
        exact Nat.le_of_mul_le_mul_left hmul hp1
    have h4 : (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p →
        k + 2 ≤ 3 * (p.digits n).sum := by
      intro hle
      have h3' := h3.mp hle
      have h2n_pos : 0 < (p.digits (2 * n)).sum := by
        have h2n_ne : 2 * n ≠ 0 := by omega
        have hne : p.digits (2 * n) ≠ [] := by
          intro hemp
          have := Nat.ofDigits_digits p (2 * n)
          rw [hemp] at this
          simp at this
          omega
        by_contra h0
        have hsum0 : (p.digits (2 * n)).sum = 0 := by omega
        have hall0 : ∀ d ∈ p.digits (2 * n), d = 0 := List.sum_eq_zero_iff.mp hsum0
        have hlast : (p.digits (2 * n)).getLast hne ≠ 0 :=
          Nat.getLast_digit_ne_zero p h2n_ne
        exact hlast (hall0 _ (List.getLast_mem hne))
      omega
    exact ⟨h1, h2, h3, h4⟩
  refine ⟨hpart1, ?_⟩
  intro k n hkn
  have hdesc_ne : n.descFactorial (k + 1) ≠ 0 := by
    have hmul := Nat.factorial_mul_descFactorial (by omega : k + 1 ≤ n)
    intro h0; rw [h0, mul_zero] at hmul; exact Nat.factorial_ne_zero n hmul.symm
  have hcb_ne : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  rw [← Nat.factorization_le_iff_dvd hdesc_ne hcb_ne]
  constructor
  · intro hle p hp _
    exact (hpart1 p k n hp hkn).2.2.1.mp (hle p)
  · intro hall p
    by_cases hp : p ∈ (n.descFactorial (k + 1)).primeFactors
    · have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpdvd : p ∣ n.descFactorial (k + 1) := Nat.dvd_of_mem_primeFactors hp
      exact (hpart1 p k n hpp hkn).2.2.1.mpr (hall p hpp hpdvd)
    · have h0 : (n.descFactorial (k + 1)).factorization p = 0 := by
        rw [← Nat.support_factorization] at hp
        exact Finsupp.notMem_support_iff.mp hp
      omega
