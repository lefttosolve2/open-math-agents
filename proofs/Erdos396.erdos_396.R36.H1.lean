import OMAReductions.R_Erdos396_erdos_396_R36

private lemma r36_two_mul_div_sub (n d : ℕ) (hd : 0 < d) :
    (2 * n) / d - 2 * (n / d) = if d ≤ 2 * (n % d) then 1 else 0 := by
  have hdiv := Nat.div_add_mod n d
  have hmod : n % d < d := Nat.mod_lt n hd
  have h2n : 2 * n = d * (2 * (n / d)) + 2 * (n % d) := by linarith
  rw [h2n, Nat.mul_add_div hd]
  split_ifs with h
  · have hq : (2 * (n % d)) / d = 1 := by apply Nat.div_eq_of_lt_le <;> omega
    omega
  · have hq : (2 * (n % d)) / d = 0 := Nat.div_eq_of_lt (by omega)
    omega

private lemma r36_cb_lt_cube (n p : ℕ) (hp : p.Prime) (hlt : 2 * n < p ^ 3) :
    (n.centralBinom).factorization p =
      (if p ≤ 2 * (n % p) then 1 else 0) + (if p ^ 2 ≤ 2 * (n % p ^ 2) then 1 else 0) := by
  haveI : Fact p.Prime := ⟨hp⟩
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
  have hlog2n : Nat.log p (2 * n) < 3 := by
    by_cases hn0 : n = 0
    · subst hn0; simp
    · exact Nat.log_lt_of_lt_pow (by omega) hlt
  have hlogn : Nat.log p n < 3 := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hlog2n
  have hv2n : ((2 * n).factorial).factorization p = (2 * n) / p + (2 * n) / p ^ 2 := by
    rw [Nat.factorization_def _ hp, padicValNat_factorial hlog2n]
    have hIco : Finset.Ico 1 3 = {1, 2} := by decide
    rw [hIco, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), pow_one]
  have hvn : (n.factorial).factorization p = n / p + n / p ^ 2 := by
    rw [Nat.factorization_def _ hp, padicValNat_factorial hlogn]
    have hIco : Finset.Ico 1 3 = {1, 2} := by decide
    rw [hIco, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), pow_one]
  have h1 := r36_two_mul_div_sub n p hp.pos
  have h2 := r36_two_mul_div_sub n (p ^ 2) (pow_pos hp.pos 2)
  have hle1 : 2 * (n / p) ≤ (2 * n) / p := by
    rw [Nat.le_div_iff_mul_le hp.pos]; have := Nat.div_mul_le_self n p; nlinarith
  have hle2 : 2 * (n / p ^ 2) ≤ (2 * n) / p ^ 2 := by
    rw [Nat.le_div_iff_mul_le (pow_pos hp.pos 2)]
    have := Nat.div_mul_le_self n (p ^ 2); nlinarith
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R36.H1 := by
  have hpart2 : ∀ k n p : ℕ, k < n → p.Prime → 2 * k < p → 2 * n < p ^ 3 →
      (p ∣ n.descFactorial (k + 1) →
        (n.centralBinom).factorization p = if p ^ 2 ≤ 2 * (n % p ^ 2) then 1 else 0) ∧
      ((n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p ↔
        (p ∣ n.descFactorial (k + 1) →
          ¬ p ^ 2 ∣ n.descFactorial (k + 1) ∧ p ^ 2 ≤ 2 * (n % p ^ 2))) := by
    intro k n p hkn hp h2kp h2np
    have hdesc_ne : n.descFactorial (k + 1) ≠ 0 := by
      have hmul := Nat.factorial_mul_descFactorial (by omega : k + 1 ≤ n)
      intro h0; rw [h0, mul_zero] at hmul; exact Nat.factorial_ne_zero n hmul.symm
    have hcb_of_dvd : p ∣ n.descFactorial (k + 1) →
        (n.centralBinom).factorization p = if p ^ 2 ≤ 2 * (n % p ^ 2) then 1 else 0 := by
      intro hdvd
      rw [Nat.descFactorial_eq_prod_range] at hdvd
      obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finset_prod_iff _).mp hdvd
      have hik : i < k + 1 := Finset.mem_range.mp hi
      have hmod : n % p = i := by
        obtain ⟨q, hq⟩ := hpi
        have hn_eq : n = p * q + i := by omega
        rw [hn_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [r36_cb_lt_cube n p hp h2np, hmod, if_neg (by omega), zero_add]
    refine ⟨hcb_of_dvd, ?_⟩
    by_cases hpdvd : p ∣ n.descFactorial (k + 1)
    · have hcb_eq := hcb_of_dvd hpdvd
      have hpos : 1 ≤ (n.descFactorial (k + 1)).factorization p :=
        hp.factorization_pos_of_dvd hdesc_ne hpdvd
      have hp2_iff : p ^ 2 ∣ n.descFactorial (k + 1) ↔
          2 ≤ (n.descFactorial (k + 1)).factorization p :=
        hp.pow_dvd_iff_le_factorization hdesc_ne
      rw [hcb_eq]
      constructor
      · intro hle _
        split_ifs at hle with hsq
        · exact ⟨fun h2 => by have := hp2_iff.mp h2; omega, hsq⟩
        · omega
      · intro h
        obtain ⟨hn2, hsq⟩ := h hpdvd
        rw [if_pos hsq]
        have hlt2 : ¬ 2 ≤ (n.descFactorial (k + 1)).factorization p := fun h2 => hn2 (hp2_iff.mpr h2)
        omega
    · have h0 : (n.descFactorial (k + 1)).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hpdvd
      rw [h0]
      exact ⟨fun _ h => absurd h hpdvd, fun _ => Nat.zero_le _⟩
  refine ⟨r36_cb_lt_cube, hpart2, ?_⟩
  intro k n hkn
  have hdesc_ne : n.descFactorial (k + 1) ≠ 0 := by
    have hmul := Nat.factorial_mul_descFactorial (by omega : k + 1 ≤ n)
    intro h0; rw [h0, mul_zero] at hmul; exact Nat.factorial_ne_zero n hmul.symm
  have hcb_ne : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  rw [← Nat.factorization_le_iff_dvd hdesc_ne hcb_ne]
  constructor
  · intro hle
    refine ⟨fun p _ _ => hle p, fun p hp h2kp h2np hpdvd => ?_⟩
    exact (hpart2 k n p hkn hp h2kp h2np).2.mp (hle p) hpdvd
  · rintro ⟨h1, h2⟩ p
    by_cases hp : p ∈ (n.descFactorial (k + 1)).primeFactors
    · have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      by_cases hcase : p ≤ 2 * k ∨ p ^ 3 ≤ 2 * n
      · exact h1 p hpp hcase
      · push_neg at hcase
        exact (hpart2 k n p hkn hpp hcase.1 hcase.2).2.mpr (h2 p hpp hcase.1 hcase.2)
    · have h0 : (n.descFactorial (k + 1)).factorization p = 0 := by
        rw [← Nat.support_factorization] at hp
        exact Finsupp.notMem_support_iff.mp hp
      omega
