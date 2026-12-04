import OMAReductions.R_Erdos396_erdos_396_R38

private lemma r38_legendre_cb (p n : ℕ) (hp : p.Prime) :
    (p - 1) * (n.centralBinom).factorization p + (p.digits (2 * n)).sum =
      2 * (p.digits n).sum := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hleg : ∀ m : ℕ, (p - 1) * (m.factorial).factorization p + (p.digits m).sum = m := fun m => by
    rw [Nat.factorization_def _ hp]
    have h := sub_one_mul_padicValNat_factorial (p := p) m
    have hle : (p.digits m).sum ≤ m := by
      clear h
      induction m using Nat.strong_induction_on with
      | h k ih =>
        rcases eq_or_ne k 0 with rfl | hk0
        · simp
        · rw [Nat.digits_def' hp.one_lt (Nat.pos_of_ne_zero hk0), List.sum_cons]
          have hlt : k / p < k := Nat.div_lt_self (Nat.pos_of_ne_zero hk0) hp.one_lt
          have hdiv := Nat.div_add_mod k p
          have := ih (k / p) hlt
          have : k / p ≤ p * (k / p) := Nat.le_mul_of_pos_left _ hp.pos
          linarith
    rw [h, Nat.sub_add_cancel hle]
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
  have hn := hleg n
  have h2n := hleg (2 * n)
  have hmul : (p - 1) * (n.centralBinom).factorization p +
      2 * ((p - 1) * (n.factorial).factorization p) =
      (p - 1) * ((2 * n).factorial).factorization p := by
    have := congrArg ((p - 1) * ·) hfac_cb
    linarith
  omega

private lemma digits_sum_block (p r q t : ℕ) (hp : 1 < p) (ht : t < p ^ r) :
    (p.digits (p ^ r * q + t)).sum = (p.digits q).sum + (p.digits t).sum := by
  induction r generalizing t with
  | zero =>
    have ht0 : t = 0 := by simpa using ht
    subst ht0
    simp
  | succ r ih =>
    have hp_pos : 0 < p := by omega
    by_cases hzero : p ^ (r + 1) * q + t = 0
    · have ht0 : t = 0 := by omega
      have hq0 : q = 0 := by
        have hpr : 0 < p ^ (r + 1) := pow_pos hp_pos _
        nlinarith
      subst ht0; subst hq0; simp
    · rw [Nat.digits_def' hp (Nat.pos_of_ne_zero hzero), List.sum_cons]
      have hmod : (p ^ (r + 1) * q + t) % p = t % p := by
        rw [show p ^ (r + 1) * q + t = p * (p ^ r * q) + t by rw [pow_succ]; ring, Nat.mul_add_mod]
      have hdiv : (p ^ (r + 1) * q + t) / p = p ^ r * q + t / p := by
        rw [show p ^ (r + 1) * q + t = p * (p ^ r * q) + t by rw [pow_succ]; ring,
          Nat.mul_add_div hp_pos]
      rw [hmod, hdiv]
      have ht_div : t / p < p ^ r := by
        rw [Nat.div_lt_iff_lt_mul hp_pos]
        simpa [pow_succ] using ht
      rw [ih (t / p) ht_div]
      by_cases ht0 : t = 0
      · subst ht0; simp
      · have htd : (p.digits t).sum = t % p + (p.digits (t / p)).sum := by
          rw [Nat.digits_def' hp (Nat.pos_of_ne_zero ht0), List.sum_cons]
        omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R38.H1 := by
  have hsplit : ∀ p r q t : ℕ, p.Prime → 2 * t < p ^ r →
      ((p ^ r * q + t).centralBinom).factorization p =
        (q.centralBinom).factorization p + (t.centralBinom).factorization p := by
    intro p r q t hp h2t
    have hp1 : 1 < p := hp.one_lt
    have hp_sub : 0 < p - 1 := by omega
    have ht : t < p ^ r := by omega
    have hleg1 := r38_legendre_cb p (p ^ r * q + t) hp
    have hlegq := r38_legendre_cb p q hp
    have hlegt := r38_legendre_cb p t hp
    have hd1 := digits_sum_block p r q t hp1 ht
    have hd2 : (p.digits (2 * (p ^ r * q + t))).sum =
        (p.digits (2 * q)).sum + (p.digits (2 * t)).sum := by
      rw [show 2 * (p ^ r * q + t) = p ^ r * (2 * q) + (2 * t) by ring]
      exact digits_sum_block p r (2 * q) (2 * t) hp1 h2t
    have hmul : (p - 1) * ((p ^ r * q + t).centralBinom).factorization p =
        (p - 1) * ((q.centralBinom).factorization p + (t.centralBinom).factorization p) := by
      rw [Nat.mul_add]
      linarith
    exact Nat.eq_of_mul_eq_mul_left hp_sub hmul
  have hscale : ∀ p r q : ℕ, p.Prime →
      ((p ^ r * q).centralBinom).factorization p = (q.centralBinom).factorization p := by
    intro p r q hp
    have h := hsplit p r q 0 hp (by simpa using pow_pos hp.pos r)
    simpa [Nat.centralBinom_zero] using h
  refine ⟨hsplit, hscale, ?_⟩
  intro k n hkn hall
  have hdesc_ne : n.descFactorial (k + 1) ≠ 0 := by
    have hmul := Nat.factorial_mul_descFactorial (by omega : k + 1 ≤ n)
    intro h0; rw [h0, mul_zero] at hmul; exact Nat.factorial_ne_zero n hmul.symm
  have hcb_ne : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  rw [← Nat.factorization_le_iff_dvd hdesc_ne hcb_ne]
  intro p
  by_cases hp : p ∈ (n.descFactorial (k + 1)).primeFactors
  · have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ n.descFactorial (k + 1) := Nat.dvd_of_mem_primeFactors hp
    rcases hall p hpp hpdvd with ⟨r, h2r, hle⟩ | hle
    · have hdecomp : p ^ r * (n / p ^ r) + n % p ^ r = n := Nat.div_add_mod n (p ^ r)
      have heq := hsplit p r (n / p ^ r) (n % p ^ r) hpp h2r
      rw [hdecomp] at heq
      omega
    · exact hle
  · have h0 : (n.descFactorial (k + 1)).factorization p = 0 := by
      rw [← Nat.support_factorization] at hp
      exact Finsupp.notMem_support_iff.mp hp
    omega
