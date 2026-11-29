import OMAReductions.R_Erdos396_erdos_396_R7

/-!
# Proof of `Erdos396.erdos_396.R7.H1` (Legendre's Base-`p` Digit-Sum Criterion)

Proves `(p - 1) * v_p(n!) + (Nat.digits p n).sum = n` by induction on `n`, deduces
`(p - 1) * v_p(C(2n, n)) + s_p(2n) = 2 * s_p(n)`, and derives
`Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n` from the digit-sum bound at primes `p ≤ n`.
-/

open Finset

private lemma digits_sum_succ_add_padicVal (p : ℕ) (hp : p.Prime) :
    ∀ n : ℕ, (Nat.digits p (n + 1)).sum + (p - 1) * padicValNat p (n + 1) =
      (Nat.digits p n).sum + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hp1 : 1 < p := hp.one_lt
    by_cases hmod : n % p + 1 < p
    · -- No carry in base p: p ∤ n + 1
      have hndvd : ¬ p ∣ n + 1 := by
        intro hdvd
        have h0 : (n + 1) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
        have h1 : (n + 1) % p = n % p + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hmod]
        omega
      have hv0 : padicValNat p (n + 1) = 0 := padicValNat.eq_zero_of_not_dvd hndvd
      rw [hv0, mul_zero, add_zero]
      have hdiv : (n + 1) / p = n / p := by
        have h1 : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
        have h2 : n + 1 = p * (n / p) + (n % p + 1) := by omega
        conv_lhs => rw [h2]
        rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hmod, add_zero]
      have hrem : (n + 1) % p = n % p + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hmod]
      by_cases hn0 : n = 0
      · subst hn0
        rw [Nat.digits_zero, Nat.digits_of_lt p 1 (by norm_num) hp1]
        simp
      · rw [Nat.digits_def' hp1 (Nat.succ_pos n), Nat.digits_def' hp1 (Nat.pos_of_ne_zero hn0)]
        simp only [List.sum_cons, hdiv, hrem]
        omega
    · -- Carry in base p: n % p = p - 1, so n + 1 = p * (n / p + 1)
      have hrem_eq : n % p = p - 1 := by
        have := Nat.mod_lt n hp.pos
        omega
      have hmul : n + 1 = p * (n / p + 1) := by
        have := Nat.div_add_mod n p
        have h1 : p * (n / p + 1) = p * (n / p) + p := by ring
        omega
      have hdiv_lt : n / p < n := by
        have hn_pos : 0 < n := by
          by_contra h0
          have hnz : n = 0 := by omega
          rw [hnz, Nat.zero_mod] at hrem_eq
          have := hp.two_le
          omega
        exact Nat.div_lt_self hn_pos hp1
      have hv : padicValNat p (n + 1) = 1 + padicValNat p (n / p + 1) := by
        rw [hmul, padicValNat.mul hp.ne_zero (Nat.succ_ne_zero _), padicValNat.self hp1]
      have hdig_succ : (Nat.digits p (n + 1)).sum = (Nat.digits p (n / p + 1)).sum := by
        rw [Nat.digits_def' hp1 (Nat.succ_pos n)]
        change ((n + 1) % p :: Nat.digits p ((n + 1) / p)).sum = (Nat.digits p (n / p + 1)).sum
        rw [hmul, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp.pos]
        simp
      have hdig_n : (Nat.digits p n).sum = (p - 1) + (Nat.digits p (n / p)).sum := by
        have hn_pos : 0 < n := by
          by_contra h0
          have hnz : n = 0 := by omega
          rw [hnz, Nat.zero_mod] at hrem_eq
          have := hp.two_le
          omega
        rw [Nat.digits_def' hp1 hn_pos, hrem_eq]
        simp
      have hih := ih (n / p) hdiv_lt
      rw [hdig_succ, hv, hdig_n]
      linarith

private lemma legendre_digit_sum (p : ℕ) (hp : p.Prime) :
    ∀ n : ℕ, (p - 1) * (Nat.factorial n).factorization p + (Nat.digits p n).sum = n := by
  have : Fact p.Prime := ⟨hp⟩
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m),
      Finsupp.add_apply, Nat.factorization_def (m + 1) hp]
    have hstep := digits_sum_succ_add_padicVal p hp m
    linarith

private lemma centralBinom_digit_sum (p n : ℕ) (hp : p.Prime) :
    (p - 1) * (Nat.centralBinom n).factorization p + (Nat.digits p (2 * n)).sum =
      2 * (Nat.digits p n).sum := by
  have hcb : Nat.centralBinom n * (Nat.factorial n * Nat.factorial n) = Nat.factorial (2 * n) := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    have hsub : 2 * n - n = n := by omega
    rw [hsub] at h
    linarith
  have hfac := congrArg (fun m => m.factorization p) hcb
  rw [Nat.factorization_mul (Nat.ne_of_gt (Nat.centralBinom_pos n))
        (mul_ne_zero (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)),
      Nat.factorization_mul (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n),
      Finsupp.add_apply, Finsupp.add_apply] at hfac
  have h1 := legendre_digit_sum p hp n
  have h2 := legendre_digit_sum p hp (2 * n)
  have hmul : (p - 1) * (Nat.centralBinom n).factorization p +
      2 * ((p - 1) * (Nat.factorial n).factorization p) =
      (p - 1) * (Nat.factorial (2 * n)).factorization p := by
    have := congrArg ((p - 1) * ·) hfac
    linarith
  linarith

private lemma descFactorial_eq_prod_range (n m : ℕ) :
    Nat.descFactorial n m = ∏ i ∈ Finset.range m, (n - i) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih, mul_comm]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R7.H1 := by
  intro k n hkn hdig
  have hne_desc : Nat.descFactorial n (k + 1) ≠ 0 := by
    rw [descFactorial_eq_prod_range]
    exact Finset.prod_ne_zero_iff.mpr fun i hi => by
      have := Finset.mem_range.mp hi
      omega
  have hne_cb : Nat.centralBinom n ≠ 0 := Nat.ne_of_gt (Nat.centralBinom_pos n)
  rw [← Nat.factorization_le_iff_dvd hne_desc hne_cb]
  intro p
  by_cases hp : p.Prime
  · have hfac_desc : (Nat.descFactorial n (k + 1)).factorization p =
        ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) := by
      rw [descFactorial_eq_prod_range,
        Nat.factorization_prod (fun i hi => by have := Finset.mem_range.mp hi; omega),
        Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun i _ => Nat.factorization_def (n - i) hp
    rw [hfac_desc]
    by_cases hpn : p ≤ n
    · have h1 := hdig p hp hpn
      have h2 := centralBinom_digit_sum p n hp
      have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
      have hmul_le : (p - 1) * (∑ i ∈ Finset.range (k + 1), padicValNat p (n - i)) ≤
          (p - 1) * (Nat.centralBinom n).factorization p := by omega
      exact Nat.le_of_mul_le_mul_left hmul_le (by omega)
    · have hzero : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      rw [hzero]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _
