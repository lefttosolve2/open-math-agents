import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1_H2_R1_H2_R1

-- Credit: @Oceanswave
/-! Proves `PerfectNumbers.odd_perfect_number_conjecture.R1.H1.R1.H2.R1.H2.R1.H1`: establishes
Euler's structure theorem for odd perfect numbers using the multiplicativity of `σ 1`, deduces
a unique special prime `p ≡ 1 (mod 4)` with `n.factorization p ≡ 1 (mod 4)` and all other prime
exponents even, proves `Even (n.factorization 3)` and `2 ≤ n.factorization 3` from `Nat.minFac n = 3`,
and concludes `n % 36 = 9`. -/

private lemma pow_mod_two_eq_one {q : ℕ} (hq : q % 2 = 1) (k : ℕ) : q ^ k % 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih, hq]

private lemma pow_mod_four_eq_one {q : ℕ} (hq : q % 4 = 1) (k : ℕ) : q ^ k % 4 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih, hq]

private lemma pow_two_mul_mod_four_eq_one {q : ℕ} (hq : q % 2 = 1) (m : ℕ) :
    q ^ (2 * m) % 4 = 1 := by
  have hsq : q ^ 2 % 4 = 1 := by
    have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
    rw [pow_two, Nat.mul_mod]
    rcases hq4 with h1 | h3
    · rw [h1]
    · rw [h3]
  rw [pow_mul]
  exact pow_mod_four_eq_one hsq m

private lemma geom_sum_mod_two {q : ℕ} (hq : q % 2 = 1) (e : ℕ) :
    (∑ i ∈ Finset.range (e + 1), q ^ i) % 2 = (e + 1) % 2 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, pow_mod_two_eq_one hq]
    omega

private lemma geom_sum_mod_four_of_one {q : ℕ} (hq : q % 4 = 1) (e : ℕ) :
    (∑ i ∈ Finset.range (e + 1), q ^ i) % 4 = (e + 1) % 4 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, pow_mod_four_eq_one hq]
    omega

private lemma four_dvd_geom_sum_of_three_odd {q : ℕ} (hq : q % 4 = 3) (m : ℕ) :
    4 ∣ ∑ i ∈ Finset.range (2 * m + 1 + 1), q ^ i := by
  induction m with
  | zero =>
    simp only [Nat.mul_zero, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, pow_zero, pow_one, zero_add]
    omega
  | succ m ih =>
    have hstep : 2 * (m + 1) + 1 + 1 = (2 * m + 1 + 1) + 2 := by omega
    rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    refine dvd_add ih ?_
    have hfac : q ^ (2 * m + 1 + 1) + q ^ (2 * m + 1 + 1 + 1) =
        q ^ (2 * m + 1 + 1) * (1 + q) := by
      rw [pow_succ]
      ring
    rw [hfac]
    exact dvd_mul_of_dvd_right (by omega : 4 ∣ 1 + q) _

theorem OMA.solution :
    OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h2 n hperf hodd hcard hmin3
  have hn_pos : 0 < n := hperf.2
  have hn0 : n ≠ 0 := hn_pos.ne'
  have hsigma : ∑ d ∈ n.divisors, d = 2 * n :=
    (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hperf
  let S : ℕ → ℕ := fun q => ∑ i ∈ Finset.range (n.factorization q + 1), q ^ i
  have hprod : ∏ q ∈ n.primeFactors, S q = 2 * n := by
    have h1 := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (k := 1) hn0
    rw [ArithmeticFunction.sigma_one_apply, hsigma] at h1
    have h2' : ∏ q ∈ n.primeFactors, ∑ i ∈ Finset.range (n.factorization q + 1), q ^ (i * 1) =
        ∏ q ∈ n.primeFactors, S q := by
      refine Finset.prod_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => ?_
      rw [mul_one]
    rw [h2'] at h1
    exact h1.symm
  have hn_mod2 : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hnot4 : ¬ 4 ∣ 2 * n := by omega
  have hq_odd : ∀ q ∈ n.primeFactors, q % 2 = 1 := by
    intro q hq
    have hdvd : q ∣ n := (Nat.mem_primeFactors.mp hq).2.1
    by_contra hne
    have h2q : 2 ∣ q := by omega
    have h2n : 2 ∣ n := h2q.trans hdvd
    omega
  have hex_even : ∃ p ∈ n.primeFactors, 2 ∣ S p := by
    by_contra hall
    have hprod_odd : (∏ q ∈ n.primeFactors, S q) % 2 = 1 := by
      refine Finset.prod_induction S (fun x => x % 2 = 1)
        (fun a b ha hb => by rw [Nat.mul_mod, ha, hb]) (by decide) ?_
      intro q hq
      have hnd : ¬ 2 ∣ S q := fun h => hall ⟨q, hq, h⟩
      omega
    rw [hprod] at hprod_odd
    omega
  obtain ⟨p, hp_mem, hp_even⟩ := hex_even
  have hother_odd : ∀ q ∈ n.primeFactors, q ≠ p → ¬ 2 ∣ S q := by
    intro q hq hqp h2q
    have hq_er : q ∈ n.primeFactors.erase p := Finset.mem_erase.mpr ⟨hqp, hq⟩
    have hsplit : ∏ r ∈ n.primeFactors, S r =
        S p * (S q * ∏ r ∈ (n.primeFactors.erase p).erase q, S r) := by
      rw [← Finset.mul_prod_erase n.primeFactors S hp_mem,
        ← Finset.mul_prod_erase (n.primeFactors.erase p) S hq_er]
    have h4dvd : 4 ∣ ∏ r ∈ n.primeFactors, S r := by
      rw [hsplit, ← mul_assoc]
      exact dvd_mul_of_dvd_left (mul_dvd_mul hp_even h2q) _
    rw [hprod] at h4dvd
    exact hnot4 h4dvd
  have hothers_even : ∀ q ∈ n.primeFactors, q ≠ p → Even (n.factorization q) := by
    intro q hq hqp
    have hnd := hother_odd q hq hqp
    have hmod := geom_sum_mod_two (hq_odd q hq) (n.factorization q)
    change (S q) % 2 = (n.factorization q + 1) % 2 at hmod
    exact ⟨n.factorization q / 2, by omega⟩
  have hp_odd_exp : n.factorization p % 2 = 1 := by
    have hmod := geom_sum_mod_two (hq_odd p hp_mem) (n.factorization p)
    change (S p) % 2 = (n.factorization p + 1) % 2 at hmod
    omega
  have hp_not4 : ¬ 4 ∣ S p := by
    intro h4p
    have hSp_dvd : S p ∣ 2 * n := by
      rw [← hprod]
      exact Finset.dvd_prod_of_mem S hp_mem
    exact hnot4 (h4p.trans hSp_dvd)
  have hp_mod4 : p % 4 = 1 := by
    have hp2 : p % 2 = 1 := hq_odd p hp_mem
    by_contra hne1
    have hp3 : p % 4 = 3 := by omega
    have h4p : 4 ∣ S p := by
      have hexp : n.factorization p = 2 * (n.factorization p / 2) + 1 := by omega
      change 4 ∣ ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i
      rw [hexp]
      exact four_dvd_geom_sum_of_three_odd hp3 (n.factorization p / 2)
    exact hp_not4 h4p
  have hpe_mod4 : n.factorization p % 4 = 1 := by
    have hmod := geom_sum_mod_four_of_one hp_mod4 (n.factorization p)
    change (S p) % 4 = (n.factorization p + 1) % 4 at hmod
    omega
  have h3_dvd : 3 ∣ n := by
    rw [← hmin3]
    exact Nat.minFac_dvd n
  have h3_mem : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3_dvd, hn0⟩
  have h3_ne_p : 3 ≠ p := by omega
  have h3_even : Even (n.factorization 3) := hothers_even 3 h3_mem h3_ne_p
  have h3_ne0 : n.factorization 3 ≠ 0 := by
    have hsupp : 3 ∈ n.factorization.support := by
      rw [Nat.support_factorization]
      exact h3_mem
    exact Finsupp.mem_support_iff.mp hsupp
  have h3_ge2 : 2 ≤ n.factorization 3 := by
    rcases h3_even with ⟨k, hk⟩
    omega
  have h9_dvd : 9 ∣ n := by
    have h9_pow : 9 ∣ 3 ^ (n.factorization 3) := by
      have hsq : 3 ^ 2 ∣ 3 ^ (n.factorization 3) := Nat.pow_dvd_pow 3 h3_ge2
      exact hsq
    exact h9_pow.trans (Nat.ordProj_dvd n 3)
  have hn_mod4 : n % 4 = 1 := by
    rw [Nat.prod_primeFactors_pow_factorization hn0]
    refine Finset.prod_induction (fun q => q ^ (n.factorization q)) (fun x => x % 4 = 1)
      (fun a b ha hb => by rw [Nat.mul_mod, ha, hb]) (by decide) ?_
    intro q hq
    by_cases hqp : q = p
    · rw [hqp]
      exact pow_mod_four_eq_one hp_mod4 (n.factorization p)
    · rcases hothers_even q hq hqp with ⟨m, hm⟩
      rw [show n.factorization q = 2 * m by omega]
      exact pow_two_mul_mod_four_eq_one (hq_odd q hq) m
  have hn_mod36 : n % 36 = 9 := by
    rcases h9_dvd with ⟨k, hk⟩
    omega
  exact h2 n hn_pos hsigma hn_mod36 hcard hmin3 h3_even h3_ge2
    ⟨p, hp_mem, hp_mod4, hpe_mod4, hothers_even⟩
