import OMAReductions.R_Erdos396_erdos_396_R8

/-!
# Proof of `Erdos396.erdos_396.R8.H1` (Quadratic-Smoothness Large-Prime Obstruction)

Proves both:
1. If `k < n` and `Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n`, then no prime `p` with
   `2 * k < p` and `2 * n < p ^ 2` can divide `Nat.descFactorial n (k + 1)`.
2. Checking prime-power valuations for primes `p ≤ 2 * k ∨ p ^ 2 ≤ 2 * n` together with
   non-divisibility by primes `p > max(2 * k, √(2 * n))` suffices for divisibility.
-/

open Finset

private lemma factorial_factorization_lt_sq {p m : ℕ} (hp : p.Prime) (hm : m < p ^ 2) :
    m.factorial.factorization p = m / p := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_lt : m < p ^ 2 := by omega
    have ih' := ih hm_lt
    have hm1_ne : m + 1 ≠ 0 := by omega
    have hmf_ne : m.factorial ≠ 0 := Nat.factorial_ne_zero m
    rw [Nat.factorial_succ, Nat.factorization_mul hm1_ne hmf_ne, Finsupp.add_apply, ih']
    by_cases hdvd : p ∣ m + 1
    · have hnot_sq : ¬ p ^ 2 ∣ m + 1 := by
        intro hsq
        have hle := Nat.le_of_dvd (by omega) hsq
        omega
      have hfac1 : (m + 1).factorization p = 1 := by
        have hge1 : 1 ≤ (m + 1).factorization p := (hp.dvd_iff_one_le_factorization hm1_ne).1 hdvd
        have hlt2 : ¬ 2 ≤ (m + 1).factorization p := by
          intro h2
          exact hnot_sq ((hp.pow_dvd_iff_le_factorization hm1_ne).2 h2)
        omega
      obtain ⟨q, hq⟩ := hdvd
      have hdiv1 : (m + 1) / p = q := by
        rw [hq, Nat.mul_div_cancel_left q hp.pos]
      have hdiv2 : m / p = q - 1 := by
        have hq1 : 1 ≤ q := by
          by_contra h0
          have : q = 0 := by omega
          rw [this, mul_zero] at hq
          omega
        have hm_eq : m = p * (q - 1) + (p - 1) := by
          have hp1 : 1 ≤ p := hp.one_lt.le
          have hmul : p * (q - 1) + p = p * q := by
            calc p * (q - 1) + p = p * (q - 1 + 1) := by ring
              _ = p * q := by rw [Nat.sub_add_cancel hq1]
          omega
        rw [hm_eq, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by have := hp.one_lt; omega), add_zero]
      have hq1 : 1 ≤ q := by
        by_contra h0
        have : q = 0 := by omega
        rw [this, mul_zero] at hq
        omega
      omega
    · have hfac0 : (m + 1).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hdvd
      have hmod_lt : m % p + 1 < p := by
        have hlt : m % p < p := Nat.mod_lt m hp.pos
        by_contra hge
        have heq : m % p = p - 1 := by omega
        have hdiv_mod := Nat.div_add_mod m p
        have hd : p ∣ m + 1 := ⟨m / p + 1, by
          have hp1 : 1 ≤ p := hp.one_lt.le
          have : p * (m / p) + (p - 1) = m := by rw [← heq]; exact hdiv_mod
          have : p * (m / p + 1) = p * (m / p) + p := by ring
          omega⟩
        exact hdvd hd
      have hdiv_eq : (m + 1) / p = m / p := by
        have hdiv_mod := Nat.div_add_mod m p
        have hm1_eq : m + 1 = p * (m / p) + (m % p + 1) := by omega
        rw [hm1_eq, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hmod_lt, add_zero]
      omega

private lemma descFactorial_eq_prod_range (n m : ℕ) :
    Nat.descFactorial n m = ∏ i ∈ Finset.range m, (n - i) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih, mul_comm]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R8.H1 := by
  intro k n hkn
  constructor
  · intro hdvd p hp h2kp hpdesc
    by_contra hnotle
    have h2n_lt : 2 * n < p ^ 2 := by omega
    have hn_lt : n < p ^ 2 := by omega
    rw [descFactorial_eq_prod_range] at hpdesc
    obtain ⟨i, hi_mem, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpdesc
    have hi_le : i ≤ k := by
      have := Finset.mem_range.mp hi_mem
      omega
    have h2i_lt : 2 * i < p := by omega
    have hn_mod : n % p = i := by
      obtain ⟨q, hq⟩ := hpi
      have hn_eq : n = p * q + i := by omega
      rw [hn_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have h2n_div : (2 * n) / p = 2 * (n / p) := by
      have hdm := Nat.div_add_mod n p
      have h2eq : 2 * n = p * (2 * (n / p)) + 2 * (n % p) := by linarith
      have hlt : 2 * (n % p) < p := by omega
      conv_lhs => rw [h2eq]
      rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hlt, add_zero]
    have hcb_eq : Nat.centralBinom n * (n.factorial * n.factorial) = (2 * n).factorial := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
      have hsub : 2 * n - n = n := by omega
      rw [hsub] at h
      linarith
    have hcb_ne : Nat.centralBinom n ≠ 0 := (Nat.centralBinom_pos n).ne'
    have hfac_ne : n.factorial * n.factorial ≠ 0 := mul_ne_zero (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)
    have hvp_cb : (Nat.centralBinom n).factorization p = 0 := by
      have h1 := congrArg (fun m => m.factorization p) hcb_eq
      rw [Nat.factorization_mul hcb_ne hfac_ne, Nat.factorization_mul (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n),
        Finsupp.add_apply, Finsupp.add_apply] at h1
      rw [factorial_factorization_lt_sq hp h2n_lt, factorial_factorization_lt_sq hp hn_lt, h2n_div] at h1
      omega
    have hpcb : p ∣ Nat.centralBinom n :=
      dvd_trans (by rw [descFactorial_eq_prod_range]; exact Finset.dvd_prod_of_mem _ hi_mem |> dvd_trans hpi) hdvd
    have hge1 : 1 ≤ (Nat.centralBinom n).factorization p := (hp.dvd_iff_one_le_factorization hcb_ne).1 hpcb
    omega
  · intro hsmall hbig
    have hdesc_ne : Nat.descFactorial n (k + 1) ≠ 0 := by
      rw [descFactorial_eq_prod_range]
      exact Finset.prod_ne_zero_iff.mpr fun i hi => by
        have := Finset.mem_range.mp hi
        omega
    have hcb_ne : Nat.centralBinom n ≠ 0 := (Nat.centralBinom_pos n).ne'
    rw [← Nat.factorization_le_iff_dvd hdesc_ne hcb_ne]
    intro p
    by_cases hp : p.Prime
    · by_cases hcase : p ≤ 2 * k ∨ p ^ 2 ≤ 2 * n
      · exact hsmall p hp hcase
      · have h2kp : 2 * k < p := by omega
        have h2np : 2 * n < p ^ 2 := by omega
        have hnd := hbig p hp h2kp h2np
        rw [Nat.factorization_eq_zero_of_not_dvd hnd]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
