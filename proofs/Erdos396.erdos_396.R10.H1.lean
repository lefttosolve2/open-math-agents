import OMAReductions.R_Erdos396_erdos_396_R10

/-!
# Proof of `Erdos396.erdos_396.R10.H1` (Erdős's `(2n/3, n]` Prime-Gap Exclusion)

Proves that no odd prime `p` with `2 * n < 3 * p` can divide `Nat.descFactorial n (k + 1)`
whenever `Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n`, and deduces sufficiency of checking
`p = 2 ∨ 3 * p ≤ 2 * n` plus the exclusion.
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
      have hq1 : 1 ≤ q := by
        by_contra h0
        have : q = 0 := by omega
        rw [this, mul_zero] at hq
        omega
      have hdiv2 : m / p = q - 1 := by
        have hm_eq : m = p * (q - 1) + (p - 1) := by
          have hp1 : 1 ≤ p := hp.one_lt.le
          have hmul : p * (q - 1) + p = p * q := by
            calc p * (q - 1) + p = p * (q - 1 + 1) := by ring
              _ = p * q := by rw [Nat.sub_add_cancel hq1]
          omega
        rw [hm_eq, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by have := hp.one_lt; omega), add_zero]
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

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R10.H1 := by
  intro k n hkn
  constructor
  · intro hdvd p hp hp3 h2n3p hpdesc
    by_cases hpn : n < p
    · -- Every factor n - i satisfies 0 < n - i ≤ n < p, so p cannot divide the product
      rw [descFactorial_eq_prod_range] at hpdesc
      obtain ⟨i, hi_mem, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpdesc
      have hi_lt : i < k + 1 := Finset.mem_range.mp hi_mem
      have hpos : 0 < n - i := by omega
      have hle := Nat.le_of_dvd hpos hpi
      omega
    · -- p ≤ n and 2 * n < 3 * p and 3 ≤ p -> 2 * n < p^2, n/p = 1, (2*n)/p = 2 -> v_p(C(2n, n)) = 0
      have hple : p ≤ n := by omega
      have h2n_lt_sq : 2 * n < p ^ 2 := by nlinarith
      have hn_lt_sq : n < p ^ 2 := by omega
      have hn_div : n / p = 1 := by
        have h1 : n = p * 1 + (n - p) := by omega
        have hlt : n - p < p := by omega
        conv_lhs => rw [h1]
        rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hlt, add_zero]
      have h2n_div : (2 * n) / p = 2 := by
        have h1 : 2 * n = p * 2 + (2 * n - 2 * p) := by omega
        have hlt : 2 * n - 2 * p < p := by omega
        conv_lhs => rw [h1]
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
        rw [factorial_factorization_lt_sq hp h2n_lt_sq, factorial_factorization_lt_sq hp hn_lt_sq, hn_div, h2n_div] at h1
        omega
      have hpcb : p ∣ Nat.centralBinom n := dvd_trans hpdesc hdvd
      have hge1 : 1 ≤ (Nat.centralBinom n).factorization p := (hp.dvd_iff_one_le_factorization hcb_ne).1 hpcb
      omega
  · intro hsmall hgap
    have hdesc_ne : Nat.descFactorial n (k + 1) ≠ 0 := by
      rw [descFactorial_eq_prod_range]
      exact Finset.prod_ne_zero_iff.mpr fun i hi => by
        have := Finset.mem_range.mp hi
        omega
    have hcb_ne : Nat.centralBinom n ≠ 0 := (Nat.centralBinom_pos n).ne'
    rw [← Nat.factorization_le_iff_dvd hdesc_ne hcb_ne]
    intro p
    by_cases hp : p.Prime
    · by_cases hcase : p = 2 ∨ 3 * p ≤ 2 * n
      · exact hsmall p hp hcase
      · have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have h2n3p : 2 * n < 3 * p := by omega
        have hnd := hgap p hp hp3 h2n3p
        rw [Nat.factorization_eq_zero_of_not_dvd hnd]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
