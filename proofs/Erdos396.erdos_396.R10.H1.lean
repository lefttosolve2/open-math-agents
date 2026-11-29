import OMAReductions.R_Erdos396_erdos_396_R10

/-!
# Proof of `Erdos396.erdos_396.R10.H1`

Proves Erdős's `(2n/3, n]` central-binomial prime-gap exclusion and valuation sufficiency.
-/

-- Step Erdos396.erdos_396.R10.H1: hypothesis H1 of reduction Erdos396.erdos_396.R10
-- Credit: @mjsechrest2

open Nat

private lemma not_dvd_centralBinom_of_range {n p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hpn : p ≤ n) (h2n : 2 * n < 3 * p) : ¬ p ∣ Nat.centralBinom n := by
  have : Fact p.Prime := ⟨hp⟩
  have hcb_pos : 0 < Nat.centralBinom n := Nat.centralBinom_pos n
  have hfac_n_pos : 0 < n ! := Nat.factorial_pos n
  have hmul : Nat.centralBinom n * (n ! * n !) = (2 * n)! := by
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.choose_eq_factorial_div_factorial (by omega)]
    have hdvd : n ! * ((2 * n - n)!) ∣ (2 * n)! := Nat.factorial_mul_factorial_dvd_factorial (by omega)
    have h2 : 2 * n - n = n := by omega
    rw [h2] at hdvd ⊢
    exact Nat.div_mul_cancel hdvd
  have hval_mul : padicValNat p (Nat.centralBinom n) + (padicValNat p (n !) + padicValNat p (n !)) =
      padicValNat p ((2 * n)!) := by
    have h1 := padicValNat.mul (p := p) hcb_pos.ne' (mul_pos hfac_n_pos hfac_n_pos).ne'
    have h2 := padicValNat.mul (p := p) hfac_n_pos.ne' hfac_n_pos.ne'
    rw [hmul] at h1
    omega
  have hp_sq : 2 * n < p ^ 2 := by
    have : 3 * p ≤ p * p := Nat.mul_le_mul_right p hp3
    calc 2 * n < 3 * p := h2n
      _ ≤ p * p := this
      _ = p ^ 2 := by ring
  have hn_lt_p2 : n < p ^ 2 := by omega
  have hn_lt_2p : n < 2 * p := by omega
  have hlog_n : Nat.log p n < 2 := (Nat.log_lt_iff_lt_pow hp.one_lt (by omega)).mpr hn_lt_p2
  have hlog_2n : Nat.log p (2 * n) < 2 := (Nat.log_lt_iff_lt_pow hp.one_lt (by omega)).mpr hp_sq
  have hval_n : padicValNat p (n !) = 1 := by
    rw [padicValNat_factorial (b := 2) hlog_n]
    have hdiv1 : n / p = 1 := by
      rw [Nat.div_eq_sub_div hp.pos hpn, Nat.div_eq_of_lt (by omega)]
    have hdiv2 : n / p ^ 2 = 0 := Nat.div_eq_of_lt hn_lt_p2
    simp [Finset.sum_Ico_succ_top, hdiv1, hdiv2]
  have hval_2n : padicValNat p ((2 * n)!) = 2 := by
    rw [padicValNat_factorial (b := 2) hlog_2n]
    have hdiv1 : (2 * n) / p = 2 := by
      rw [Nat.div_eq_sub_div hp.pos (by omega), Nat.div_eq_sub_div hp.pos (by omega),
          Nat.div_eq_of_lt (by omega)]
    have hdiv2 : (2 * n) / p ^ 2 = 0 := Nat.div_eq_of_lt hp_sq
    simp [Finset.sum_Ico_succ_top, hdiv1, hdiv2]
  have hval_zero : padicValNat p (Nat.centralBinom n) = 0 := by omega
  rw [padicValNat.eq_zero_iff] at hval_zero
  rcases hval_zero with h | h | h
  · exact absurd h hp.ne_one
  · exact absurd h hcb_pos.ne'
  · exact h

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R10.H1 := by
  intro k n hkn
  refine ⟨?_, ?_⟩
  · intro hdvd p hp hp3 h2n hpdvd
    have hcb : p ∣ Nat.centralBinom n := hpdvd.trans hdvd
    by_cases hpn : p ≤ n
    · exact not_dvd_centralBinom_of_range hp hp3 hpn h2n hcb
    · have hlt : n < p := by omega
      have hdesc : ¬ p ∣ Nat.descFactorial n (k + 1) := by
        rw [Nat.descFactorial_eq_prod_range]
        intro h
        obtain ⟨i, hi, hidvd⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff (fun i => n - i)).mp h
        have hpos : 0 < n - i := by
          rw [Finset.mem_range] at hi
          omega
        have hle : n - i ≤ n := Nat.sub_le n i
        have := Nat.le_of_dvd hpos hidvd
        omega
      exact hdesc hpdvd
  · intro hsmall hgap
    have hdesc_pos : 0 < Nat.descFactorial n (k + 1) :=
      Nat.descFactorial_pos.mpr (by omega)
    have hcb_pos : 0 < Nat.centralBinom n := Nat.centralBinom_pos n
    rw [← Nat.factorization_le_iff_dvd hdesc_pos.ne' hcb_pos.ne']
    intro p
    by_cases hp : p.Prime
    · by_cases hcase : p = 2 ∨ 3 * p ≤ 2 * n
      · exact hsmall p hp hcase
      · push Not at hcase
        have hp3 : 3 ≤ p := by
          have := hp.two_le
          omega
        have hndvd := hgap p hp hp3 hcase.2
        rw [Nat.factorization_eq_zero_of_not_dvd hndvd]
        exact Nat.zero_le _
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
