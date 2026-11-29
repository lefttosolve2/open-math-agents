import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4_H2_R2_H2_R2

-- Step Erdos396.erdos_396.R4.H2.R4.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R4.H2.R4.H2.R2.H2.R2
-- Credit: @josusanmartin
-- Kummer gives (p - 1) times the valuation of the central binomial as 2 s(n) - s(2n), and log_p m / u is at most that valuation since m is below p to the (v + 1) u.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R2_H2_R2.H1 := by
  intro n m p u hp hm hu hlt
  have : Fact p.Prime := ⟨hp⟩
  have hfv : n.centralBinom.factorization p = padicValNat p n.centralBinom := Nat.factorization_def _ hp
  rw [hfv] at hlt
  have hlog : Nat.log p m < (padicValNat p n.centralBinom + 1) * u := Nat.log_lt_of_lt_pow (by omega) hlt
  have hL : Nat.log p m / u ≤ padicValNat p n.centralBinom := by
    have := (Nat.div_lt_iff_lt_mul hu).mpr hlog
    omega
  have hprod : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at h
    exact h
  have hV : padicValNat p n.centralBinom + padicValNat p n.factorial + padicValNat p n.factorial
      = padicValNat p (2 * n).factorial := by
    rw [← hprod, padicValNat.mul (Nat.mul_ne_zero (Nat.centralBinom_ne_zero _) (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
      padicValNat.mul (Nat.centralBinom_ne_zero _) (Nat.factorial_ne_zero _)]
  have h1 := sub_one_mul_padicValNat_factorial (p := p) (2 * n)
  have h2 := sub_one_mul_padicValNat_factorial (p := p) n
  have s1 := Nat.digit_sum_le p n
  have s2 := Nat.digit_sum_le p (2 * n)
  have hmul : (p - 1) * padicValNat p (2 * n).factorial = (p - 1) * padicValNat p n.centralBinom
      + 2 * ((p - 1) * padicValNat p n.factorial) := by rw [← hV]; ring
  have hle := Nat.mul_le_mul_left (p - 1) hL
  omega
