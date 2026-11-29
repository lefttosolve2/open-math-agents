import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R3_H2_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H1.R3.H2.R3.H1
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R3_H2_R3.H1 := by
  intro q r hq hr h32 hord hmod
  set a := (1 + q).factorization 2
  have hfac : 2 ^ a * r = 1 + q := by
    rw [← hord]
    exact Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have hpow : 2 ^ a % 7 = 2 ^ (a % 3) % 7 := by
    have hdiv : a = 3 * (a / 3) + a % 3 := (Nat.div_add_mod a 3).symm
    conv_lhs => rw [hdiv, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod]
    norm_num
  have h1q : (1 + q) % 7 = 1 := by
    rw [← hfac, Nat.mul_mod, hpow, ← Nat.mul_mod]
    exact hmod
  have h7q : 7 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
  have hq7 : q = 7 := ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hq).mp h7q).symm
  subst hq7
  omega
