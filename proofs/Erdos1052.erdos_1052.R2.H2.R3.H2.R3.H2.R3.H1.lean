import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R3
import Mathlib

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R3.H1 := by
  intro q r hq hr3 h32 hord
  have hne : 1 + q ≠ 0 := by positivity
  set v := (1 + q).factorization 2
  have hv5 : 5 ≤ v :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mp (by simpa using h32)
  have hpow : 32 ≤ 2 ^ v := calc
    32 = 2 ^ 5 := by norm_num
    _ ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) hv5
  have hmul : 2 ^ v * r = 1 + q := by
    rw [← hord]
    exact Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have h96 : 96 ≤ 1 + q := by nlinarith
  have hq95 : 95 ≤ q := by omega
  have hq3 : q % 3 ≠ 0 := by
    intro hm3
    have hd3 : 3 ∣ q := Nat.dvd_of_mod_eq_zero hm3
    have heq3 : 3 = q := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd3
    omega
  have hq5 : q % 5 ≠ 0 := by
    intro hm5
    have hd5 : 5 ∣ q := Nat.dvd_of_mod_eq_zero hm5
    have hp5 : Nat.Prime 5 := by decide
    have heq5 : 5 = q := (Nat.prime_dvd_prime_iff_eq hp5 hq).mp hd5
    omega
  refine ⟨hq95, hq3, hq5, ?_⟩
  intro hr_mod
  rcases Nat.even_or_odd v with ⟨m, hm⟩ | hodd
  · exfalso
    have hpow3 : 2 ^ v % 3 = 1 := by
      rw [hm, ← two_mul, pow_mul, Nat.pow_mod]
      norm_num
    have h1q3 : (1 + q) % 3 = 1 := by
      rw [← hmul, Nat.mul_mod, hpow3, hr_mod]
    omega
  · refine ⟨hodd, ?_⟩
    obtain ⟨m, hm⟩ := hodd
    have hpow3 : 2 ^ v % 3 = 2 := by
      rw [hm, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    have h1q3 : (1 + q) % 3 = 2 := by
      rw [← hmul, Nat.mul_mod, hpow3, hr_mod]
    omega
