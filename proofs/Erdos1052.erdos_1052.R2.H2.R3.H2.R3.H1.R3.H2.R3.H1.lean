import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R3_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H1.R3.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H1.R3.H2.R3
-- Credit: @dogaozden

namespace ODStep_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R3_H2_R3_H1

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R3_H2_R3.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R3_H2_R3.H1
  intro q r hq hr h32 hrr h
  set a := (1 + q).factorization 2 with ha
  have hsplit : 2 ^ a * ordCompl[2] (1 + q) = 1 + q := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have hodd : ¬ 2 ∣ ordCompl[2] (1 + q) := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  rw [hrr] at hsplit hodd
  have hpow : 2 ^ a = 2 ^ (a % 3) * 8 ^ (a / 3) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_add, Nat.mod_add_div]
  have hBm : 8 ^ (a / 3) % 7 = 1 := by rw [Nat.pow_mod]; norm_num
  have hqm : (1 + q) % 7 = 1 := by
    rw [← hsplit, hpow, show 2 ^ (a % 3) * 8 ^ (a / 3) * r = (2 ^ (a % 3) * r) * 8 ^ (a / 3) by ring,
      Nat.mul_mod, hBm, mul_one, Nat.mod_mod]
    exact h
  have hq0 : q % 7 = 0 := by omega
  have hqe : 7 = q := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp (Nat.dvd_of_mod_eq_zero hq0)
  subst hqe
  have hrd : r ∣ 8 := Dvd.intro_left _ hsplit
  have hrle : r ≤ 8 := Nat.le_of_dvd (by norm_num) hrd
  interval_cases r <;> first | omega | (norm_num at hrd) | (exact absurd hrd (by decide))

end ODStep_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R3_H2_R3_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R3_H2_R3.H1 := ODStep_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R3_H2_R3_H1.leaf
