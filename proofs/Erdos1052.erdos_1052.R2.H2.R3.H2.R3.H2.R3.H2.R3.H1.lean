import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R3_H2_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H2.R3.H2.R3.H1

Credit: @DPS0340
-/

namespace W15P_R2H2R3H2R3H2R3H2R3H1

theorem sol : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R3_H2_R3.H1 := by
  intro q r hq hr3 h32 hord heq
  set v := (1 + q).factorization 2
  have h1q : 2 ^ v * r = 1 + q := by
    rw [← hord]; exact Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have hv5 : 5 ≤ v := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h32
  have h2v32 : 32 ≤ 2 ^ v := le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) hv5)
  have hq_gt : 7 < q := by
    have : 32 * 3 ≤ 2 ^ v * r := Nat.mul_le_mul h2v32 hr3
    omega
  have h2t : Nat.ModEq 7 (2 ^ 3) 1 := by decide
  have hpow_mod : Nat.ModEq 7 (2 ^ v) (2 ^ (v % 3)) := by
    have hdiv : v = 3 * (v / 3) + v % 3 := (Nat.div_add_mod v 3).symm
    conv_lhs => rw [hdiv, pow_add, pow_mul]
    have h1 : Nat.ModEq 7 ((2 ^ 3) ^ (v / 3)) (1 ^ (v / 3)) := h2t.pow (v / 3)
    simpa [one_pow] using h1.mul_right (2 ^ (v % 3))
  have hprod_mod : Nat.ModEq 7 (1 + q) (2 ^ (v % 3) * r) := by
    rw [← h1q]
    exact hpow_mod.mul_right r
  have hmod1 : (1 + q) % 7 = 1 := by
    change (1 + q) % 7 = (2 ^ (v % 3) * r) % 7 at hprod_mod
    rw [hprod_mod]; exact heq
  have hm_dvd_q : 7 ∣ q := by
    have hq_mod : q % 7 = 0 := by omega
    exact Nat.dvd_of_mod_eq_zero hq_mod
  rcases hq.eq_one_or_self_of_dvd 7 hm_dvd_q with h | h <;> omega

end W15P_R2H2R3H2R3H2R3H2R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R3_H2_R3.H1 :=
  W15P_R2H2R3H2R3H2R3H2R3H1.sol
