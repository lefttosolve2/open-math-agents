import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H1_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H2.R1.H1.R2.H1

Credit: @DPS0340
-/

namespace W14P_R2H2R3H2R3H2R1H1R2H1

theorem sol : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H1_R2.H1 := by
  intro q m t hq hm1 hmq h2t heq
  set v := (1 + q).factorization 2
  set c := ordCompl[2] (1 + q)
  have h1q : 2 ^ v * c = 1 + q := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have hpow_mod : Nat.ModEq m (2 ^ v) (2 ^ (v % t)) := by
    have hdiv : v = t * (v / t) + v % t := (Nat.div_add_mod v t).symm
    conv_lhs => rw [hdiv, pow_add, pow_mul]
    have h1 : Nat.ModEq m ((2 ^ t) ^ (v / t)) (1 ^ (v / t)) := h2t.pow (v / t)
    simpa [one_pow] using h1.mul_right (2 ^ (v % t))
  have hprod_mod : Nat.ModEq m (1 + q) (2 ^ (v % t) * c) := by
    rw [← h1q]
    exact hpow_mod.mul_right c
  have hmod1 : (1 + q) % m = 1 := by
    change (1 + q) % m = (2 ^ (v % t) * c) % m at hprod_mod
    rw [hprod_mod]
    exact heq
  have hm_dvd_q : m ∣ q := by
    have hq_mod : q % m = 0 := by
      have hmod_sub : (1 + q) % m = (1 + q % m) % m := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt hm1]
      have hqlt : q % m < m := Nat.mod_lt q (by omega)
      by_cases hlast : q % m + 1 = m
      · have hzero : (1 + q % m) % m = 0 := by
          rw [show 1 + q % m = m by omega, Nat.mod_self]
        omega
      · have hltm : 1 + q % m < m := by omega
        rw [Nat.mod_eq_of_lt hltm] at hmod_sub
        omega
    exact Nat.dvd_of_mod_eq_zero hq_mod
  rcases hq.eq_one_or_self_of_dvd m hm_dvd_q with rfl | rfl <;> omega

end W14P_R2H2R3H2R3H2R1H1R2H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H1_R2.H1 :=
  W14P_R2H2R3H2R3H2R1H1R2H1.sol
