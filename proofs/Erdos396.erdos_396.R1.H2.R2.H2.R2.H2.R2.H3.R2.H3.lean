import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R2
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R2.H3.R2.H3
-- Credit: @BobAlex1234

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R2.H3 := by
  intro n p L hp hn hdivL j hj
  have hmem := Finset.mem_Icc.mp hj
  have hdiv : p ^ j ∣ n + 1 := dvd_trans (Nat.pow_dvd_pow p hmem.2) hdivL
  have hq0 : 0 < p ^ j := Nat.pow_pos (Nat.Prime.pos hp)
  set qv := (n + 1) / p ^ j
  have hmul : n + 1 = p ^ j * qv := (Nat.mul_div_cancel' hdiv).symm
  have hq1 : 1 ≤ qv := by
    have : p ^ j ≤ n + 1 := Nat.le_of_dvd (by omega) hdiv
    have : 0 < qv := Nat.div_pos this hq0
    omega
  have hnrep : n = (p ^ j - 1) + p ^ j * (qv - 1) := by
    omega
  have hlt : p ^ j - 1 < p ^ j := by omega
  have hmod : n % p ^ j = p ^ j - 1 := by
    rw [hnrep, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [hmod]
  omega

