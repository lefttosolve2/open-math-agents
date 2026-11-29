import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R1_H2_R3
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R1.H2.R1.H2.R3.H1

Credit: @DPS0340
-/

namespace W17P_Erdos396_R3H2R3H2R2H3R1H2R1H2R3H1

private lemma carry_indicator (p n j : ℕ) (hp : 0 < p) :
    (2 * n) / p ^ j - 2 * (n / p ^ j) = if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0 := by
  have hpos : 0 < p ^ j := pow_pos hp j
  set d := p ^ j
  have hdiv : n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
  have h2n : 2 * n = d * (2 * (n / d)) + 2 * (n % d) := by
    conv_lhs => rw [hdiv]
    ring
  have hq : (2 * n) / d = 2 * (n / d) + (2 * (n % d)) / d := by
    rw [h2n, Nat.mul_add_div hpos]
  have hlt : n % d < d := Nat.mod_lt n hpos
  rw [hq]
  split_ifs with h
  · have : (2 * (n % d)) / d = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    omega
  · have : (2 * (n % d)) / d = 0 := Nat.div_eq_of_lt (by omega)
    omega

theorem sol : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R1_H2_R3.H1 :=
  carry_indicator

end W17P_Erdos396_R3H2R3H2R2H3R1H2R1H2R3H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R1_H2_R3.H1 :=
  W17P_Erdos396_R3H2R3H2R2H3R1H2R1H2R3H1.sol
