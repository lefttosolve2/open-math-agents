import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R5
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R5.H2`

Writing `2 * q = p ^ j * (2 * (q / p ^ j)) + 2 * (q % p ^ j)`, if `2 * (q % p ^ j) < p ^ j`
then `(2 * q) / p ^ j = 2 * (q / p ^ j)`, contradicting `2 * (q / p ^ j) < (2 * q) / p ^ j`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R5.H2 := by
  intro p q j hp _ hjump
  by_contra hlt
  have hsmall : 2 * (q % p ^ j) < p ^ j := by omega
  have hpos : 0 < p ^ j := pow_pos hp.pos j
  have h2q : 2 * q = p ^ j * (2 * (q / p ^ j)) + 2 * (q % p ^ j) := by
    calc 2 * q = 2 * (p ^ j * (q / p ^ j) + q % p ^ j) := by rw [Nat.div_add_mod]
      _ = p ^ j * (2 * (q / p ^ j)) + 2 * (q % p ^ j) := by ring
  have hquot : (2 * q) / p ^ j = 2 * (q / p ^ j) := by
    rw [h2q, Nat.mul_add_div hpos, Nat.div_eq_of_lt hsmall, add_zero]
  omega

