import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R2.H2.R2.H2.R1.H2`
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1.H2 := by
  intro n p j hp _ hjump
  by_contra hlt
  have hlt' : 2 * (n % p ^ j) < p ^ j := by omega
  have hpos : 0 < p ^ j := pow_pos hp.pos j
  have h2n : 2 * n = p ^ j * (2 * (n / p ^ j)) + 2 * (n % p ^ j) := by
    have hdiv := Nat.div_add_mod n (p ^ j)
    linarith
  rw [h2n, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt', Nat.add_zero] at hjump
  exact lt_irrefl _ hjump
