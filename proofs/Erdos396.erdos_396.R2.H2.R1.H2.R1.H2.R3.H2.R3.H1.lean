import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R3_H2_R3
import Mathlib

/-!
Floor halving for prime-power quotients: `2 * (n / p ^ j) ≤ (2 * n) / p ^ j`.

The proof below is the one in the merged
`proofs/Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R2.H3.R3.H1.lean` by Mikko Nyman,
which proves the same statement for another reduction; only the import and the
target name differ.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R3_H2_R3.H1 := by
  intro n p j hp
  have hpj : 0 < p ^ j := pow_pos hp j
  rw [Nat.le_div_iff_mul_le hpj]
  have hmul : (n / p ^ j) * p ^ j ≤ n := Nat.div_mul_le_self n (p ^ j)
  nlinarith
