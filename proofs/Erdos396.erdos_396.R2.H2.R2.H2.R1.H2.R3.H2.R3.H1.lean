import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R3
import Mathlib

/-!
# Step Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R3.H2.R3.H1

`2 * (n / p ^ j) ≤ (2 * n) / p ^ j` for `0 < p`: multiply out by `p ^ j` and use
`(n / p ^ j) * p ^ j ≤ n`.
-/

-- Proof copied from the merged sibling proof
-- proofs/Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R2.H3.R3.H1.lean (Mikko Nyman), which proves the
-- same statement word for word.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R3.H1 := by
  intro n p j hp
  have hpj : 0 < p ^ j := pow_pos hp j
  rw [Nat.le_div_iff_mul_le hpj]
  have hmul : (n / p ^ j) * p ^ j ≤ n := Nat.div_mul_le_self n (p ^ j)
  nlinarith
