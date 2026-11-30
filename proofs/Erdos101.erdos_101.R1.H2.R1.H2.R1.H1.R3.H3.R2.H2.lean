import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R2

/-!
# Solution to `Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3.H3.R2.H2`

Hypothesis `H2` of this reduction asks for a proof that multiplication of
natural numbers is commutative: for all `a b : ℕ`, `a * b = b * a`.

This is exactly `Nat.mul_comm` from Lean core.
-/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R2.H2 :=
  fun a b => Nat.mul_comm a b
