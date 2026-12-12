import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R2.H2.lean (via LTS Wiki)
-- This step has word for word the same statement as step Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R2.H2,
-- and that step has a shorter proof on main. The proof below is that proof, with only the target name changed.

/-! Previous proof credited @harrisonsmoove; shortened by @P46V using Codex.
Nat.add_div identifies each carry with the correction to the quotient. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2.H2 := by
  intro p n hp
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro j _
  simp [two_mul, Nat.add_div (pow_pos hp.pos j)]
