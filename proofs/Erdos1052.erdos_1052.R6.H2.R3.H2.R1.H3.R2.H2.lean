import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H3_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R6.H2.R3.H2.R1.H3.R1.H2.lean (via LTS Wiki)
-- This step has word for word the same statement as step Erdos1052.erdos_1052.R6.H2.R3.H2.R1.H3.R1.H2,
-- and that step has a shorter proof on main. The proof below is that proof, with only the target name changed.

/-! The odd-prime count follows from the two-adic structure theorem in the parent chain. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H3_R2.H2 := by
  intro n hn
  simpa only [Nat.factorization_def n Nat.prime_two] using
    (OMA.R_Erdos1052_erdos_1052_R6_H2_R3.upc_two_structure hn).2.2
