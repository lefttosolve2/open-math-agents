import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1_H4_R1_H3_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R1.H2.R2.H2.R1.H4.R1.H3.R1.H1.R1.H1.lean (via LTS Wiki)
-- This step has word for word the same statement as step Erdos1052.erdos_1052.R1.H2.R2.H2.R1.H4.R1.H3.R1.H1.R1.H1,
-- and that step has a shorter proof on main. The proof below is that proof, with only the target name changed.

-- Shorter proof:; first-solve credit is preserved.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro n
  constructor
  · intro hn
    exact ⟨hn.2, OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn⟩
  · rintro ⟨hn, h⟩
    refine ⟨?_, hn⟩
    have hs := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn.ne'
    rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_sum_proper_add hn.ne', h] at hs
    omega
