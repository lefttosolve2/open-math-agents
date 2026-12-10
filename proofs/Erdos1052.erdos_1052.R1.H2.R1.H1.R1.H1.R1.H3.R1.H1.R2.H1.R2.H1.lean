import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H1_R2

-- Reused by lts-wiki: OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H1_R2.H1 states the same proposition as OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H3_R1_H1_R1.H1,
-- solved in proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R2.H3.R1.H1.R1.H1.lean (LTS 73570b0). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/73570b057754a44e29de713ca5bdbfcbdaf67d80/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R2.H3.R1.H1.R1.H1.lean (via LTS Wiki)

/-! The supremum of the 2-adic valuations up to the cutoff gives a uniform bound. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H1_R2.H1 := by
  refine ⟨(Finset.range (10 ^ 24 + 1)).sup (padicValNat 2), ?_⟩
  intro n _ _ _ _ _ _ _ _ hn
  exact Finset.le_sup (f := padicValNat 2) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
