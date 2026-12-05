import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3

-- Reused by lts-wiki: OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3.H3 states the same proposition as OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2.H1,
-- solved in proofs/Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R1.H1.R2.H1.lean (LTS 28348e9). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/28348e95085fb6f74284d8fc2461edd5719d911c/proofs/Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R1.H1.R2.H1.lean (via LTS Wiki)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3.H1 := by
  intro n p i _ _ h
  subst h
  exact Nat.dvd_sub_mod n
