import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R1_H2_R3

-- Reused by lts-wiki: OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R1_H2_R3.H3 states the same proposition as OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3_H2_R3.H2,
-- solved in proofs/Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R1.H2.R3.H2.R3.H2.lean (LTS 7cda6cf). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7cda6cfd8035245d6149bb54f9b72fc3f6f2041f/proofs/Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R1.H2.R3.H2.R3.H2.lean (via LTS Wiki)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R1_H2_R3.H3 := by
  intro p m _hp hnd
  exact Nat.factorization_eq_zero_of_not_dvd hnd
