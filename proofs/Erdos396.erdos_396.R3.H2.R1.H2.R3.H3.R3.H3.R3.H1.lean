import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R3_H3_R3
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R3_H3_R3.H1 states the same proposition as OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R2_H3_R3.H1,
-- solved in proofs/Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R2.H3.R3.H1.lean (LTS cbca755). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cbca7557de8ea4239ee3de83b0393f888fadec57/proofs/Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R2.H3.R3.H1.lean (via LTS Wiki)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R3_H3_R3.H1 := by
  intro k t p hp ht hpk
  have h1 : p ∣ (k + 1).factorial := hp.dvd_factorial.mpr hpk
  have h2 : p ^ (k + 1) ∣ (k + 1).factorial ^ (k + 1) := pow_dvd_pow_of_dvd h1 _
  exact Dvd.dvd.mul_left h2 t
