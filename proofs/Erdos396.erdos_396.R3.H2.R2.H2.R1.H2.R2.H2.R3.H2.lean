import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R2.H2.R2.H2.lean (via LTS Wiki)
-- This step has word for word the same statement as step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R2.H2.R2.H2,
-- and that step has a shorter proof on main. The proof below is that proof, with only the target name changed.

-- Catalan divisibility gives every required prime-power divisor directly.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R3.H2 := by
  intro p a n hp hdvd
  exact (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp
    (hdvd.trans (Nat.succ_dvd_centralBinom n))
