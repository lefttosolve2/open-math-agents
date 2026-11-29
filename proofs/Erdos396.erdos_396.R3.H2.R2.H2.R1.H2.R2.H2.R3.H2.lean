import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R3

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R2.H2.R3.H2: hypothesis H2 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R2.H2.R3
-- Credit: @richardhazinski-create
-- H2 := ∀ p a n : ℕ, p.Prime → p ^ a ∣ n + 1 → a ≤ (Nat.centralBinom n).factorization p
-- Proof: n + 1 divides the central binomial coefficient (the quotient is the Catalan number),
-- so p ^ a ∣ centralBinom n, and centralBinom n ≠ 0.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R3.H2 := by
  intro p a n hp h
  have hd : p ^ a ∣ Nat.centralBinom n := h.trans (Nat.succ_dvd_centralBinom n)
  exact (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp hd
