import OMAReductions.R_mse_3286093_R2_H2_R1_H1_R1

open OMA.S_mse_3286093

/-- The binary logarithm recovers the exponent, so only one b needs
to be checked per pair (m,n). -/
private lemma binary_exponent {b : ℕ} (hb : 5 ≤ b) : Nat.log2 (L 2 b) = b := by
  have h : b^2 < 2^b := by
    induction b, hb using Nat.le_induction with
    | base => decide
    | succ b hb ih =>
      rw [pow_succ (2 : ℕ)]
      nlinarith
  rw [Nat.log2_eq_log_two, L]
  apply Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right _ _)
  rw [pow_succ (2 : ℕ)]
  omega

set_option maxRecDepth 4096 in
private theorem checked_pairs : ∀ m < 24, ∀ n < 115, 2 < m → m ≤ n →
    L 2 (Nat.log2 (L m n)) ≠ L m n := by decide +kernel

theorem OMA.solution : OMA.R_mse_3286093_R2_H2_R1_H1_R1.H1 := by
  intro m n b hm hu hmn hn hb _ he _ _ _ h
  have heq : Nat.log2 (L m n) = b := by rw [← h, binary_exponent (by omega)]
  exact checked_pairs m hu n (by omega) hm hmn (by rw [heq, h])
