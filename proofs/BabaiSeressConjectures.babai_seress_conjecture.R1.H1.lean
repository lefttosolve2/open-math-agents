import OMAReductions.R_BabaiSeressConjectures_babai_seress_conjecture_R1

/-!
# Base-3 to natural logarithm bridge for Babai–Seress conjecture

Proves `H1` of `BabaiSeressConjectures.babai_seress_conjecture.R1`:
since `3 ^ (Nat.log 3 n) ≤ n` for `n > 0` and `1 < Real.log 3`, we have
`(Nat.log 3 n : ℝ) ≤ Real.log n`, hence `(Nat.log 3 n : ℝ) ^ C ≤ (Real.log n) ^ C`.
-/

theorem OMA.solution : OMA.R_BabaiSeressConjectures_babai_seress_conjecture_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨C, fun G _ _ _ hnonab => ?_⟩
  have hdiam := hC G hnonab
  have hcard_pos : 0 < Fintype.card G := Fintype.card_pos
  have hpow : 3 ^ Nat.log 3 (Fintype.card G) ≤ Fintype.card G :=
    Nat.pow_log_le_self 3 hcard_pos.ne'
  have hpow_r : (3 : ℝ) ^ Nat.log 3 (Fintype.card G) ≤ (Fintype.card G : ℝ) := by
    exact_mod_cast hpow
  have hlog_le : (Nat.log 3 (Fintype.card G) : ℝ) * Real.log 3 ≤ Real.log (Fintype.card G : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hpow_r
    rwa [Real.log_pow] at h1
  have hlog3_gt_one : (1 : ℝ) < Real.log 3 := by
    have hexp : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h := Real.log_lt_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at h
  have hnat_le_real : (Nat.log 3 (Fintype.card G) : ℝ) ≤ Real.log (Fintype.card G : ℝ) := by
    have hnn : (0 : ℝ) ≤ (Nat.log 3 (Fintype.card G) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hcast : (BabaiSeressConjectures.groupDiam G : ℝ) ≤ (Nat.log 3 (Fintype.card G) : ℝ) ^ C := by
    exact_mod_cast hdiam
  exact hcast.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hnat_le_real C)
