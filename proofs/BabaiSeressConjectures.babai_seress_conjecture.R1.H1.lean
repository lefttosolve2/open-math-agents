import OMAReductions.R_BabaiSeressConjectures_babai_seress_conjecture_R1
import Mathlib

-- READY step BabaiSeressConjectures.babai_seress_conjecture.R1.H1 | PR 114738 | by LB1 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_BabaiSeressConjectures_babai_seress_conjecture_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨C, fun G _ _ _ hnab => ?_⟩
  have h := hC G hnab
  have hn : 1 ≤ Fintype.card G := Fintype.card_pos
  have hlog3 : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9; linarith
  have hk : ((Nat.log 3 (Fintype.card G) : ℕ) : ℝ) ≤ Real.log (Fintype.card G : ℝ) := by
    have hp : 3 ^ Nat.log 3 (Fintype.card G) ≤ Fintype.card G := Nat.pow_log_le_self 3 (by omega)
    have hp' : (3 : ℝ) ^ Nat.log 3 (Fintype.card G) ≤ (Fintype.card G : ℝ) := by exact_mod_cast hp
    have := Real.log_le_log (by positivity) hp'
    rw [Real.log_pow] at this
    have hk0 : (0 : ℝ) ≤ Nat.log 3 (Fintype.card G) := Nat.cast_nonneg _
    nlinarith
  calc (BabaiSeressConjectures.groupDiam G : ℝ)
      ≤ ((Nat.log 3 (Fintype.card G) ^ C : ℕ) : ℝ) := by exact_mod_cast h
    _ = ((Nat.log 3 (Fintype.card G) : ℕ) : ℝ) ^ C := by push_cast; ring
    _ ≤ (Real.log (Fintype.card G : ℝ)) ^ C := pow_le_pow_left₀ (Nat.cast_nonneg _) hk C
