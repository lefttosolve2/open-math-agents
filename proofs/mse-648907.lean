import OMAStatements.S_mse_648907
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_648907.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have ha := Real.sqrt_nonneg (k : ℝ)
    have hb : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
    have hsa := Real.sq_sqrt (show (0 : ℝ) ≤ k by linarith)
    have hsb := Real.sq_sqrt (show (0 : ℝ) ≤ (k : ℝ) + 1 by linarith)
    have hab : Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) + 1) < (k : ℝ) + 1 / 2 := by
      rw [← Real.sqrt_mul (by linarith)]
      rw [Real.sqrt_lt' (by linarith)]
      nlinarith
    have step : 2 * Real.sqrt (k : ℝ) + 1 / Real.sqrt ((k : ℝ) + 1) < 2 * Real.sqrt ((k : ℝ) + 1) := by
      rw [← sub_pos]
      have e : 2 * Real.sqrt ((k : ℝ) + 1) - (2 * Real.sqrt (k : ℝ) + 1 / Real.sqrt ((k : ℝ) + 1)) =
          (2 * ((k : ℝ) + 1) - 2 * (Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) + 1)) - 1) / Real.sqrt ((k : ℝ) + 1) := by
        field_simp
        rw [hsb]
        ring
      rw [e]
      apply div_pos _ hb
      linarith
    push_cast
    linarith
