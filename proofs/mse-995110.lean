import OMAStatements.S_mse_995110
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_995110.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    have h2' := Real.sqrt_nonneg 2
    constructor <;> norm_num <;> nlinarith [h2, h2']
  | succ m hm ih =>
    obtain ⟨ihl, ihu⟩ := ih
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    have hm0 : (1:ℝ) ≤ m := by exact_mod_cast hm
    have e0 := Real.sq_sqrt (show (0:ℝ) ≤ m by linarith)
    have e1 := Real.sq_sqrt (show (0:ℝ) ≤ m + 1 by linarith)
    have e2 := Real.sq_sqrt (show (0:ℝ) ≤ m + 1 + 1 by linarith)
    have p0 := Real.sqrt_nonneg (m : ℝ)
    have p1 : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.2 (by linarith)
    have p2 := Real.sqrt_nonneg ((m : ℝ) + 1 + 1)
    have low : 2 * Real.sqrt ((m : ℝ) + 1 + 1) - 2 * Real.sqrt ((m : ℝ) + 1) ≤ 1 / Real.sqrt ((m : ℝ) + 1) := by
      rw [le_div_iff₀ p1]
      nlinarith [sq_nonneg (Real.sqrt ((m : ℝ) + 1 + 1) - Real.sqrt ((m : ℝ) + 1))]
    have up : 1 / Real.sqrt ((m : ℝ) + 1) ≤ 2 * Real.sqrt ((m : ℝ) + 1) - 2 * Real.sqrt (m : ℝ) := by
      rw [div_le_iff₀ p1]
      nlinarith [sq_nonneg (Real.sqrt ((m : ℝ) + 1) - Real.sqrt (m : ℝ))]
    constructor <;> linarith
