import OMAStatements.S_mse_1832538
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1832538.main := by
  have term : ∀ k : ℕ, 1 / (Real.sqrt ((k : ℝ) + 2) + Real.sqrt ((k : ℝ) + 1)) =
      Real.sqrt ((k : ℝ) + 2) - Real.sqrt ((k : ℝ) + 1) := by
    intro k
    have ha : (0 : ℝ) < Real.sqrt ((k : ℝ) + 2) := Real.sqrt_pos.2 (by positivity)
    have hb : (0 : ℝ) < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have e1 := Real.sq_sqrt (show (0 : ℝ) ≤ (k : ℝ) + 2 by positivity)
    have e2 := Real.sq_sqrt (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)
    rw [div_eq_iff (by positivity)]
    nlinarith
  have key : ∀ N : ℕ, ∑ k ∈ Finset.range N, 1 / (Real.sqrt ((k : ℝ) + 2) + Real.sqrt ((k : ℝ) + 1)) =
      Real.sqrt ((N : ℝ) + 1) - 1 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, term N]
      push_cast
      have : (N : ℝ) + 1 + 1 = (N : ℝ) + 2 := by ring
      rw [this]
      ring
  rw [key 99]
  have h100 : Real.sqrt (((99 : ℕ) : ℝ) + 1) = 10 := by
    rw [show (((99 : ℕ) : ℝ) + 1) = 10 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [h100]
  norm_num
