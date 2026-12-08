import OMAStatements.S_mse_4300295
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4300295.main := by
  have bound : ∀ x : ℝ, 0 < x → (Real.sqrt (x + 1) - Real.sqrt x) / (2 * x + 1) < (1 / Real.sqrt x - 1 / Real.sqrt (x + 1)) / 2 := by
    intro x hx
    have ha := Real.sqrt_pos.mpr hx
    have hb := Real.sqrt_pos.mpr (show (0 : ℝ) < x + 1 by linarith)
    have ha2 := Real.sq_sqrt hx.le
    have hb2 := Real.sq_sqrt (show (0 : ℝ) ≤ x + 1 by linarith)
    have hab : Real.sqrt x < Real.sqrt (x + 1) := Real.sqrt_lt_sqrt hx.le (by linarith)
    have e1 : (1 / Real.sqrt x - 1 / Real.sqrt (x + 1)) / 2 = (Real.sqrt (x + 1) - Real.sqrt x) / (2 * (Real.sqrt x * Real.sqrt (x + 1))) := by
      first | (field_simp; done) | (field_simp; ring)
    have e2 : 2 * x + 1 = Real.sqrt x ^ 2 + Real.sqrt (x + 1) ^ 2 := by
      rw [ha2, hb2]
      ring
    rw [e1, e2]
    apply div_lt_div_of_pos_left (by linarith) (by positivity)
    nlinarith [pow_pos (sub_pos.mpr hab) 2]
  have tele : ∀ N : ℕ, ∑ n ∈ Finset.Icc (1 : ℕ) N, (1 / Real.sqrt n - 1 / Real.sqrt ((n : ℝ) + 1)) / 2 = (1 - 1 / Real.sqrt ((N : ℝ) + 1)) / 2 := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      ring
  calc ∑ n ∈ Finset.Icc (1 : ℕ) 99, (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n) / (2 * n + 1)
      < ∑ n ∈ Finset.Icc (1 : ℕ) 99, (1 / Real.sqrt n - 1 / Real.sqrt ((n : ℝ) + 1)) / 2 := by
        apply Finset.sum_lt_sum_of_nonempty ⟨1, by simp⟩
        intro n hn
        have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        exact bound n (by linarith)
    _ = 9 / 20 := by
        rw [tele]
        have h10 : Real.sqrt (((99 : ℕ) : ℝ) + 1) = 10 := by
          rw [show ((99 : ℕ) : ℝ) + 1 = 10 ^ 2 by norm_num]
          exact Real.sqrt_sq (by norm_num)
        rw [h10]
        norm_num
