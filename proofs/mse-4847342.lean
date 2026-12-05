import OMAStatements.S_mse_4847342
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4847342.main := by
  intro a h0 h
  have key : ∀ n : ℕ, a n ≤ 5 ∧ 0 ≤ a n := by
    intro n
    induction n with
    | zero => rw [h0]; norm_num
    | succ n ih =>
      rw [h, abs_of_nonneg ih.2]
      refine ⟨?_, Real.sqrt_nonneg _⟩
      calc Real.sqrt (16 + a n) ≤ Real.sqrt 25 := Real.sqrt_le_sqrt (by linarith [ih.1])
        _ = 5 := by rw [show (25:ℝ) = 5 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  exact fun n => (key n).1
