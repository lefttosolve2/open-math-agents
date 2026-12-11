import OMAStatements.S_mse_1060272
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1060272.main := by
  intro a h0 hs
  have key : ∀ n, 0 < a n ∧ a n ^ 2 < 2 := by
    intro n
    induction n with
    | zero =>
      rw [h0]
      norm_num
    | succ k ih =>
      rw [hs k]
      have hd : 0 < 3 + 2 * a k := by linarith [ih.1]
      constructor
      · exact div_pos (by linarith [ih.1]) hd
      · rw [div_pow, div_lt_iff₀ (by positivity)]
        nlinarith [ih.2]
  intro n
  refine ⟨(key n).1, ?_⟩
  rw [Real.lt_sqrt (key n).1.le]
  exact (key n).2
