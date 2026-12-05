import OMAStatements.S_mo_355437
import Mathlib

/-!
Since 0 < h < n we have 0 < h/n < 1, so log (h/n) < 0 and h * log (h/n) < 0.
The integral of a square is nonnegative.
-/

theorem OMA.solution : type_of% @OMA.S_mo_355437.main := by
  intro Ω _ μ X m h n hh hn
  have hn0 : 0 < n := lt_trans hh hn
  refine ⟨mul_neg_of_pos_of_neg hh (Real.log_neg (div_pos hh hn0) ((div_lt_one hn0).2 hn)), ?_⟩
  exact MeasureTheory.integral_nonneg (fun ω => sq_nonneg (X ω - m))
