import OMAStatements.S_mse_1584351
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1584351.main := by
  intro a h
  have hb : ∀ n, |a n| ≤ ∑' k, |a k| := fun n => h.le_tsum n (fun k _ => abs_nonneg (a k))
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg (a n)) (fun n => ?_) (h.mul_left (∑' k, |a k|))
  have h0 := abs_nonneg (a n)
  have h2 : a n ^ 2 = |a n| * |a n| := by rw [← sq_abs, sq]
  rw [h2]
  exact mul_le_mul_of_nonneg_right (hb n) h0
