import OMAStatements.S_mo_236687
import Mathlib

open scoped TensorProduct ContinuousMap

theorem OMA.solution : type_of% @OMA.S_mo_236687.main := by
  refine ⟨fun x y => ⟨fun h => ?_, ?_⟩, fun g z hz h => ?_, ⟨-1, by simp, by norm_num, by simp⟩, fun x y v w => ?_⟩
  · have hx : x^2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y^2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    exact ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hx, pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hy⟩
  · rintro ⟨rfl, rfl⟩; norm_num
  · exact mul_right_cancel₀ hz (by rw [h, one_mul])
  · have h1 : HasDerivAt (fun t : ℝ => x + t*v) v 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const v).const_add x
    have h2 : HasDerivAt (fun t : ℝ => y + t*w) w 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const w).const_add y
    have := ((h1.pow 2).add (h2.pow 2)).div_const 2
    refine this.congr_deriv ?_
    norm_num <;> ring
