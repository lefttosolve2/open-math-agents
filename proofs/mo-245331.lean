import OMAStatements.S_mo_245331
import Mathlib

-- `a = [[0,1],[0,0]]`: `aa* + 1 = diag(2, 1)`, and the `(inr 0, inr 0)` entry of `β` is `1/2`
-- while that of `β²` is `1/4`.

namespace OMA.P245331

def a : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

theorem star_a : star a = !![0, 0; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [a, Matrix.star_apply]

theorem s_eq : a * star a + 1 = !![2, 0; 0, 1] := by
  rw [star_a]
  ext i j; fin_cases i <;> fin_cases j <;> simp [a, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

theorem s_inv : (a * star a + 1)⁻¹ = !![1 / 2, 0; 0, 1] := by
  rw [s_eq]
  apply Matrix.inv_eq_left_inv
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem s_unit : IsUnit (a * star a + 1) := by
  rw [s_eq, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
  norm_num

end OMA.P245331

open OMA.P245331 in
theorem OMA.solution : type_of% @OMA.S_mo_245331.main := by
  intro h
  have e := congrArg (fun M => M (Sum.inr 0) (Sum.inr 0)) (h a s_unit)
  rw [s_inv, star_a] at e
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.fromBlocks, a] at e
