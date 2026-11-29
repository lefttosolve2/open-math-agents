import OMAStatements.S_mo_260424

open Matrix
open scoped ComplexOrder

theorem OMA.solution : type_of% @OMA.S_mo_260424.main := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![15, 20; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![9, 12; 12, 16]
  refine ⟨A, B, ?_, ?_, 0, ?_⟩
  · let v : Fin 2 → ℂ := ![3, 4]
    have hv : B = vecMulVec v (star v) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [B, v, vecMulVec, Pi.star_apply, map_ofNat]
    rw [hv]
    exact posSemidef_vecMulVec_self_star _
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, map_ofNat]
  · change (9 : ℂ).re < ‖(15 : ℂ)‖
    norm_num
