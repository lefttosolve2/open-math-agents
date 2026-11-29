import OMAStatements.S_mo_132394
import Mathlib

open OMA.S_mo_132394

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_132394.main := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    !![1/2, 1/4, 1/4; 1/2, 1/2, 0; 1/2, 0, 1/2]
  refine ⟨2, A, 1/2, ⟨?_, 2, by decide, ?_⟩, ?_, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.of_apply, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
        show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 2 by decide,
        show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
  · intro i j
    change 0 < (A ^ (2:ℕ)) i j
    rw [pow_two, Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [pow_two, Matrix.mul_apply, A, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
        show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 2 by decide,
        show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
  · change ∀ i : Fin 3, (∑ j : Fin 3, A i j) = 1
    intro i
    fin_cases i <;> norm_num [A, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
        show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 2 by decide,
        show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
  · change eigen (n := 3) A (((1/2:ℝ):ℂ))
    norm_num [eigen, A, Matrix.det_fin_three, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
        show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 2 by decide,
        show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
  · norm_num [eigen, A, Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
        show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 2 by decide,
        show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
  · intro z hz
    have hh : (z - 1/2) * (z - 1/2) = 0 := by
      simpa [eigen, A, Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
        show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 2 by decide,
        show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide] using hz
    have he : z = 1/2 := sub_eq_zero.mp ((mul_self_eq_zero).mp hh)
    rw [he]
    norm_num
