import OMAStatements.S_mo_186500
import Mathlib

/-!
A finite computation with explicit 2 x 2 matrices: symmetry entry by entry, determinants by
`Matrix.det_fin_two_of`, `B ≠ 0` from its (0,0) entry, and `A * B ≠ B * A` from the (0,1)
entries of the two products (1 and 2).
-/

theorem OMA.solution : type_of% @OMA.S_mo_186500.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [OMA.S_mo_186500.A, Matrix.det_fin_two_of]
    norm_num
  · rw [OMA.S_mo_186500.B, Matrix.det_fin_two_of]
    norm_num
  · intro h
    have h2 := congrFun (congrFun h 0) 0
    rw [OMA.S_mo_186500.B] at h2
    norm_num at h2
  · intro h
    rw [OMA.S_mo_186500.A, OMA.S_mo_186500.B, Matrix.mul_fin_two, Matrix.mul_fin_two] at h
    have h2 := congrFun (congrFun h 0) 1
    norm_num at h2
