import OMAStatements.S_mo_297758
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_297758.main := by
  intro X Y Z
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [X, Y, Z, Matrix.mul_apply, Fin.sum_univ_two] <;> (try ring_nf) <;> (try simp only [Complex.I_sq]) <;>
    (try ring_nf)
