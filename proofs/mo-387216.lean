import OMAStatements.S_mo_387216
import Mathlib

open scoped Kronecker

open OMA.S_mo_387216 in
theorem OMA.solution : type_of% @OMA.S_mo_387216.main := by
  have h : PY * PX = -Complex.I • PZ ∧ PX * PZ = -Complex.I • PY ∧ PZ * PZ = PI ∧
      PX * PY = Complex.I • PZ ∧ PY * PZ = Complex.I • PX ∧ PX * PI = PX ∧ PY * PY = PI := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [PX, PY, PZ, PI, Matrix.mul_apply]
  simp only [str3, ← Matrix.mul_kronecker_mul, h, Matrix.smul_kronecker, Matrix.kronecker_smul,
    smul_smul]
  norm_num
