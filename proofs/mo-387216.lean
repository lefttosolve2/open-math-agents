import OMAStatements.S_mo_387216
import Mathlib

open scoped Kronecker
open OMA.S_mo_387216

theorem OMA.P387216.str3_mul (A B C A' B' C' : Matrix (Fin 2) (Fin 2) ℂ) :
    str3 A B C * str3 A' B' C' = str3 (A * A') (B * B') (C * C') := by
  unfold str3
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

theorem OMA.P387216.str3_smul (a b : ℂ) (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    str3 (a • A) (b • B) C = (a * b) • str3 A B C := by
  unfold str3
  simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, mul_comm]

theorem OMA.P387216.yx : PY * PX = (-Complex.I) • PZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [PX, PY, PZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem OMA.P387216.xz : PX * PZ = (-Complex.I) • PY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [PX, PY, PZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem OMA.P387216.zz : PZ * PZ = PI := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [PI, PZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem OMA.P387216.xy : PX * PY = Complex.I • PZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [PX, PY, PZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem OMA.P387216.yz : PY * PZ = Complex.I • PX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [PX, PY, PZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem OMA.P387216.xi : PX * PI = PX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [PX, PI, Matrix.mul_apply, Fin.sum_univ_two]

theorem OMA.P387216.yy : PY * PY = PI := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [PY, PI, Matrix.mul_apply, Fin.sum_univ_two]

theorem OMA.P387216.xx : PX * PX = PI := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [PX, PI, Matrix.mul_apply, Fin.sum_univ_two]

theorem OMA.solution : type_of% @OMA.S_mo_387216.main := by
  refine ⟨?_, ?_, ?_⟩
  · rw [OMA.P387216.str3_mul, OMA.P387216.yx, OMA.P387216.xz, OMA.P387216.zz,
      OMA.P387216.str3_smul]
    have : (-Complex.I) * (-Complex.I) = -1 := by
      rw [neg_mul_neg, Complex.I_mul_I]
    rw [this, neg_one_smul]
  · rw [OMA.P387216.str3_mul, OMA.P387216.xy, OMA.P387216.yz, OMA.P387216.zz,
      OMA.P387216.str3_smul, Complex.I_mul_I, neg_one_smul]
  · rw [OMA.P387216.str3_mul, OMA.P387216.xy, OMA.P387216.xi, OMA.P387216.yy]
    have h := OMA.P387216.str3_smul Complex.I 1 PZ PX PI
    rw [one_smul, mul_one] at h
    exact h
