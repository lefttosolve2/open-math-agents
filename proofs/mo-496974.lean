import OMAStatements.S_mo_496974
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_496974.main := by
  intro A hU hsq
  have hd := (mem_specialUnitaryGroup_iff.mp hU).2
  have hprod : A * A.adjugate = 1 := by simp [mul_adjugate, hd]
  have hadj : A.adjugate = A := by
    calc
      A.adjugate = (A * A) * A.adjugate := by rw [hsq, one_mul]
      _ = A := by rw [Matrix.mul_assoc, hprod, mul_one]
  have hdiag : A 1 1 = A 0 0 := by
    simpa [adjugate_fin_two] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hadj
  have h01 : A 0 1 = 0 := by
    have h : -(A 0 1) = A 0 1 := by
      simpa [adjugate_fin_two] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hadj
    linear_combination -h / 2
  have h10 : A 1 0 = 0 := by
    have h : -(A 1 0) = A 1 0 := by
      simpa [adjugate_fin_two] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hadj
    linear_combination -h / 2
  rw [det_fin_two, hdiag, h01, zero_mul, sub_zero] at hd
  have hfac : (A 0 0 - 1) * (A 0 0 + 1) = 0 := by linear_combination hd
  rcases mul_eq_zero.mp hfac with h | h
  · have ha : A 0 0 = 1 := sub_eq_zero.mp h
    left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hdiag, ha, h01, h10]
  · have ha : A 0 0 = -1 := eq_neg_of_add_eq_zero_left h
    right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hdiag, ha, h01, h10]
