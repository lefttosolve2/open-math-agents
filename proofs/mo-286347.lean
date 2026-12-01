import OMAStatements.S_mo_286347
import Mathlib

open Polynomial

noncomputable def F (p : ℤ[X]) : Matrix (Fin 2) (Fin 2) ℤ[X] :=
  !![p, p.derivative; 0, p]

private theorem F_add (p q : ℤ[X]) : F (p + q) = F p + F q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [F, Polynomial.derivative_add]

private theorem F_zero : F 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [F]

private theorem F_one : F 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [F]

private theorem F_mul (p q : ℤ[X]) : F (p * q) = F p * F q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [F, Matrix.mul_apply, Fin.sum_univ_two, Polynomial.derivative_mul] <;> ring

private noncomputable def Fring : ℤ[X] →+* Matrix (Fin 2) (Fin 2) ℤ[X] := {
  toFun := F
  map_one' := F_one
  map_mul' := F_mul
  map_zero' := F_zero
  map_add' := F_add
}

private theorem Finj : Function.Injective Fring := by
  intro p q h
  have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ[X] => M 0 0) h
  simpa [Fring, F] using this

private theorem Fnondiag : ¬ (Fring X).IsDiag := by
  intro h
  have h01 := h (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
  simp [Fring, F] at h01

theorem OMA.solution : type_of% @OMA.S_mo_286347.main := by
  refine ⟨ℤ[X], inferInstance, inferInstance, 2, Fring, Finj, ⟨X, Fnondiag⟩⟩
