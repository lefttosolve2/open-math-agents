import OMAStatements.S_mo_83911
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_83911.main := by
  intro K _ _
  refine ⟨?_, ?_, ?_⟩
  · intro M
    rw [Matrix.adjugate_fin_two, Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · refine ⟨!![1, 0; 0, 0], ?_⟩
    rw [Matrix.adjugate_fin_two]
    intro h
    have := congrFun (congrFun h 0) 0
    simp at this
  · intro M
    have hsum : M + M.adjugate = algebraMap K (Matrix (Fin 2) (Fin 2) K) M.trace := by
      rw [Matrix.adjugate_fin_two, Matrix.trace_fin_two, Algebra.algebraMap_eq_smul_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
    have hprod : M * M.adjugate = algebraMap K (Matrix (Fin 2) (Fin 2) K) M.det := by
      rw [Matrix.mul_adjugate, Algebra.algebraMap_eq_smul_one]
    rw [Matrix.charpoly_fin_two]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C]
    rw [← hsum, ← hprod]
    rw [sub_mul, mul_sub, mul_sub, Polynomial.X_mul_C, ← Polynomial.C_mul, Polynomial.C_add,
      add_mul, pow_two]
    abel
