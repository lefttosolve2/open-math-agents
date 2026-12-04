import OMAStatements.S_mo_386935
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_386935.main := by
  intro n _ _ P Q a b ha hb hP hQ
  have hA : (a • (1 : Matrix n n ℝ)).PosSemidef := Matrix.PosSemidef.one.smul ha
  have hB : (b • (1 : Matrix n n ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hb
  have hQt : Q.PosSemidef := by simpa using hQ.add hB
  have he : P.hadamard Q - (a*b) • 1 = (P - a • 1).hadamard Q + (a • (1 : Matrix n n ℝ)).hadamard (Q - b • 1) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.hadamard_apply, Matrix.one_apply, h] <;> ring
  rw [he]
  exact (hP.hadamard hQt).add (hA.hadamard hQ)
