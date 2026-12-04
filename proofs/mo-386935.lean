import OMAStatements.S_mo_386935
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_386935.main := by
  intro n _ _ P Q a b ha hb hP hQ
  have key : Matrix.hadamard P Q - (a * b) • (1 : Matrix n n ℝ)
      = Matrix.hadamard (P - a • (1 : Matrix n n ℝ)) (Q - b • (1 : Matrix n n ℝ))
        + a • Matrix.hadamard (1 : Matrix n n ℝ) (Q - b • (1 : Matrix n n ℝ))
        + b • Matrix.hadamard (P - a • (1 : Matrix n n ℝ)) (1 : Matrix n n ℝ) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [Matrix.hadamard_apply, Matrix.one_apply]
      ring
    · simp [Matrix.hadamard_apply, Matrix.one_apply, h]
  rw [key]
  exact ((hP.hadamard hQ).add ((Matrix.PosSemidef.one.hadamard hQ).smul ha)).add
    ((hP.hadamard Matrix.PosSemidef.one).smul hb)
