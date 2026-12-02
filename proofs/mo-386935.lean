import OMAStatements.S_mo_386935
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_386935.main := by
  intro n _ _ P Q a b ha hb hP hQ
  have h1 : (Matrix.hadamard (P - a • (1 : Matrix n n ℝ)) (Q - b • (1 : Matrix n n ℝ))).PosSemidef :=
    hP.hadamard hQ
  have h2 : (a • Matrix.hadamard (1 : Matrix n n ℝ) (Q - b • (1 : Matrix n n ℝ))).PosSemidef :=
    (Matrix.PosSemidef.one.hadamard hQ).smul ha
  have h3 : (b • Matrix.hadamard (P - a • (1 : Matrix n n ℝ)) (1 : Matrix n n ℝ)).PosSemidef :=
    (hP.hadamard Matrix.PosSemidef.one).smul hb
  have e : Matrix.hadamard P Q - (a * b) • (1 : Matrix n n ℝ)
      = Matrix.hadamard (P - a • (1 : Matrix n n ℝ)) (Q - b • (1 : Matrix n n ℝ))
        + a • Matrix.hadamard (1 : Matrix n n ℝ) (Q - b • (1 : Matrix n n ℝ))
        + b • Matrix.hadamard (P - a • (1 : Matrix n n ℝ)) (1 : Matrix n n ℝ) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.hadamard_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [e]
  exact (h1.add h2).add h3
