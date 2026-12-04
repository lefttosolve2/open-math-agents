import OMAStatements.S_mo_386935
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_386935.main := by
  intro n _ _ P Q a b ha hb hP hQ
  have h1 : ((P - a • (1 : Matrix n n ℝ)).hadamard (Q - b • (1 : Matrix n n ℝ))).PosSemidef :=
    hP.hadamard hQ
  have h2 : ((P - a • (1 : Matrix n n ℝ)).hadamard (1 : Matrix n n ℝ)).PosSemidef :=
    hP.hadamard Matrix.PosSemidef.one
  have h3 : ((1 : Matrix n n ℝ).hadamard (Q - b • (1 : Matrix n n ℝ))).PosSemidef :=
    Matrix.PosSemidef.one.hadamard hQ
  have key : Matrix.hadamard P Q - (a * b) • (1 : Matrix n n ℝ)
      = (P - a • (1 : Matrix n n ℝ)).hadamard (Q - b • (1 : Matrix n n ℝ))
        + b • ((P - a • (1 : Matrix n n ℝ)).hadamard (1 : Matrix n n ℝ))
        + a • ((1 : Matrix n n ℝ).hadamard (Q - b • (1 : Matrix n n ℝ))) := by
    ext i j
    simp only [Matrix.hadamard_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [key]
  exact (h1.add (h2.smul hb)).add (h3.smul ha)
