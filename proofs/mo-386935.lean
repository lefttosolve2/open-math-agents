import OMAStatements.S_mo_386935
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_386935.main := by
  intro n _ _ P Q a b ha hb hP hQ
  have hQ' : Q.PosSemidef := by
    have h1 : (b • (1 : Matrix n n ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hb
    have := hQ.add h1
    simpa using this
  have hdiag : (Matrix.diagonal (fun i => Q i i - b)).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    have := hQ.diag_nonneg (i := i)
    simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply] at this
    simpa using this
  have heq : Matrix.hadamard P Q - (a * b) • (1 : Matrix n n ℝ) =
      Matrix.hadamard (P - a • (1 : Matrix n n ℝ)) Q + a • Matrix.diagonal (fun i => Q i i - b) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.hadamard_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.add_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs with h
    · subst h; ring
    · ring
  rw [heq]
  exact (hP.hadamard hQ').add (hdiag.smul ha)
