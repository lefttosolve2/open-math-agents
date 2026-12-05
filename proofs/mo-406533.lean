import OMAStatements.S_mo_406533
import Mathlib

theorem OMA.helper_mo_406533 {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (a : n) (s z : ℝ) :
    z ∈ spectrum ℝ (A + Matrix.single a a s) ↔
      (z • (1 : Matrix n n ℝ) - A).det - s * (z • (1 : Matrix n n ℝ) - A).adjugate a a = 0 := by
  have h1 : z • (1 : Matrix n n ℝ) - (A + Matrix.single a a s) =
      (z • (1 : Matrix n n ℝ) - A).updateRow a
        ((z • (1 : Matrix n n ℝ) - A) a + (-s) • Pi.single a 1) := by
    ext i j
    by_cases hi : i = a
    · subst hi
      by_cases hj : j = i
      · subst hj
        simp [Matrix.updateRow_apply, Matrix.single_apply]
        ring
      · have hj' : ¬ i = j := fun h => hj h.symm
        simp [Matrix.updateRow_apply, Matrix.single_apply, hj, hj']
    · have hi' : ¬ a = i := fun h => hi h.symm
      simp [Matrix.updateRow_apply, Matrix.single_apply, hi, hi']
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, h1, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
    Matrix.updateRow_eq_self, Matrix.adjugate_apply]
  constructor
  · intro h
    linarith
  · intro h
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_406533.main := by
  intro N _ hN a s z L P D
  exact OMA.helper_mo_406533 L a s z
