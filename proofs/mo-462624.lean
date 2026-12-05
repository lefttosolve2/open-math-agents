import OMAStatements.S_mo_462624
import Mathlib

open OMA.S_mo_462624 in
theorem OMA.solution : type_of% @OMA.S_mo_462624.main := by
  intro n a B
  have hA : (Matrix.of fun (i : Fin n ⊕ Fin n) (_ : Unit) => Sum.elim a 0 i)
      = Matrix.fromRows (Matrix.of fun i _ => a i) 0 := by
    ext (i | i) j <;> simp
  have hc : ∀ (X Y : Matrix Unit (Fin n) ℝ), Matrix.fromCols X Y = 0 ↔ X = 0 ∧ Y = 0 := fun X Y => by
    rw [← Matrix.fromCols_zero, Matrix.fromCols_ext_iff]
  have hr : ∀ (X Y : Matrix (Fin n) Unit ℝ), Matrix.fromRows X Y = 0 ↔ X = 0 ∧ Y = 0 := fun X Y => by
    rw [← Matrix.fromRows_zero, Matrix.fromRows_ext_iff]
  unfold M Ω
  rw [hA]
  simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.transpose_fromRows,
    Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows, Matrix.fromBlocks_mul_fromRows,
    Matrix.fromBlocks_inj, hc, hr]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨funext fun i => ?_, ?_⟩
    · simpa using congrFun (congrFun h1 i) ()
    · rw [← sub_eq_add_neg, sub_eq_zero] at h2
      exact h2.symm
  · rintro ⟨rfl, h2⟩
    refine ⟨by ext i j; simp, ?_⟩
    rw [h2]
    simp
