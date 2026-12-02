import OMAStatements.S_mo_462624
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_462624.main := by
  intro n a B
  unfold OMA.S_mo_462624.M OMA.S_mo_462624.Ω
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_inj, Matrix.mul_neg]
  constructor
  · rintro ⟨-, -, h3, -, -, -, h4⟩
    refine ⟨?_, (add_neg_eq_zero.1 h4).symm⟩
    funext i
    have h5 := congrFun (congrFun h3 (Sum.inr i)) ()
    simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using h5
  · rintro ⟨rfl, hB⟩
    have hz : (Matrix.of fun (i : Fin n ⊕ Fin n) (_ : Unit) => (Sum.elim (0 : Fin n → ℝ) 0) i) = 0 := by
      ext i x
      cases i <;> simp
    rw [hz, hB]
    simp
