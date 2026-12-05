import OMAStatements.S_mo_462624
open OMA.S_mo_462624
namespace OMAAux_S_mo_462624

theorem main_aux :
    ∀ (n : ℕ) (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ),
      (M n a B).transpose * Ω n * M n a B = Ω n ↔ a = 0 ∧ B.transpose = B  := by
  intro n a B
  unfold OMA.S_mo_462624.M OMA.S_mo_462624.Ω
  set A : Matrix (Fin n ⊕ Fin n) Unit ℝ := Matrix.of fun i _ => Sum.elim a 0 i with hA
  set N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks 1 B 0 1 with hN
  set J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks 0 (-1) 1 0 with hJ
  have e : (Matrix.fromBlocks 1 0 A N).transpose * Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) 0 0 J *
      Matrix.fromBlocks 1 0 A N =
      Matrix.fromBlocks (A.transpose * J * A) (A.transpose * J * N) (N.transpose * J * A) (N.transpose * J * N) := by
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
      Matrix.one_mul, add_zero, zero_add]
  rw [e, Matrix.fromBlocks_inj]
  have NJN : N.transpose * J * N = Matrix.fromBlocks 0 (-1) 1 (B - B.transpose) := by
    rw [hN, hJ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
      Matrix.one_mul, add_zero, zero_add, Matrix.mul_neg]
    rw [sub_eq_add_neg]
  constructor
  · rintro ⟨_, h2, _, h4⟩
    have sym : B.transpose = B := by
      rw [NJN, hJ, Matrix.fromBlocks_inj] at h4
      exact (sub_eq_zero.mp h4.2.2.2).symm
    refine ⟨?_, sym⟩
    funext i
    have := congrFun (congrFun h2 ()) (Sum.inr i)
    rw [hN, hJ, Matrix.mul_assoc, Matrix.fromBlocks_multiply] at this
    simp [hA, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply] at this
    simpa using this
  · rintro ⟨ha, sym⟩
    have A0 : A = 0 := by
      rw [hA]
      ext (i | i) u <;> simp [ha]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [A0, Matrix.mul_zero]
    · rw [A0, Matrix.transpose_zero, Matrix.zero_mul, Matrix.zero_mul]
    · rw [A0, Matrix.mul_zero]
    · rw [NJN, sym, sub_self]
end OMAAux_S_mo_462624

theorem OMA.solution : type_of% @OMA.S_mo_462624.main := by exact @OMAAux_S_mo_462624.main_aux
