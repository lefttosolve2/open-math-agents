import OMAStatements.S_mo_231938
import Mathlib.LinearAlgebra.Matrix.Permutation

-- Problem: the centralizer of U(n) in complex matrices is the scalars (MathOverflow 231938)
-- Credit: @yhay81
-- Commuting with the unitary diagonal sign matrix diag(1,..,-1,..,1) kills off-diagonal entries,
-- and commuting with the permutation matrix of a transposition makes the diagonal constant.

namespace OMA.P231938

theorem diag_unitary {n : ℕ} (j : Fin n) :
    Matrix.diagonal (fun k => if k = j then (-1 : ℂ) else 1) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext k
  simp only [Function.comp_apply, Pi.star_apply]
  split_ifs <;> simp

theorem perm_unitary {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.permMatrix ℂ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
    ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

end OMA.P231938

open OMA.P231938 in
theorem OMA.solution : type_of% @OMA.S_mo_231938.main := by
  intro n A
  constructor
  · intro h
    have hoff : ∀ i j, i ≠ j → A i j = 0 := by
      intro i j hij
      have e := congrFun (congrFun (h _ (diag_unitary j)) i) j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, if_pos rfl, if_neg hij] at e
      linear_combination (-1 / 2 : ℂ) * e
    have hdiag : ∀ i j, A i i = A j j := by
      intro i j
      have e := congrFun (congrFun (h _ (perm_unitary (Equiv.swap i j))) j) i
      rw [Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul] at e
      simp only [Matrix.submatrix_apply, id, Equiv.symm_swap, Equiv.swap_apply_left,
        Equiv.swap_apply_right] at e
      exact e.symm
    rcases n with _ | n
    · exact ⟨0, by ext i; exact i.elim0⟩
    · refine ⟨A 0 0, ?_⟩
      ext i j
      rw [Matrix.scalar_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · rw [if_pos hij, ← hij, hdiag i 0]
      · rw [if_neg hij, hoff i j hij]
  · rintro ⟨c, rfl⟩ U _
    exact (Matrix.scalar_commute c (fun r => Commute.all _ _) U).eq
