import OMAStatements.S_mo_470654
import Mathlib

namespace OMA.W270b

open Matrix

theorem herm_unit {J : Type} [Fintype J] [DecidableEq J] (M : Matrix J J ℂ)
    (hM : M.IsHermitian) (z : ℂ) (hz : z.im ≠ 0) : IsUnit (Matrix.scalar J z - M) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← Matrix.eval_charpoly, hM.charpoly_eq,
    Polynomial.eval_prod]
  rw [Finset.prod_ne_zero_iff]
  intro i _
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  intro h
  apply hz
  have := congrArg Complex.im h
  simpa using this

theorem schur {I : Type} [Fintype I] [DecidableEq I] (A : Matrix (Fin 2) (Fin 2) ℂ)
    (B : Matrix (Fin 2) I ℂ) (C : Matrix I (Fin 2) ℂ) (K : Matrix I I ℂ)
    (hK : IsUnit K) (hP : IsUnit (Matrix.fromBlocks A B C K)) :
    IsUnit (A - B * K⁻¹ * C) ∧ (Matrix.fromBlocks A B C K).det = K.det * (A - B * K⁻¹ * C).det ∧
      (Matrix.fromBlocks A B C K)⁻¹ = Matrix.fromBlocks (A - B * K⁻¹ * C)⁻¹
        (-((A - B * K⁻¹ * C)⁻¹ * B * K⁻¹))
        (-(K⁻¹ * C * (A - B * K⁻¹ * C)⁻¹))
        (K⁻¹ + K⁻¹ * C * (A - B * K⁻¹ * C)⁻¹ * B * K⁻¹) := by
  let iK : Invertible K := hK.invertible
  have e : A - B * ⅟K * C = A - B * K⁻¹ * C := by rw [Matrix.invOf_eq_nonsing_inv]
  have hdet := Matrix.det_fromBlocks₂₂ A B C K
  rw [e] at hdet
  have hS : IsUnit (A - B * K⁻¹ * C) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hdet, h0, mul_zero] at hP
    exact hP rfl
  refine ⟨hS, hdet, ?_⟩
  let iS : Invertible (A - B * ⅟K * C) := by rw [e]; exact hS.invertible
  let iP : Invertible (Matrix.fromBlocks A B C K) := Matrix.fromBlocks₂₂Invertible A B C K
  have h := Matrix.invOf_fromBlocks₂₂_eq A B C K
  simp only [Matrix.invOf_eq_nonsing_inv] at h
  rw [h]

end OMA.W270b

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_470654.main := by
  intro I _ _ D H E hD hH z hz
  dsimp only
  have hK : IsUnit (OMA.S_mo_470654.pencil z D) := OMA.W270b.herm_unit D hD z hz
  have hM : (Matrix.fromBlocks H E E.conjTranspose D).IsHermitian :=
    Matrix.IsHermitian.fromBlocks hH rfl hD
  have hPeq : Matrix.fromBlocks (OMA.S_mo_470654.pencil z H) (-E) (-E.conjTranspose)
      (OMA.S_mo_470654.pencil z D) =
      Matrix.scalar (Fin 2 ⊕ I) z - Matrix.fromBlocks H E E.conjTranspose D := by
    ext (i | i) (j | j) <;>
      simp [OMA.S_mo_470654.pencil, Matrix.fromBlocks, Matrix.sub_apply, Matrix.diagonal_apply]
  have hP := OMA.W270b.herm_unit _ hM z hz
  rw [← hPeq] at hP
  obtain ⟨h1, h2, h3⟩ := OMA.W270b.schur _ _ _ _ hK hP
  exact ⟨hK, h1, h2, h3⟩

