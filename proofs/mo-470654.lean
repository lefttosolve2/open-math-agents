import OMAStatements.S_mo_470654
import Mathlib

open Matrix OMA.S_mo_470654

theorem OMA.unit470654 {I : Type} [Fintype I] [DecidableEq I] (D : Matrix I I ℂ)
    (hD : D.IsHermitian) (z : ℂ) (hz : z.im ≠ 0) : IsUnit (pencil z D) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h
  have hroot : D.charpoly.IsRoot z := by
    rw [Polynomial.IsRoot, Matrix.eval_charpoly]
    exact h
  have hmem : z ∈ D.charpoly.roots :=
    (Polynomial.mem_roots (Matrix.charpoly_monic D).ne_zero).2 hroot
  rw [hD.roots_charpoly_eq_eigenvalues] at hmem
  obtain ⟨i, _, hi⟩ := Multiset.mem_map.1 hmem
  apply hz
  rw [← hi]
  show ((hD.eigenvalues i : ℝ) : ℂ).im = 0
  exact Complex.ofReal_im _

theorem OMA.solution : type_of% @OMA.S_mo_470654.main := by
  intro I _ _ D H E hD hH z hz
  intro A B C K P S
  have hK : IsUnit K := OMA.unit470654 D hD z hz
  have hM : (Matrix.fromBlocks H E Eᴴ D).IsHermitian := Matrix.IsHermitian.fromBlocks hH rfl hD
  have hP : P = pencil z (Matrix.fromBlocks H E Eᴴ D) := by
    show Matrix.fromBlocks (pencil z H) (-E) (-Eᴴ) (pencil z D)
      = pencil z (Matrix.fromBlocks H E Eᴴ D)
    unfold pencil
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.diagonal_apply]
  have hPu : IsUnit P := by
    rw [hP]
    exact OMA.unit470654 _ hM z hz
  have hKdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).1 hK
  letI iK : Invertible K := Matrix.invertibleOfIsUnitDet K hKdet
  have hinvK : ⅟K = K⁻¹ := Matrix.invOf_eq_nonsing_inv K
  have hdet : P.det = K.det * S.det := by
    show (Matrix.fromBlocks A B C K).det = K.det * (A - B * K⁻¹ * C).det
    rw [Matrix.det_fromBlocks₂₂, hinvK]
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hPu
  have hSdet : IsUnit S.det := by
    have h1 := hPdet
    rw [hdet] at h1
    exact (IsUnit.mul_iff.1 h1).2
  have hS : IsUnit S := (Matrix.isUnit_iff_isUnit_det S).2 hSdet
  refine ⟨hK, hS, hdet, ?_⟩
  letI iS : Invertible (A - B * ⅟K * C) := by
    rw [hinvK]
    exact Matrix.invertibleOfIsUnitDet S hSdet
  letI iP : Invertible (Matrix.fromBlocks A B C K) := Matrix.invertibleOfIsUnitDet P hPdet
  have h := Matrix.invOf_fromBlocks₂₂_eq A B C K
  have e1 : ⅟(Matrix.fromBlocks A B C K) = P⁻¹ := Matrix.invOf_eq_nonsing_inv _
  have e2 : ⅟(A - B * ⅟K * C) = S⁻¹ := by
    rw [Matrix.invOf_eq_nonsing_inv, hinvK]
  rw [e1, e2, hinvK] at h
  exact h
