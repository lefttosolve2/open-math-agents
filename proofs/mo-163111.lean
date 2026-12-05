import OMAStatements.S_mo_163111

open Matrix

private lemma posDef_fromBlocks_right {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {A : Matrix m m ℝ} {B : Matrix m n ℝ} {C : Matrix n m ℝ}
    {D : Matrix n n ℝ} (h : (fromBlocks A B C D).PosDef) : D.PosDef := by
  have hsub : D = (fromBlocks A B C D).submatrix Sum.inr Sum.inr := by
    ext i j; simp
  rw [hsub]
  exact h.submatrix Sum.inr_injective

theorem OMA.solution : type_of% @OMA.S_mo_163111.main := by
  intro a d f A B C D E F hPD Af Bf Df S hS
  have hFPD : F.PosDef := posDef_fromBlocks_right hPD
  have hFunit : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det F).mp hFPD.isUnit
  have hFFinv : F * F⁻¹ = 1 := Matrix.mul_nonsing_inv F hFunit
  have hFinvF : F⁻¹ * F = 1 := Matrix.nonsing_inv_mul F hFunit
  refine ⟨F⁻¹ * Eᵀ, ⟨?_, ?_⟩, ?_⟩
  · rw [← Matrix.mul_assoc, hFFinv, Matrix.one_mul]
  · have hBz : B - C * (F⁻¹ * Eᵀ) = Bf := by
      simp only [Bf, Matrix.mul_assoc]
    have hDz : D - E * (F⁻¹ * Eᵀ) = Df := by
      simp only [Df, Matrix.mul_assoc]
    dsimp only
    rw [hBz, hDz, hS, sub_add_cancel]
  · rintro Z ⟨hFZ, _⟩
    calc
      Z = (F⁻¹ * F) * Z := by rw [hFinvF, Matrix.one_mul]
      _ = F⁻¹ * (F * Z) := Matrix.mul_assoc _ _ _
      _ = F⁻¹ * Eᵀ := by rw [hFZ]
