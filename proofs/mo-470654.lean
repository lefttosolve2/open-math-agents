import OMAStatements.S_mo_470654

open Matrix OMA.S_mo_470654

theorem OMA.isUnit_pencil_of_im_ne_zero {J : Type} [Fintype J] [DecidableEq J]
    {M : Matrix J J ℂ} (hM : M.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    IsUnit (pencil z M) := by
  change IsUnit (algebraMap ℂ (Matrix J J ℂ) z - M)
  apply spectrum.notMem_iff.mp
  rw [hM.spectrum_eq_image_range]
  rintro ⟨r, _, hr⟩
  apply hz
  rw [← hr, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_im]

theorem OMA.solution : type_of% @OMA.S_mo_470654.main := by
  intro I _ _ D H E hD hH z hz A B C K P S
  let G := Matrix.fromBlocks H E E.conjTranspose D
  have hG : G.IsHermitian := hH.fromBlocks rfl hD
  have hPG : P = pencil z G := by
    dsimp only [P, A, B, C, K, G]
    apply Matrix.ext
    intro i j
    cases i <;> cases j <;> simp [pencil, Matrix.diagonal_apply]
  have hP : IsUnit P := hPG ▸ OMA.isUnit_pencil_of_im_ne_zero hG hz
  have hK : IsUnit K := OMA.isUnit_pencil_of_im_ne_zero hD hz
  let : Invertible K := hK.invertible
  have hSchur : IsUnit (A - B * ⅟K * C) := isUnit_fromBlocks_iff_of_invertible₂₂.mp hP
  let : Invertible (A - B * ⅟K * C) := hSchur.invertible
  let : Invertible P := hP.invertible
  refine ⟨hK, ?_, ?_, ?_⟩
  · simpa only [invOf_eq_nonsing_inv] using hSchur
  · simpa only [invOf_eq_nonsing_inv] using det_fromBlocks₂₂ A B C K
  · simpa only [invOf_eq_nonsing_inv] using invOf_fromBlocks₂₂_eq A B C K
