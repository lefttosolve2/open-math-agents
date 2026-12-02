import OMAStatements.S_mo_470654
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.SchurComplement

open OMA.S_mo_470654 Matrix

private lemma isUnit_pencil_of_isHermitian {J : Type} [Fintype J] [DecidableEq J]
    {M : Matrix J J ℂ} (hM : M.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    IsUnit (Matrix.scalar J z - M) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have h1 : star v ⬝ᵥ ((Matrix.scalar J z - M) *ᵥ v) = 0 := by rw [hMv, dotProduct_zero]
  have h2 : star v ⬝ᵥ ((Matrix.scalar J z - M) *ᵥ v) =
      z * (star v ⬝ᵥ v) - star v ⬝ᵥ (M *ᵥ v) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]
    congr 1
    simp [Matrix.scalar, dotProduct, mulVec_diagonal, mul_left_comm, ← Finset.mul_sum]
  have hvv : star v ⬝ᵥ v = ∑ j : J, ((‖v j‖ ^ 2 : ℝ) : ℂ) := by
    simp [dotProduct, Complex.conj_mul']
  have h3 : (star v ⬝ᵥ v).im = 0 := by
    rw [hvv, Complex.im_sum]
    simp only [Complex.ofReal_im, Finset.sum_const_zero]
  have h4 : (star v ⬝ᵥ (M *ᵥ v)).im = 0 := by
    rw [← Complex.conj_eq_iff_im]
    calc (starRingEnd ℂ) (star v ⬝ᵥ (M *ᵥ v))
        = star (star v ⬝ᵥ (M *ᵥ v)) := rfl
      _ = star (M *ᵥ v) ⬝ᵥ v := (star_dotProduct (M *ᵥ v) v).symm
      _ = (star v ᵥ* Mᴴ) ⬝ᵥ v := by rw [star_mulVec]
      _ = (star v ᵥ* M) ⬝ᵥ v := by rw [hM.eq]
      _ = star v ⬝ᵥ (M *ᵥ v) := (dotProduct_mulVec _ _ _).symm
  have him := congr_arg Complex.im (h2.symm.trans h1)
  simp only [Complex.sub_im, Complex.mul_im, h3, h4, mul_zero, zero_add, sub_zero,
    Complex.zero_im] at him
  rcases mul_eq_zero.mp him with hzim | hre
  · exact hz hzim
  · rw [hvv, Complex.re_sum] at hre
    simp only [Complex.ofReal_re] at hre
    have hzero : ∀ j : J, ‖v j‖ ^ 2 = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖v i‖).mp
        hre j (Finset.mem_univ j)
    apply hv0
    ext j
    simpa using hzero j

theorem OMA.solution : type_of% @OMA.S_mo_470654.main := by
  intro I _ _ D H E hD hH z hz
  dsimp only
  set A := pencil z H
  set B := -E
  set C := -E.conjTranspose
  set K := pencil z D
  set P := Matrix.fromBlocks A B C K
  set S := A - B * K⁻¹ * C
  have hM : (Matrix.fromBlocks H E E.conjTranspose D).IsHermitian := by
    change (Matrix.fromBlocks H E E.conjTranspose D).conjTranspose = _
    rw [Matrix.fromBlocks_conjTranspose, hH.eq, hD.eq, Matrix.conjTranspose_conjTranspose]
  have hPeq : P = Matrix.scalar (Fin 2 ⊕ I) z - Matrix.fromBlocks H E E.conjTranspose D := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · by_cases hij : i = j <;> simp [P, A, pencil, Matrix.scalar, hij]
    · simp [P, B]
    · simp [P, C]
    · by_cases hij : i = j <;> simp [P, K, pencil, Matrix.scalar, hij]
  have hK : IsUnit K := isUnit_pencil_of_isHermitian hD hz
  have hP : IsUnit P := by
    rw [hPeq]
    exact isUnit_pencil_of_isHermitian hM hz
  obtain ⟨iK⟩ := hK.nonempty_invertible
  obtain ⟨iP⟩ := hP.nonempty_invertible
  have hKinv : K⁻¹ = ⅟K := (invOf_eq_nonsing_inv K).symm
  have hS_eq : S = A - B * ⅟K * C := by dsimp [S]; rw [hKinv]
  let iS : Invertible (A - B * ⅟K * C) := invertibleOfFromBlocks₂₂Invertible A B C K
  have hS : IsUnit S := by rw [hS_eq]; exact @isUnit_of_invertible _ _ _ iS
  refine ⟨hK, hS, ?_, ?_⟩
  · rw [det_fromBlocks₂₂ A B C K, ← hS_eq]
  · rw [← invOf_eq_nonsing_inv P, @invOf_fromBlocks₂₂_eq _ _ _ _ _ _ _ _ A B C K iK iS iP]
    simp only [invOf_eq_nonsing_inv]
    rfl
