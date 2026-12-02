import OMAStatements.S_mo_470654

open Matrix

private lemma isUnit_pencil_of_isHermitian {J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix J J ℂ) (hM : M.IsHermitian) (z : ℂ) (hz : z.im ≠ 0) :
    IsUnit (Matrix.scalar J z - M) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hMv : M *ᵥ v = z • v := by
    have h1 : (Matrix.scalar J z) *ᵥ v - M *ᵥ v = 0 := by
      simpa [Matrix.sub_mulVec] using hv
    have h2 : (Matrix.scalar J z) *ᵥ v = z • v := by
      ext i
      simp [Matrix.scalar_apply, Matrix.mulVec, dotProduct, Matrix.diagonal]
    exact (sub_eq_zero.mp h1).symm.trans h2
  -- Compute dotProduct (star v) (M *ᵥ v)
  have hlhs : dotProduct (star v) (M *ᵥ v) = z * ∑ i : J, (Complex.normSq (v i) : ℂ) := by
    rw [hMv, dotProduct_smul, smul_eq_mul]
    congr 1
    simp only [dotProduct, Pi.star_apply, RCLike.star_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, Complex.mul_conj]
  have hreal : star (dotProduct (star v) (M *ᵥ v)) = dotProduct (star v) (M *ᵥ v) := by
    calc star (dotProduct (star v) (M *ᵥ v))
        = dotProduct (star (M *ᵥ v)) (star (star v)) := by
            simp only [dotProduct, star_sum, star_mul', Pi.star_apply, mul_comm]
      _ = dotProduct (star v ᵥ* Mᴴ) v := by
            rw [star_star, Matrix.star_mulVec]
      _ = dotProduct (star v ᵥ* M) v := by rw [hM.eq]
      _ = dotProduct (star v) (M *ᵥ v) := (Matrix.dotProduct_mulVec (star v) M v).symm
  have him0 : (dotProduct (star v) (M *ᵥ v)).im = 0 := by
    have h1 := congrArg Complex.im hreal
    simp only [RCLike.star_def, Complex.conj_im] at h1
    linarith
  rw [hlhs] at him0
  have hnorm_sum_im : (∑ i : J, (Complex.normSq (v i) : ℂ)).im = 0 := by
    simp
  have hnorm_sum_re : (∑ i : J, (Complex.normSq (v i) : ℂ)).re = ∑ i : J, Complex.normSq (v i) := by
    simp
  rw [Complex.mul_im, hnorm_sum_im, hnorm_sum_re, mul_zero, zero_add] at him0
  have hsum_pos : 0 < ∑ i : J, Complex.normSq (v i) := by
    have hex : ∃ i : J, v i ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hv0 (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hpos0 : 0 < Complex.normSq (v i₀) := Complex.normSq_pos.mpr hi₀
    have hle : Complex.normSq (v i₀) ≤ ∑ i : J, Complex.normSq (v i) :=
      Finset.single_le_sum (fun i _ => Complex.normSq_nonneg (v i)) (Finset.mem_univ i₀)
    linarith
  have hmul0 := mul_eq_zero.mp him0
  rcases hmul0 with h1 | h2
  · exact hz h1
  · linarith

theorem OMA.solution : type_of% @OMA.S_mo_470654.main := by
  intro I _ _ D H E hD hH z hz
  dsimp only
  set A := OMA.S_mo_470654.pencil z H
  set B := -E
  set C := -E.conjTranspose
  set K := OMA.S_mo_470654.pencil z D
  set P := Matrix.fromBlocks A B C K
  set S := A - B * K⁻¹ * C
  have hK_unit : IsUnit K := isUnit_pencil_of_isHermitian D hD z hz
  let M : Matrix (Fin 2 ⊕ I) (Fin 2 ⊕ I) ℂ := Matrix.fromBlocks H E Eᴴ D
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hH.eq, hD.eq, Matrix.conjTranspose_conjTranspose]
  have hP_eq : Matrix.scalar (Fin 2 ⊕ I) z - M = P := by
    ext i j
    cases i <;> cases j <;>
      simp [M, P, A, B, C, K, OMA.S_mo_470654.pencil, Matrix.scalar_apply, Matrix.diagonal]
  have hP_unit : IsUnit P := hP_eq ▸ isUnit_pencil_of_isHermitian M hM_herm z hz
  letI : Invertible K := hK_unit.invertible
  letI : Invertible P := hP_unit.invertible
  have hKinv : ⅟K = K⁻¹ := Matrix.invOf_eq_nonsing_inv K
  letI : Invertible (A - B * ⅟K * C) := Matrix.invertibleOfFromBlocks₂₂Invertible A B C K
  have hS_eq : A - B * ⅟K * C = S := by rw [hKinv]
  letI : Invertible S := hS_eq ▸ ‹Invertible (A - B * ⅟K * C)›
  have hS_unit : IsUnit S := isUnit_of_invertible S
  have hSinv : ⅟S = S⁻¹ := Matrix.invOf_eq_nonsing_inv S
  have hPinv : ⅟P = P⁻¹ := Matrix.invOf_eq_nonsing_inv P
  refine ⟨hK_unit, hS_unit, ?_, ?_⟩
  · have hdet := Matrix.det_fromBlocks₂₂ A B C K
    rw [hKinv] at hdet
    exact hdet
  · have hinv := Matrix.invOf_fromBlocks₂₂_eq A B C K
    simp only [Matrix.invOf_eq_nonsing_inv] at hinv
    exact hinv
