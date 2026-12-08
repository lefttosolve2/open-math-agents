import OMAStatements.S_mo_514052
open Matrix OMA.S_mo_514052

private noncomputable def circleCoordinates (x y r : Fin 4 → ℝ) : Mat :=
  fun i => ![x i / r i, y i / r i, curvature r i, (x i ^ 2 + y i ^ 2 - r i ^ 2) / r i]

private noncomputable def form : Mat :=
  fun i j => if i = j ∧ (i = 0 ∨ i = 1) then 1
    else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then -1 / 2 else 0

private noncomputable def formInverse : Mat :=
  fun i j => if i = j ∧ (i = 0 ∨ i = 1) then 1
    else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then -2 else 0

private theorem form_mul_inverse : form * formInverse = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [form, formInverse, Matrix.mul_apply, Fin.sum_univ_four]

private theorem basisFactor (x y r : Fin 4 → ℝ) (hr : ∀ i, 0 < r i) :
    weight x y r = circleCoordinates x y r * form * (circleCoordinates x y r)ᵀ := by
  ext i j
  simp [weight, circleCoordinates, curvature, Matrix.mul_apply, form, Fin.sum_univ_four]
  field_simp [ne_of_gt (hr i), ne_of_gt (hr j)] <;> ring

private theorem curvatureIdentity (x y r : Fin 4 → ℝ) (hr : ∀ i, 0 < r i)
    (hW : (weight x y r).det ≠ 0) :
    dotProduct (curvature r) ((weight x y r)⁻¹ *ᵥ curvature r) = 0 := by
  let C := circleCoordinates x y r
  let W := weight x y r
  have hfac : W = C * form * Cᵀ := basisFactor x y r hr
  have hdet : Cᵀ.det ≠ 0 := by
    intro h
    apply hW
    change W.det = 0
    rw [hfac, Matrix.det_mul, h, mul_zero]
  have hCt : IsUnit Cᵀ.det := isUnit_iff_ne_zero.mpr hdet
  have hWi : IsUnit W.det := isUnit_iff_ne_zero.mpr hW
  have hCB : C * form = W * (Cᵀ)⁻¹ := by
    rw [hfac, Matrix.mul_nonsing_inv_cancel_right _ _ hCt]
  have hm : Cᵀ * W⁻¹ * (C * form) = 1 := by
    rw [hCB, Matrix.mul_assoc Cᵀ, ← Matrix.mul_assoc W⁻¹,
      Matrix.nonsing_inv_mul W hWi, one_mul, Matrix.mul_nonsing_inv Cᵀ hCt]
  have hQ : Cᵀ * W⁻¹ * C = formInverse := by
    calc
      Cᵀ * W⁻¹ * C = (Cᵀ * W⁻¹ * C) * (form * formInverse) := by rw [form_mul_inverse, mul_one]
      _ = ((Cᵀ * W⁻¹) * (C * form)) * formInverse := by simp only [Matrix.mul_assoc]
      _ = formInverse := by rw [hm, one_mul]
  have hcol (i : Fin 4) : C i 2 = curvature r i := rfl
  have hentry := congrArg (fun M : Mat => M 2 2) hQ
  rw [Matrix.mul_assoc] at hentry
  have hdiag : formInverse 2 2 = 0 := by
    simp only [formInverse, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    norm_num
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, hcol, Matrix.mulVec, dotProduct, hdiag]
    using hentry

private theorem completeSquare :
    (completeLaplacian - (2 : ℝ) • (1 : Mat)) *
      (completeLaplacian - (2 : ℝ) • (1 : Mat)) = (4 : ℝ) • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [completeLaplacian, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Fin.sum_univ_four, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> norm_num

theorem OMA.solution : type_of% @OMA.S_mo_514052.main := by
  intro x y r hr
  dsimp only
  refine ⟨?_, ?_⟩
  · intro hw
    have hW : degree (weight x y r) - laplacian (weight x y r) = weight x y r := by
      simp [laplacian]
    rw [hW]
    exact curvatureIdentity x y r hr hw
  · intro hTang
    let W := weight x y r
    have hW : W = completeLaplacian - (2 : ℝ) • (1 : Mat) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [W, weight, completeLaplacian, Matrix.sub_apply, Matrix.smul_apply]
        field_simp [ne_of_gt (hr i)]
        ring
      · simp [W, weight, completeLaplacian, Matrix.sub_apply, Matrix.smul_apply,
          hij, hTang i j hij]
        field_simp [ne_of_gt (hr i), ne_of_gt (hr j)]
        ring
    have hSq : W * W = (4 : ℝ) • (1 : Mat) := by rw [hW]; exact completeSquare
    have hWR : W * ((1 / 4 : ℝ) • W) = 1 := by
      rw [Matrix.mul_smul, hSq, smul_smul]
      norm_num
    have hdet : W.det ≠ 0 := by
      intro h
      have hw := congrArg Matrix.det hWR
      rw [Matrix.det_mul, Matrix.det_one, h, zero_mul] at hw
      exact zero_ne_one hw
    have hInv : W⁻¹ = (1 / 4 : ℝ) • W := by
      calc
        W⁻¹ = W⁻¹ * (W * ((1 / 4 : ℝ) • W)) := by rw [hWR, mul_one]
        _ = (1 / 4 : ℝ) • W := Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hdet)
    have hz := curvatureIdentity x y r hr hdet
    change dotProduct (curvature r) (W⁻¹ *ᵥ curvature r) = 0 at hz
    rw [hInv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hz
    rw [← hW]
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

