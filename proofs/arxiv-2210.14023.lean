import OMAStatements.S_arxiv_2210_14023

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

private lemma star_nonsingInv {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (hP : star P = P) : star P⁻¹ = P⁻¹ := by
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_nonsing_inv,
    ← Matrix.star_eq_conjTranspose, hP]

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_14023.main := by
  intro ι _ _ A B hA hB
  let P := CFC.sqrt A
  let Q := CFC.sqrt B
  let K := P⁻¹ * B * P⁻¹
  let R := CFC.sqrt K
  have hp : IsUnit P := CFC.isUnit_sqrt_iff_isStrictlyPositive.mpr hA.isStrictlyPositive
  have hq : IsUnit Q := CFC.isUnit_sqrt_iff_isStrictlyPositive.mpr hB.isStrictlyPositive
  have hPstar : star P = P := (CFC.sqrt_nonneg A).isSelfAdjoint.star_eq
  have hQstar : star Q = Q := (CFC.sqrt_nonneg B).isSelfAdjoint.star_eq
  have hpDet := (Matrix.isUnit_iff_isUnit_det P).mp hp
  have hqDet := (Matrix.isUnit_iff_isUnit_det Q).mp hq
  have hPi := Matrix.mul_nonsing_inv P hpDet
  have hiP := Matrix.nonsing_inv_mul P hpDet
  have hiQ := Matrix.nonsing_inv_mul Q hqDet
  have hK : 0 ≤ K := by
    simpa only [K, star_nonsingInv P hPstar] using
      star_left_conjugate_nonneg hB.posSemidef.nonneg P⁻¹
  have hr : IsUnit R := (CFC.isUnit_sqrt_iff K hK).mpr <|
    ((Matrix.isUnit_nonsing_inv_iff.mpr hp).mul hB.isUnit).mul
      (Matrix.isUnit_nonsing_inv_iff.mpr hp)
  have hRstar : star R = R := (CFC.sqrt_nonneg K).isSelfAdjoint.star_eq
  have hmiddle : P * (R * R) * P = B := calc
    P * (R * R) * P = (P * P⁻¹) * B * (P⁻¹ * P) := by
      rw [show R * R = K from CFC.sqrt_mul_sqrt_self K hK]
      dsimp only [K]
      noncomm_ring
    _ = B := by rw [hPi, hiP, one_mul, mul_one]
  let U := R * P * Q⁻¹
  have hu : IsUnit U := (hr.mul hp).mul (Matrix.isUnit_nonsing_inv_iff.mpr hq)
  refine ⟨U, hu.mem_unitary_of_star_mul_self ?_, ?_⟩
  · calc
      star U * U = Q⁻¹ * (P * (R * R) * P) * Q⁻¹ := by
        simp only [U, star_mul, hPstar, hRstar, star_nonsingInv Q hQstar]
        noncomm_ring
      _ = 1 := by
        rw [hmiddle, ← CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
        change Q⁻¹ * (Q * Q) * Q⁻¹ = 1
        rw [← mul_assoc, hiQ, one_mul, Matrix.mul_nonsing_inv Q hqDet]
  · change P * R * P = P * (R * P * Q⁻¹) * Q
    rw [mul_assoc _ _ Q, mul_assoc (R * P) Q⁻¹ Q, hiQ, mul_one, mul_assoc]
