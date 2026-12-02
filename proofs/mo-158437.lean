import OMAStatements.S_mo_158437

-- Credit: @Oceanswave

/-!
# Proof of mo-158437: Crabtree–Haynsworth Quotient Formula for Schur Complements

Given invertible `A` and invertible Schur complement `S = I - G * A⁻¹ * C`, we verify directly that
the 2×2 block inverse `M` is a right inverse of `fromBlocks A C G I`. This immediately yields
`IsUnit (fromBlocks A C G I).det` and `(fromBlocks A C G I)⁻¹ = M`, after which expanding
`fromCols D F * M * fromRows B H` matches the iterated Schur complement term by term.
-/

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_158437.main := by
  intro K U V W _ _ _ _ _ _ A B C D E F G H I hA hS
  set S : Matrix W W K := I - G * A⁻¹ * C
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS
  let M : Matrix (U ⊕ W) (U ⊕ W) K :=
    fromBlocks (A⁻¹ + A⁻¹ * C * S⁻¹ * G * A⁻¹) (-(A⁻¹ * C * S⁻¹)) (-(S⁻¹ * G * A⁻¹)) S⁻¹
  have hM : fromBlocks A C G I * M = 1 := by
    dsimp only [M]
    rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_multiply]
    congr 1
    · calc A * (A⁻¹ + A⁻¹ * C * S⁻¹ * G * A⁻¹) + C * -(S⁻¹ * G * A⁻¹)
          = (A * A⁻¹) + (A * A⁻¹) * (C * S⁻¹ * G * A⁻¹) - C * S⁻¹ * G * A⁻¹ := by
            simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg]
        _ = 1 := by rw [hAA, Matrix.one_mul, add_sub_cancel_right]
    · calc A * -(A⁻¹ * C * S⁻¹) + C * S⁻¹
          = -((A * A⁻¹) * (C * S⁻¹)) + C * S⁻¹ := by
            simp only [Matrix.mul_neg, Matrix.mul_assoc]
        _ = 0 := by rw [hAA, Matrix.one_mul, neg_add_cancel]
    · calc G * (A⁻¹ + A⁻¹ * C * S⁻¹ * G * A⁻¹) + I * -(S⁻¹ * G * A⁻¹)
          = G * A⁻¹ - S * S⁻¹ * (G * A⁻¹) := by
            simp only [S, Matrix.mul_add, Matrix.add_mul,
              Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg, neg_add, neg_neg]
            abel
        _ = 0 := by rw [hSS, Matrix.one_mul, sub_self]
    · calc G * -(A⁻¹ * C * S⁻¹) + I * S⁻¹
          = S * S⁻¹ := by
            simp only [S, Matrix.add_mul,
              Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg]
            abel
        _ = 1 := hSS
  refine ⟨?_, ?_⟩
  · have hdet : (fromBlocks A C G I).det * M.det = 1 := by
      rw [← Matrix.det_mul, hM, Matrix.det_one]
    exact IsUnit.of_mul_eq_one M.det hdet
  · rw [Matrix.inv_eq_right_inv hM]
    dsimp only [M]
    rw [Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
    simp only [Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg, neg_add, neg_neg]
    abel
