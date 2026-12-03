import OMAStatements.S_mo_158437
import Mathlib

namespace OMA.P_mo_158437

open Matrix

/-- Quotient formula (Banachiewicz / Aitken double Schur complement):
given invertible `A` and Schur complement `S = I - G * A⁻¹ * C`, the explicit block inverse of
`M = fromBlocks A C G I` yields both `IsUnit M.det` and the nested Schur complement identity. -/
theorem solution :
    ∀ (K U V W : Type) [Field K] [Fintype U] [DecidableEq U] [Fintype V]
      [Fintype W] [DecidableEq W]
      (A : Matrix U U K) (B : Matrix U V K) (C : Matrix U W K)
      (D : Matrix V U K) (E : Matrix V V K) (F : Matrix V W K)
      (G : Matrix W U K) (H : Matrix W V K) (I : Matrix W W K),
      IsUnit A.det → IsUnit (I - G * A⁻¹ * C).det →
      IsUnit (fromBlocks A C G I).det ∧
      (E - D * A⁻¹ * B) -
          (F - D * A⁻¹ * C) * (I - G * A⁻¹ * C)⁻¹ * (H - G * A⁻¹ * B) =
        E - fromCols D F * (fromBlocks A C G I)⁻¹ * fromRows B H := by
  intro K U V W _ _ _ _ _ _ A B C D E F G H I hA hS
  let S : Matrix W W K := I - G * A⁻¹ * C
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hAA' : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS
  have hSS' : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS
  let M : Matrix (U ⊕ W) (U ⊕ W) K := fromBlocks A C G I
  let Minv : Matrix (U ⊕ W) (U ⊕ W) K :=
    fromBlocks (A⁻¹ + A⁻¹ * C * S⁻¹ * G * A⁻¹) (-(A⁻¹ * C * S⁻¹)) (-(S⁻¹ * G * A⁻¹)) S⁻¹
  have hM_mul : M * Minv = 1 := by
    dsimp only [M, Minv]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · -- Top-left: `A * (A⁻¹ + A⁻¹ C S⁻¹ G A⁻¹) + C * (-(S⁻¹ G A⁻¹)) = 1`
      simp only [Matrix.mul_add, Matrix.mul_neg, ← Matrix.mul_assoc, hAA, Matrix.one_mul]
      abel
    · -- Top-right: `A * (-(A⁻¹ C S⁻¹)) + C * S⁻¹ = 0`
      simp only [Matrix.mul_neg, ← Matrix.mul_assoc, hAA, Matrix.one_mul]
      abel
    · -- Bottom-left: `G * (A⁻¹ + A⁻¹ C S⁻¹ G A⁻¹) + I * (-(S⁻¹ G A⁻¹)) = 0`
      have hI : I = S + G * A⁻¹ * C := by dsimp only [S]; abel
      calc G * (A⁻¹ + A⁻¹ * C * S⁻¹ * G * A⁻¹) + I * -(S⁻¹ * G * A⁻¹)
          = G * A⁻¹ + G * A⁻¹ * C * S⁻¹ * G * A⁻¹ - (S + G * A⁻¹ * C) * (S⁻¹ * G * A⁻¹) := by
              rw [hI, Matrix.mul_add, Matrix.mul_neg]; simp only [Matrix.mul_assoc, sub_eq_add_neg]
        _ = G * A⁻¹ + G * A⁻¹ * C * S⁻¹ * G * A⁻¹ -
              (S * S⁻¹ * G * A⁻¹ + G * A⁻¹ * C * S⁻¹ * G * A⁻¹) := by
              rw [Matrix.add_mul]; simp only [Matrix.mul_assoc]
        _ = G * A⁻¹ + G * A⁻¹ * C * S⁻¹ * G * A⁻¹ -
              (G * A⁻¹ + G * A⁻¹ * C * S⁻¹ * G * A⁻¹) := by
              rw [hSS, Matrix.one_mul]
        _ = 0 := sub_self _
    · -- Bottom-right: `G * (-(A⁻¹ C S⁻¹)) + I * S⁻¹ = 1`
      calc G * -(A⁻¹ * C * S⁻¹) + I * S⁻¹
          = (I - G * A⁻¹ * C) * S⁻¹ := by
              rw [Matrix.sub_mul, Matrix.mul_neg]; simp only [Matrix.mul_assoc, sub_eq_add_neg, add_comm]
        _ = S * S⁻¹ := rfl
        _ = 1 := hSS
  have hM_det : IsUnit M.det := by
    have hdet := congrArg Matrix.det hM_mul
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_iff_exists_inv.mpr ⟨Minv.det, hdet⟩
  have hMinv_eq : M⁻¹ = Minv := by
    calc M⁻¹ = M⁻¹ * (M * Minv) := by rw [hM_mul, Matrix.mul_one]
      _ = (M⁻¹ * M) * Minv := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * Minv := by rw [Matrix.nonsing_inv_mul M hM_det]
      _ = Minv := Matrix.one_mul _
  refine ⟨hM_det, ?_⟩
  rw [hMinv_eq]
  -- Expand `fromCols D F * Minv * fromRows B H` into its four block contributions!
  have hblock : fromCols D F * Minv * fromRows B H =
      D * (A⁻¹ + A⁻¹ * C * S⁻¹ * G * A⁻¹) * B +
      D * -(A⁻¹ * C * S⁻¹) * H +
      F * -(S⁻¹ * G * A⁻¹) * B +
      F * S⁻¹ * H := by
    ext i j
    simp only [Minv, Matrix.mul_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Fintype.sum_sum_type, Matrix.add_apply, Matrix.neg_apply, Finset.sum_add_distrib,
      Finset.mul_sum, Finset.sum_mul, mul_add, add_mul, mul_neg, neg_mul,
      Finset.sum_neg_distrib]
    abel
  rw [hblock]
  -- Now purely algebraic matrix expansion!
  have hexp1 : D * (A⁻¹ + A⁻¹ * C * S⁻¹ * G * A⁻¹) * B =
      D * A⁻¹ * B + D * A⁻¹ * C * S⁻¹ * G * A⁻¹ * B := by
    rw [Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.mul_assoc]
  have hexp2 : (F - D * A⁻¹ * C) * S⁻¹ * (H - G * A⁻¹ * B) =
      F * S⁻¹ * H - F * S⁻¹ * G * A⁻¹ * B -
      D * A⁻¹ * C * S⁻¹ * H + D * A⁻¹ * C * S⁻¹ * G * A⁻¹ * B := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
    abel
  rw [hexp1, hexp2]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  abel

end OMA.P_mo_158437

theorem OMA.solution : type_of% @OMA.S_mo_158437.main :=
  OMA.P_mo_158437.solution
