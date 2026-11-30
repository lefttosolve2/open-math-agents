import OMAStatements.S_mo_288100

open Matrix
open scoped Matrix Matrix.Norms.Operator

namespace OMA.S_mo_288100

private theorem fit_mul {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (hg : IsUnit (gram A B).det) :
    fit A B * A = 1 := by
  rw [fit, Matrix.mul_assoc, ← gram, (gram A B).nonsing_inv_mul hg]

private theorem fit_mul_self {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (hb : IsUnit B.det) :
    fit A B * B = (gram A B)⁻¹ * Aᵀ := by
  rw [fit, Matrix.mul_assoc, Matrix.mul_assoc Aᵀ, B.nonsing_inv_mul hb, Matrix.mul_one]

private theorem transpose_mul_residual {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (hg : IsUnit (gram A B).det) :
    Aᵀ * residualPrecision A B = 0 := by
  rw [residualPrecision, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← gram, fit,
    ← Matrix.mul_assoc, (gram A B).mul_nonsing_inv hg, Matrix.one_mul, sub_self]

end OMA.S_mo_288100

open OMA.S_mo_288100

theorem OMA.solution : type_of% @OMA.S_mo_288100.main := by
  intro n p A S E y hs hs' hg hg'
  dsimp only
  let T := fit A S
  let U := fit A (S + E)
  let P := residualPrecision A S
  let Q := residualPrecision A (S + E)
  let K := T * E
  let L := P * E
  change U *ᵥ y - T *ᵥ y = -(K *ᵥ (Q *ᵥ y)) ∧
    (‖L‖ < 1 → ‖U *ᵥ y - T *ᵥ y‖ ≤ ‖K‖ * ‖P *ᵥ y‖ / (1 - ‖L‖) ∧
    ‖U *ᵥ y - T *ᵥ y + K *ᵥ (P *ᵥ y)‖ ≤
      ‖K‖ * ‖L‖ * ‖P *ᵥ y‖ / (1 - ‖L‖))
  have hsunit : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hs.isUnit
  have hsunit' : IsUnit (S + E).det := (Matrix.isUnit_iff_isUnit_det (S + E)).mp hs'.isUnit
  have hTA : T * A = 1 := fit_mul A S hg
  have hSQ : (S + E) * Q = 1 - A * U := by
    dsimp only [Q, residualPrecision]
    rw [ ← Matrix.mul_assoc, (S + E).mul_nonsing_inv hsunit', Matrix.one_mul]
  have hATQ : Aᵀ * Q = 0 := transpose_mul_residual A (S + E) hg'
  have hTSQ : T * S * Q = 0 := by
    dsimp only [T]
    rw [fit_mul_self A S hsunit, Matrix.mul_assoc, hATQ, Matrix.mul_zero]
  have hKU : T - U = K * Q := calc
    T - U = T * ((S + E) * Q) := by
      rw [hSQ, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hTA, Matrix.one_mul]
    _ = K * Q := by
      rw [← Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, hTSQ, zero_add]
  have hPA : P * A = 0 := by
    change S⁻¹ * (1 - A * T) * A = 0
    rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc A T A,
      hTA, Matrix.mul_one, sub_self, Matrix.mul_zero]
  have hPSQ : P * S * Q = Q := calc
    P * S * Q = S⁻¹ * ((1 - A * T) * (S * Q)) := by
      change S⁻¹ * (1 - A * T) * S * Q = _
      simp only [Matrix.mul_assoc]
    _ = S⁻¹ * (S * Q) := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc A T,
        ← Matrix.mul_assoc T S Q, hTSQ, Matrix.mul_zero, sub_zero]
    _ = Q := S.nonsing_inv_mul_cancel_left Q hsunit
  have hPQ : P = Q + L * Q := calc
    P = P * ((S + E) * Q) := by
      rw [hSQ, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hPA, Matrix.zero_mul, sub_zero]
    _ = Q + L * Q := by
      rw [← Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, hPSQ]
  have hδ : U *ᵥ y - T *ᵥ y = -(K *ᵥ (Q *ᵥ y)) := by
    rw [mulVec_mulVec, ← hKU, sub_mulVec, neg_sub]
  refine ⟨hδ, fun hL => ?_⟩
  have hv : P *ᵥ y = Q *ᵥ y + L *ᵥ (Q *ᵥ y) := by
    calc
      P *ᵥ y = (Q + L * Q) *ᵥ y := congrArg (fun B => B *ᵥ y) hPQ
      _ = _ := by rw [add_mulVec, mulVec_mulVec]
  have hq : ‖Q *ᵥ y‖ ≤ ‖P *ᵥ y‖ / (1 - ‖L‖) := by
    have htri : ‖Q *ᵥ y‖ ≤ ‖P *ᵥ y‖ + ‖L *ᵥ (Q *ᵥ y)‖ := by
      have he : Q *ᵥ y = P *ᵥ y - L *ᵥ (Q *ᵥ y) := by
        rw [hv, add_sub_cancel_right]
      conv_lhs => rw [he]
      exact norm_sub_le (P *ᵥ y) (L *ᵥ (Q *ᵥ y))
    have hmul := Matrix.linfty_opNorm_mulVec L (Q *ᵥ y)
    apply (le_div_iff₀ (sub_pos.mpr hL)).2
    nlinarith only [htri, hmul]
  constructor
  · rw [hδ, norm_neg, mul_div_assoc]
    exact (Matrix.linfty_opNorm_mulVec K (Q *ᵥ y)).trans
      (mul_le_mul_of_nonneg_left hq (norm_nonneg _))
  · have hrest : U *ᵥ y - T *ᵥ y + K *ᵥ (P *ᵥ y) = K *ᵥ (L *ᵥ (Q *ᵥ y)) := by
      rw [hδ, hv, mulVec_add, neg_add_cancel_left]
    rw [hrest, mul_div_assoc]
    calc
      ‖K *ᵥ (L *ᵥ (Q *ᵥ y))‖ ≤ ‖K‖ * ‖L *ᵥ (Q *ᵥ y)‖ := Matrix.linfty_opNorm_mulVec _ _
      _ ≤ ‖K‖ * (‖L‖ * ‖Q *ᵥ y‖) :=
        mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec _ _) (norm_nonneg _)
      _ ≤ ‖K‖ * ‖L‖ * (‖P *ᵥ y‖ / (1 - ‖L‖)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
