import OMAStatements.S_mo_430216

namespace JacobiEstimate

open OMA.S_mo_430216
open scoped InnerProductSpace

lemma jacobi_symmetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : CurvatureTensor E} (hR : CurvatureSymmetries R) (U V W : E) :
    ⟪R V U U, W⟫_ℝ = ⟪R W U U, V⟫_ℝ := by
  calc
    _ = ⟪R U W V, U⟫_ℝ := hR.2.2.1 V U U W
    _ = -⟪R W U V, U⟫_ℝ := by rw [hR.1 U W V, inner_neg_left]
    _ = _ := by rw [hR.2.1 W U V U, neg_neg]

lemma polarization {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : CurvatureTensor E} (hR : CurvatureSymmetries R) (U V W : E) :
    4 * ⟪R V U U, W⟫_ℝ =
      ⟪R (V + W) U U, V + W⟫_ℝ - ⟪R (V - W) U U, V - W⟫_ℝ := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    inner_add_left, inner_sub_left, inner_add_right, inner_sub_right]
  rw [← jacobi_symmetric hR U V W]
  ring

end JacobiEstimate

theorem OMA.solution : type_of% @OMA.S_mo_430216.main := by
  open OMA.S_mo_430216 JacobiEstimate in
  open scoped InnerProductSpace in
  intro E _ _ _ R k r hR hk hsec U V Vpp hU hV hJacobi
  refine ⟨by rw [hJacobi, norm_neg], ?_⟩
  let A := R V U U
  by_cases hA : A = 0
  · change ‖A‖ ≤ k * r^2
    rw [hA, norm_zero]
    positivity
  have hn : 0 < ‖A‖ := norm_pos_iff.mpr hA
  let W := (‖A‖⁻¹ : ℝ) • A
  have hW : ‖W‖ = 1 := by
    dsimp [W]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le),
      inv_mul_cancel₀ hn.ne']
  have hAW : ⟪A, W⟫_ℝ = ‖A‖ := by
    dsimp [W]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hn.ne']
  have hVplus : ‖V + W‖ ≤ 2 := by
    calc
      _ ≤ ‖V‖ + ‖W‖ := norm_add_le _ _
      _ ≤ 2 := by linarith
  have hUU : ‖U‖^2 ≤ r^2 := by
    exact pow_le_pow_left₀ (norm_nonneg U) hU.le 2
  have hquad : ⟪R (V + W) U U, V + W⟫_ℝ ≤ 4 * (k * r^2) := by
    calc
      _ ≤ k * (‖V + W‖^2 * ‖U‖^2 - ⟪V + W, U⟫_ℝ^2) := (hsec _ _).2
      _ ≤ k * (‖V + W‖^2 * ‖U‖^2) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hk
      _ ≤ k * ((2 : ℝ)^2 * r^2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hVplus 2) hUU
            (sq_nonneg _) (sq_nonneg _)) hk
      _ = _ := by ring
  have hp := polarization hR U V W
  change 4 * ⟪A, W⟫_ℝ = _ at hp
  rw [hAW] at hp
  change ‖A‖ ≤ k * r^2
  linarith [hp, hquad, (hsec (V - W) U).1]
