import OMAStatements.S_mo_491005

open Matrix
open scoped Matrix.Norms.Operator

theorem OMA.solution : type_of% @OMA.S_mo_491005.main := by
  intro n A B a b c d h δ _ hδ
  let X := (A⁻¹ * B).transpose
  let k : ℝ := 1 + c * d
  let S := (a * d / h ^ 2) • (X ^ 2) + (b * d / h) • X
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := k • 1 - S
  dsimp only
  intro hgap
  have hident : (k • 1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) -
      (a * d / h ^ 2) • (X ^ 2) - (b * d / h) • X = L := sub_sub _ _ _
  rw [hident]
  have hS : ‖S‖ ≤ |a * d / h ^ 2| * ‖X‖ ^ 2 + |b * d / h| * ‖X‖ := by
    dsimp [S]
    apply (norm_add_le _ _).trans
    simp only [norm_smul, Real.norm_eq_abs, add_le_add_iff_right]
    exact mul_le_mul_of_nonneg_left (norm_pow_le X 2) (abs_nonneg _)
  have hg : δ + ‖S‖ ≤ |k| := by
    change _ ≤ |k| at hgap
    linarith
  have hk : 0 < |k| := by linarith [norm_nonneg S]
  have hk0 : k ≠ 0 := abs_pos.mp hk
  have hn : ‖k⁻¹ • S‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, ← div_eq_inv_mul, div_lt_iff₀ hk, one_mul]
    linarith
  have hunitK : IsUnit (algebraMap ℝ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) k) :=
    (isUnit_iff_ne_zero.mpr hk0).map _
  have hunit := hunitK.mul (Units.oneSub _ hn).isUnit
  have he : algebraMap ℝ _ k * (1 - k⁻¹ • S) = L := by
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_sub,
      smul_smul, mul_inv_cancel₀ hk0, one_smul]
  have hu : IsUnit L := by
    rw [← he]
    exact hunit
  refine ⟨hu, (le_div_iff₀ hδ).mpr ?_⟩
  have hmul := L.mul_nonsing_inv (L.isUnit_iff_isUnit_det.mp hu)
  have hex : k • L⁻¹ = 1 + S * L⁻¹ := by
    change (k • 1 - S) * L⁻¹ = 1 at hmul
    rw [sub_mul, smul_mul_assoc, one_mul, sub_eq_iff_eq_add] at hmul
    exact hmul
  have hnorm : |k| * ‖L⁻¹‖ ≤ 1 + ‖S‖ * ‖L⁻¹‖ := by
    calc
      |k| * ‖L⁻¹‖ = ‖k • L⁻¹‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = ‖1 + S * L⁻¹‖ := congrArg norm hex
      _ ≤ ‖(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)‖ + ‖S * L⁻¹‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_one]; exact add_le_add_right (norm_mul_le S L⁻¹) 1
  have hp := mul_le_mul_of_nonneg_right hg (norm_nonneg L⁻¹)
  nlinarith
