import OMAStatements.S_mo_274992

open Set MeasureTheory OMA.S_mo_274992
open scoped ZeroAtInfty

theorem OMA.solution : type_of% @OMA.S_mo_274992.main := by
  intro K a b r hr hr1 hb hK hrow
  let μ := volume.restrict (Ioi (0 : ℝ))
  have norm_f (u : C₀(ℝ, ℝ)) (p : ℝ) : ‖u p‖ ≤ ‖u‖ := by
    simpa [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using u.toBCF.norm_coe_le_norm p
  have hint (w : ℝ → ℝ) (hw : Integrable w μ) (u : C₀(ℝ, ℝ)) :
      Integrable (fun p => w p * u p) μ :=
    hw.mul_bdd u.continuous.aestronglyMeasurable (Filter.Eventually.of_forall (norm_f u))
  let L (u : C₀(ℝ, ℝ)) : ℝ := ∫ p, b p * u p ∂μ
  have hzero (u : C₀(ℝ, ℝ)) (hu : fixed K u) (hLu : L u = 0) : u = 0 := by
    have hnorm (q : ℝ) : ‖u q‖ ≤ r * ‖u‖ := by
      let E (p : ℝ) := K q p - a q * b p
      have hE : Integrable E μ := (hK q).sub (hb.const_mul (a q))
      have heq : (∫ p, E p * u p ∂μ) = u q := by
        simp only [E, sub_mul, mul_assoc]
        rw [integral_sub (hint _ (hK q) u) ((hint b hb u).const_mul (a q)), integral_const_mul]
        change (∫ p, K q p * u p ∂μ) - a q * L u = u q
        rw [hLu, mul_zero, sub_zero]
        exact hu q
      rw [← heq]
      refine (norm_integral_le_of_norm_le (hE.norm.mul_const ‖u‖)
        (Filter.Eventually.of_forall fun p => ?_)).trans ?_
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_f u p) (norm_nonneg _)
      · rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right (hrow q) (norm_nonneg _)
    have hn := (BoundedContinuousFunction.norm_le (f := u.toBCF) (mul_nonneg hr (norm_nonneg u))).mpr hnorm
    rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] at hn
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg u])
  intro f g hf hg hne
  have hfL : L f ≠ 0 := fun h => hne (hzero f hf h)
  let c := L g / L f
  let u := g - c • f
  have hu : fixed K u := by
    intro q
    change (∫ p, K q p * (g p - c * f p) ∂μ) = g q - c * f q
    simp_rw [mul_sub, mul_left_comm (K q _) c]
    rw [integral_sub (hint _ (hK q) g) ((hint _ (hK q) f).const_mul c),
      integral_const_mul, hg q, hf q]
  have hLu : L u = 0 := by
    change (∫ p, b p * (g p - c * f p) ∂μ) = 0
    simp_rw [mul_sub, mul_left_comm (b _) c]
    rw [integral_sub (hint b hb g) ((hint b hb f).const_mul c), integral_const_mul]
    change L g - c * L f = 0
    rw [div_mul_cancel₀ _ hfL, sub_self]
  exact ⟨c, sub_eq_zero.mp (hzero u hu hLu)⟩
