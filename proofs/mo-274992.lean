import OMAStatements.S_mo_274992

namespace OMA.P_mo_274992

open OMA.S_mo_274992 Set MeasureTheory
open scoped ZeroAtInfty

theorem solution : type_of% @OMA.S_mo_274992.main := by
  intro K a b r hr0 hr1 hb_int hK_int herr f g hf hg hf_ne
  -- Functional λ(h) = ∫ p in Ioi 0, b p * h p
  let lam : C₀(ℝ, ℝ) → ℝ := fun h => ∫ p in Ioi (0 : ℝ), b p * h p
  -- Helper: b * h and K q * h are integrable on Ioi 0 for any h ∈ C₀(ℝ, ℝ)!
  have hmul_int : ∀ (φ : ℝ → ℝ) (h : C₀(ℝ, ℝ)), IntegrableOn φ (Ioi (0 : ℝ)) →
      IntegrableOn (fun p => φ p * h p) (Ioi (0 : ℝ)) := by
    intro φ h hφ
    refine Integrable.mono' (hφ.norm.const_mul ‖h‖)
      (hφ.aestronglyMeasurable.mul h.continuous.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm ‖h‖]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using h.toBCF.norm_coe_le_norm p)
      (abs_nonneg _)
  -- Key lemma: if fixed K h and lam h = 0, then h = 0!
  have hzero : ∀ h : C₀(ℝ, ℝ), fixed K h → lam h = 0 → h = 0 := by
    intro h hh hlam
    have hpt : ∀ q : ℝ, ‖h q‖ ≤ r * ‖h‖ := by
      intro q
      have h1 : h q = ∫ p in Ioi (0 : ℝ), (K q p - a q * b p) * h p := by
        have hK_h : IntegrableOn (fun p => K q p * h p) (Ioi (0 : ℝ)) := hmul_int (K q) h (hK_int q)
        have hab_h : IntegrableOn (fun p => (a q * b p) * h p) (Ioi (0 : ℝ)) := by
          have : (fun p => (a q * b p) * h p) = fun p => a q * (b p * h p) := by
            ext p; ring
          rw [this]
          exact (hmul_int b h hb_int).const_mul (a q)
        have hsub : (fun p => (K q p - a q * b p) * h p) =
            fun p => K q p * h p - (a q * b p) * h p := by ext p; ring
        rw [hsub, integral_sub hK_h hab_h, hh q]
        have h2 : (∫ p in Ioi (0 : ℝ), (a q * b p) * h p) = a q * lam h := by
          have : (fun p => (a q * b p) * h p) = fun p => a q * (b p * h p) := by ext p; ring
          rw [this, integral_const_mul]
        rw [h2, hlam, mul_zero, sub_zero]
      rw [h1]
      have hint_err : IntegrableOn (fun p => |K q p - a q * b p|) (Ioi (0 : ℝ)) :=
        ((hK_int q).sub (hb_int.const_mul (a q))).norm
      calc ‖∫ p in Ioi (0 : ℝ), (K q p - a q * b p) * h p‖
          ≤ ∫ p in Ioi (0 : ℝ), ‖(K q p - a q * b p) * h p‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ p in Ioi (0 : ℝ), |K q p - a q * b p| * ‖h‖ := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (hint_err.mul_const ‖h‖) (Filter.Eventually.of_forall fun p => ?_)
            dsimp only
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left
              (by simpa [Real.norm_eq_abs] using h.toBCF.norm_coe_le_norm p) (abs_nonneg _)
        _ = (∫ p in Ioi (0 : ℝ), |K q p - a q * b p|) * ‖h‖ := integral_mul_const _ _
        _ ≤ r * ‖h‖ := mul_le_mul_of_nonneg_right (herr q) (norm_nonneg h)
    have hnorm_le : ‖h‖ ≤ r * ‖h‖ := by
      change ‖h.toBCF‖ ≤ r * ‖h‖
      rw [BoundedContinuousFunction.norm_le (mul_nonneg hr0 (norm_nonneg h))]
      exact hpt
    have hnorm0 : ‖h‖ = 0 := by nlinarith [norm_nonneg h]
    exact norm_eq_zero.mp hnorm0
  -- Since f ≠ 0 and fixed K f, lam f ≠ 0!
  have hlam_f : lam f ≠ 0 := fun h0 => hf_ne (hzero f hf h0)
  let c : ℝ := lam g / lam f
  refine ⟨c, ?_⟩
  let h : C₀(ℝ, ℝ) := g - c • f
  have hh_fixed : fixed K h := by
    intro q
    have h1 : (fun p => K q p * h p) = fun p => K q p * g p - c * (K q p * f p) := by
      ext p; simp [h]; ring
    rw [h1, integral_sub (hmul_int (K q) g (hK_int q)) ((hmul_int (K q) f (hK_int q)).const_mul c),
      integral_const_mul, hg q, hf q]
    simp [h]
  have hh_lam : lam h = 0 := by
    dsimp only [lam]
    have h1 : (fun p => b p * h p) = fun p => b p * g p - c * (b p * f p) := by
      ext p; simp [h]; ring
    rw [h1, integral_sub (hmul_int b g hb_int) ((hmul_int b f hb_int).const_mul c),
      integral_const_mul]
    change lam g - c * lam f = 0
    dsimp only [c]
    field_simp [hlam_f]
    ring
  exact sub_eq_zero.mp (hzero h hh_fixed hh_lam)

end OMA.P_mo_274992

theorem OMA.solution : type_of% @OMA.S_mo_274992.main :=
  OMA.P_mo_274992.solution
