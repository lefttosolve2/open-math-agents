import OMAStatements.S_mo_274992
import Mathlib

open Set MeasureTheory
open scoped ZeroAtInfty

theorem OMA.solution : type_of% @OMA.S_mo_274992.main := by
  intro K a b r hr0 hr1 hb hK hKr f g hf hg hf0
  have hint : ∀ (φ : ℝ → ℝ) (u : C₀(ℝ, ℝ)), IntegrableOn φ (Ioi (0 : ℝ)) →
      IntegrableOn (fun p => φ p * u p) (Ioi (0 : ℝ)) := by
    intro φ u hφ
    exact Integrable.mul_bdd (c := ‖u.toBCF‖) hφ u.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => u.toBCF.norm_coe_le_norm x)
  have key : ∀ u : C₀(ℝ, ℝ), (∀ q : ℝ, (∫ p in Ioi (0 : ℝ), K q p * u p) = u q) →
      (∫ p in Ioi (0 : ℝ), b p * u p) = 0 → u = 0 := by
    intro u hu hbu
    have hN : ∀ x, |u x| ≤ ‖u.toBCF‖ := fun x => by
      have h1 := u.toBCF.norm_coe_le_norm x
      rw [Real.norm_eq_abs] at h1
      exact h1
    have hle : ‖u.toBCF‖ ≤ r * ‖u.toBCF‖ := by
      rw [BoundedContinuousFunction.norm_le (mul_nonneg hr0 (norm_nonneg _))]
      intro q
      have hd : IntegrableOn (fun p => K q p - a q * b p) (Ioi (0 : ℝ)) :=
        (hK q).sub (hb.const_mul (a q))
      have e : (∫ p in Ioi (0 : ℝ), (K q p - a q * b p) * u p) = u q := by
        have h2 : (fun p => (K q p - a q * b p) * u p)
            = fun p => K q p * u p - a q * (b p * u p) := by
          funext p; ring
        rw [h2, integral_sub (hint _ u (hK q)) ((hint _ u hb).const_mul _),
          integral_const_mul, hu q, hbu]
        ring
      have hbound : ‖∫ p in Ioi (0 : ℝ), (K q p - a q * b p) * u p‖
          ≤ ∫ p in Ioi (0 : ℝ), |K q p - a q * b p| * ‖u.toBCF‖ := by
        apply norm_integral_le_of_norm_le (hd.abs.mul_const _)
        exact Filter.Eventually.of_forall fun p => by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hN p) (abs_nonneg _)
      rw [integral_mul_const, e] at hbound
      calc ‖u.toBCF q‖ = ‖u q‖ := rfl
        _ ≤ (∫ p in Ioi (0 : ℝ), |K q p - a q * b p|) * ‖u.toBCF‖ := hbound
        _ ≤ r * ‖u.toBCF‖ := mul_le_mul_of_nonneg_right (hKr q) (norm_nonneg _)
    have hN0 : ‖u.toBCF‖ ≤ 0 := by nlinarith [norm_nonneg u.toBCF]
    ext x
    have h3 := (hN x).trans hN0
    simpa using abs_nonpos_iff.1 h3
  have hβ : ∀ βf βg : ℝ, βf = (∫ p in Ioi (0 : ℝ), b p * f p) →
      βg = (∫ p in Ioi (0 : ℝ), b p * g p) → βg • f - βf • g = 0 := by
    intro βf βg hβf hβg
    apply key
    · intro q
      have h2 : (fun p => K q p * (βg • f - βf • g) p)
          = fun p => βg * (K q p * f p) - βf * (K q p * g p) := by
        funext p
        simp only [ZeroAtInftyContinuousMap.sub_apply, ZeroAtInftyContinuousMap.smul_apply,
          smul_eq_mul]
        ring
      rw [h2, integral_sub ((hint _ f (hK q)).const_mul _) ((hint _ g (hK q)).const_mul _),
        integral_const_mul, integral_const_mul, hf q, hg q]
      simp only [ZeroAtInftyContinuousMap.sub_apply, ZeroAtInftyContinuousMap.smul_apply,
        smul_eq_mul]
    · have h2 : (fun p => b p * (βg • f - βf • g) p)
          = fun p => βg * (b p * f p) - βf * (b p * g p) := by
        funext p
        simp only [ZeroAtInftyContinuousMap.sub_apply, ZeroAtInftyContinuousMap.smul_apply,
          smul_eq_mul]
        ring
      rw [h2, integral_sub ((hint _ f hb).const_mul _) ((hint _ g hb).const_mul _),
        integral_const_mul, integral_const_mul, ← hβf, ← hβg]
      ring
  have hh := hβ _ _ rfl rfl
  by_cases h0 : (∫ p in Ioi (0 : ℝ), b p * f p) = 0
  · exact absurd (key f hf h0) hf0
  · refine ⟨(∫ p in Ioi (0 : ℝ), b p * g p) / (∫ p in Ioi (0 : ℝ), b p * f p), ?_⟩
    have h2 := (sub_eq_zero.1 hh).symm
    rw [div_eq_inv_mul, mul_smul, ← h2, smul_smul, inv_mul_cancel₀ h0, one_smul]
