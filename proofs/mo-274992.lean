import OMAStatements.S_mo_274992

open Filter Set MeasureTheory OMA.S_mo_274992
open scoped ZeroAtInfty

namespace OMA.X_mo_274992

lemma integrable_mul (h : C₀(ℝ, ℝ)) {l : ℝ → ℝ} (hl : IntegrableOn l (Ioi 0)) :
    IntegrableOn (fun p => l p * h p) (Ioi 0) :=
  hl.mul_bdd h.continuous.aestronglyMeasurable
    (Eventually.of_forall fun p => h.toBCF.norm_coe_le_norm p)

lemma integral_sub_smul (g f : C₀(ℝ, ℝ)) (c : ℝ) {l : ℝ → ℝ}
    (hl : IntegrableOn l (Ioi 0)) :
    (∫ p in Ioi (0 : ℝ), l p * (g - c • f) p) =
      (∫ p in Ioi (0 : ℝ), l p * g p) - c * (∫ p in Ioi (0 : ℝ), l p * f p) := by
  change (∫ p in Ioi (0 : ℝ), l p * (g p - c * f p)) = _
  simp_rw [mul_sub, mul_left_comm (l _) c]
  rw [integral_sub (integrable_mul g hl) ((integrable_mul f hl).const_mul c),
    integral_const_mul]

end OMA.X_mo_274992

open OMA.X_mo_274992

theorem OMA.solution : type_of% @OMA.S_mo_274992.main := by
  intro K a b r hr₀ hr hb hK herr f g hf hg hf0
  have hz : ∀ h : C₀(ℝ, ℝ), fixed K h →
      (∫ p in Ioi (0 : ℝ), b p * h p) = 0 → h = 0 := by
    intro h hfix hzero
    have hnorm : ‖h.toBCF‖ ≤ r * ‖h.toBCF‖ := by
      apply (BoundedContinuousFunction.norm_le (mul_nonneg hr₀ (norm_nonneg _))).mpr
      intro q
      let l := fun p => K q p - a q * b p
      have hl : IntegrableOn l (Ioi 0) := (hK q).sub (hb.const_mul (a q))
      have hq : (∫ p in Ioi (0 : ℝ), l p * h p) = h q := by
        dsimp only [l]
        simp_rw [sub_mul, mul_assoc]
        rw [integral_sub (integrable_mul h (hK q)) ((integrable_mul h hb).const_mul (a q)),
          integral_const_mul, hfix q, hzero, mul_zero, sub_zero]
      change ‖h q‖ ≤ _
      rw [← hq]
      calc
        _ ≤ ∫ p in Ioi (0 : ℝ), ‖l p * h p‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ p in Ioi (0 : ℝ), ‖l p‖ * ‖h.toBCF‖ := by
          apply integral_mono (integrable_mul h hl).norm (hl.norm.mul_const _)
          intro p
          change ‖l p * h p‖ ≤ ‖l p‖ * ‖h.toBCF‖
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (h.toBCF.norm_coe_le_norm p) (norm_nonneg _)
        _ ≤ r * ‖h.toBCF‖ := by
          rw [integral_mul_const]
          exact mul_le_mul_of_nonneg_right (by simpa [l, Real.norm_eq_abs] using herr q) (norm_nonneg _)
    have hnorm0 : ‖h.toBCF‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖h.toBCF‖ := (norm_nonneg _).lt_of_ne (Ne.symm hne)
      exact hr.not_ge (le_of_mul_le_mul_right (by simpa using hnorm) hpos)
    exact (ZeroAtInftyContinuousMap.toBCF_injective ℝ ℝ) (norm_eq_zero.mp hnorm0)
  have hfn : (∫ p in Ioi (0 : ℝ), b p * f p) ≠ 0 := fun h => hf0 (hz f hf h)
  let c := (∫ p in Ioi (0 : ℝ), b p * g p) / (∫ p in Ioi (0 : ℝ), b p * f p)
  refine ⟨c, sub_eq_zero.mp (hz (g - c • f) ?_ ?_)⟩
  · intro q
    rw [integral_sub_smul g f c (hK q), hg q, hf q]
    rfl
  · rw [integral_sub_smul g f c hb, div_mul_cancel₀ _ hfn, sub_self]
