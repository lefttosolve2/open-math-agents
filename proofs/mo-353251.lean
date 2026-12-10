import OMAStatements.S_mo_353251

open MeasureTheory Set

namespace OMA.P_mo_353251

lemma factorial_le_rpow (k : ℕ) {α : ℝ} (hα : 1 ≤ α) :
    (k.factorial : ℝ) ≤ (k.factorial : ℝ) ^ α := by
  have h1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos k
  calc (k.factorial : ℝ) = (k.factorial : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (k.factorial : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le h1 hα

lemma summable_besselLike {α : ℝ} (hα : 1 ≤ α) (z : ℝ) :
    Summable (fun k : ℕ => z ^ k / ((k.factorial : ℝ) ^ α)) := by
  have hsum : Summable (fun k : ℕ => |z| ^ k / (k.factorial : ℝ)) :=
    Real.summable_pow_div_factorial |z|
  refine Summable.of_norm_bounded hsum fun k => ?_
  have hpos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hrpos : (0 : ℝ) < (k.factorial : ℝ) ^ α := Real.rpow_pos_of_pos hpos α
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hrpos]
  exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg z) k) hpos (factorial_le_rpow k hα)

lemma besselLike_one (z : ℝ) : OMA.S_mo_353251.besselLike 1 z = Real.exp z := by
  unfold OMA.S_mo_353251.besselLike
  simp_rw [Real.rpow_one]
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

lemma integral_exp_neg_mul_pow (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ k = (k.factorial : ℝ) := by
  have hs : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hG := Real.Gamma_eq_integral hs
  rw [Real.Gamma_nat_eq_factorial k] at hG
  rw [hG]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hsub : ((k : ℝ) + 1) - 1 = (k : ℝ) := by ring
  rw [hsub, Real.rpow_natCast]

lemma integrableOn_exp_neg_mul_pow (k : ℕ) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ k) (Ioi (0 : ℝ)) volume := by
  have hs : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hint := Real.GammaIntegral_convergent hs
  refine hint.congr_fun (fun t ht => ?_) measurableSet_Ioi
  dsimp only
  have hsub : ((k : ℝ) + 1) - 1 = (k : ℝ) := by ring
  rw [hsub, Real.rpow_natCast]

lemma rpow_add_one_factorial (k : ℕ) (α : ℝ) :
    (k.factorial : ℝ) ^ (α + 1) = (k.factorial : ℝ) ^ α * (k.factorial : ℝ) := by
  have hpos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  rw [Real.rpow_add hpos, Real.rpow_one]

lemma integral_besselLike_succ {α : ℝ} (hα : 1 ≤ α) (z : ℝ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-t) * OMA.S_mo_353251.besselLike (α + 1) (z * t) =
      OMA.S_mo_353251.besselLike α z := by
  let g : ℕ → ℝ → ℝ := fun k t =>
    Real.exp (-t) * ((z * t) ^ k / ((k.factorial : ℝ) ^ (α + 1)))
  have h_eq : ∀ t : ℝ,
      Real.exp (-t) * OMA.S_mo_353251.besselLike (α + 1) (z * t) = ∑' k : ℕ, g k t := by
    intro t
    unfold OMA.S_mo_353251.besselLike
    rw [← tsum_mul_left]
  simp_rw [h_eq]
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable (g k) (volume.restrict (Ioi (0 : ℝ))) := by
    intro k
    refine Continuous.aestronglyMeasurable ?_
    exact (Real.continuous_exp.comp continuous_neg).mul
      (((continuous_const.mul continuous_id).pow k).div_const _)
  have hlint : ∀ k : ℕ,
      ∫⁻ t in Ioi (0 : ℝ), ‖g k t‖ₑ ∂volume =
        ENNReal.ofReal (|z| ^ k / ((k.factorial : ℝ) ^ α)) := by
    intro k
    have hpos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    have hrpos : (0 : ℝ) < (k.factorial : ℝ) ^ (α + 1) := Real.rpow_pos_of_pos hpos (α + 1)
    have hconst_nn : (0 : ℝ) ≤ |z| ^ k / ((k.factorial : ℝ) ^ (α + 1)) := by positivity
    have hnorm : ∀ t ∈ Ioi (0 : ℝ),
        ‖g k t‖ = (|z| ^ k / ((k.factorial : ℝ) ^ (α + 1))) * (Real.exp (-t) * t ^ k) := by
      intro t ht
      have htpos : (0 : ℝ) < t := ht
      simp only [g, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
        abs_of_pos (Real.exp_pos (-t)), abs_of_pos hrpos, abs_of_pos htpos]
      ring
    have h_ae : (fun t => ‖g k t‖ₑ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        (fun t => ENNReal.ofReal ((|z| ^ k / ((k.factorial : ℝ) ^ (α + 1))) * (Real.exp (-t) * t ^ k))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [← ofReal_norm, hnorm t ht]
    rw [lintegral_congr_ae h_ae]
    have hint_k : IntegrableOn
        (fun t : ℝ => (|z| ^ k / ((k.factorial : ℝ) ^ (α + 1))) * (Real.exp (-t) * t ^ k))
        (Ioi (0 : ℝ)) volume :=
      (integrableOn_exp_neg_mul_pow k).const_mul _
    have hnn_k : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        (fun t : ℝ => (|z| ^ k / ((k.factorial : ℝ) ^ (α + 1))) * (Real.exp (-t) * t ^ k)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htpos : (0 : ℝ) ≤ t := le_of_lt ht
      positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k hnn_k]
    rw [integral_const_mul, integral_exp_neg_mul_pow k, rpow_add_one_factorial k α]
    have hne : (k.factorial : ℝ) ≠ 0 := ne_of_gt hpos
    congr 1
    field_simp [hne]
  have hne_top : (∑' k : ℕ, ∫⁻ t in Ioi (0 : ℝ), ‖g k t‖ₑ ∂volume) ≠ ⊤ := by
    simp_rw [hlint]
    rw [← ENNReal.ofReal_tsum_of_nonneg]
    · exact ENNReal.ofReal_ne_top
    · intro k
      have hpos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
      have hrpos : (0 : ℝ) < (k.factorial : ℝ) ^ α := Real.rpow_pos_of_pos hpos α
      positivity
    · exact summable_besselLike hα |z|
  rw [MeasureTheory.integral_tsum hmeas hne_top]
  unfold OMA.S_mo_353251.besselLike
  congr 1
  ext k
  have hpos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hne : (k.factorial : ℝ) ≠ 0 := ne_of_gt hpos
  have hrew : ∀ t : ℝ, g k t = (z ^ k / ((k.factorial : ℝ) ^ (α + 1))) * (Real.exp (-t) * t ^ k) := by
    intro t
    simp only [g, mul_pow]
    ring
  simp_rw [hrew]
  rw [integral_const_mul, integral_exp_neg_mul_pow k, rpow_add_one_factorial k α]
  field_simp [hne]

end OMA.P_mo_353251

theorem OMA.solution : type_of% @OMA.S_mo_353251.main :=
  ⟨fun _ hα z => OMA.P_mo_353251.summable_besselLike hα z,
   fun z => OMA.P_mo_353251.besselLike_one z,
   fun _ hα z => OMA.P_mo_353251.integral_besselLike_succ hα z⟩
