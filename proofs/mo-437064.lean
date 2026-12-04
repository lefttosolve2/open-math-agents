import OMAStatements.S_mo_437064

namespace OMA.P_mo_437064

open OMA.S_mo_437064 Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

private lemma gaussianPDF_prod_eq {v : ℝ≥0} (hv : v ≠ 0) (d x : ℝ) :
    gaussianPDF 0 v x * gaussianPDF 0 v (x + d) =
      gaussianPDF 0 (2 * v) d * gaussianPDF (-d / 2) (v / 2) x := by
  simp only [gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_div]
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsqrt : (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ =
      (Real.sqrt (2 * Real.pi * (2 * (v : ℝ))))⁻¹ * (Real.sqrt (2 * Real.pi * ((v : ℝ) / 2)))⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 2
    ring
  have hexp : Real.exp (-(x ^ 2) / (2 * (v : ℝ))) * Real.exp (-((x + d) ^ 2) / (2 * (v : ℝ))) =
      Real.exp (-(d ^ 2) / (2 * (2 * (v : ℝ)))) *
        Real.exp (-((x - -d / 2) ^ 2) / (2 * ((v : ℝ) / 2))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp [hv_pos.ne']
    ring
  calc (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x ^ 2) / (2 * (v : ℝ))) *
        ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-((x + d) ^ 2) / (2 * (v : ℝ))))
      = ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹) *
        (Real.exp (-(x ^ 2) / (2 * (v : ℝ))) * Real.exp (-((x + d) ^ 2) / (2 * (v : ℝ)))) := by ring
    _ = ((Real.sqrt (2 * Real.pi * (2 * (v : ℝ))))⁻¹ * (Real.sqrt (2 * Real.pi * ((v : ℝ) / 2)))⁻¹) *
        (Real.exp (-(d ^ 2) / (2 * (2 * (v : ℝ)))) *
          Real.exp (-((x - -d / 2) ^ 2) / (2 * ((v : ℝ) / 2)))) := by rw [hsqrt, hexp]
    _ = (Real.sqrt (2 * Real.pi * (2 * (v : ℝ))))⁻¹ * Real.exp (-(d ^ 2) / (2 * (2 * (v : ℝ)))) *
        ((Real.sqrt (2 * Real.pi * ((v : ℝ) / 2)))⁻¹ *
          Real.exp (-((x - -d / 2) ^ 2) / (2 * ((v : ℝ) / 2)))) := by ring

theorem solution : type_of% @OMA.S_mo_437064.main := by
  intro v hv r d
  have hv2 : v / 2 ≠ 0 := div_ne_zero hv (by norm_num)
  let ν : Measure ℝ := gaussianReal (-d / 2) (v / 2)
  let C : ℝ≥0∞ := (r + 1 : ℕ) * gaussianPDF 0 (2 * v) d
  let f : ℝ → ℝ≥0∞ := fun x => S_mo_437064.cdf v (x + d) ^ r
  have hf_le1 : ∀ x : ℝ, f x ≤ 1 := fun x => by
    have hcdf : S_mo_437064.cdf v (x + d) ≤ 1 := by
      dsimp only [S_mo_437064.cdf]
      exact (measure_mono (Set.subset_univ _)).trans (le_of_eq measure_univ)
    exact pow_le_one₀ bot_le hcdf
  have hconv : S_mo_437064.convolution v r d = C * ∫⁻ x, f x ∂ν := by
    dsimp only [S_mo_437064.convolution, ν, C, f]
    rw [gaussianReal_of_var_ne_zero (-d / 2) hv2]
    have hmeas_f : Measurable (fun x : ℝ => S_mo_437064.cdf v (x + d) ^ r) := by
      have hmono : Monotone (fun x : ℝ => S_mo_437064.cdf v (x + d)) := fun a b hab =>
        measure_mono (Iic_subset_Iic.mpr (by linarith))
      exact hmono.measurable.pow_const r
    rw [lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF _ _) hmeas_f]
    rw [← lintegral_const_mul _ ((measurable_gaussianPDF _ _).mul hmeas_f)]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply]
    have h := gaussianPDF_prod_eq hv d x
    calc gaussianPDF 0 v x * ((r + 1 : ℕ) * gaussianPDF 0 v (x + d) * S_mo_437064.cdf v (x + d) ^ r)
        = (r + 1 : ℕ) * (gaussianPDF 0 v x * gaussianPDF 0 v (x + d)) * S_mo_437064.cdf v (x + d) ^ r := by ring
      _ = (r + 1 : ℕ) * (gaussianPDF 0 (2 * v) d * gaussianPDF (-d / 2) (v / 2) x) *
            S_mo_437064.cdf v (x + d) ^ r := by rw [h]
      _ = (r + 1 : ℕ) * gaussianPDF 0 (2 * v) d *
            (gaussianPDF (-d / 2) (v / 2) x * S_mo_437064.cdf v (x + d) ^ r) := by ring
  refine ⟨hconv, fun S hS => ?_⟩
  have hsplit : ∫⁻ x, f x ∂ν = (∫⁻ x in S, f x ∂ν) + ∫⁻ x in Sᶜ, f x ∂ν :=
    (lintegral_add_compl f hS).symm
  constructor
  · rw [hconv, hsplit, mul_add]
    exact le_self_add
  · rw [hconv, hsplit, mul_add]
    gcongr
    calc ∫⁻ x in Sᶜ, f x ∂ν
        ≤ ∫⁻ _x in Sᶜ, (1 : ℝ≥0∞) ∂ν := setLIntegral_mono' hS.compl fun x _ => hf_le1 x
      _ = ν Sᶜ := by simp

end OMA.P_mo_437064

theorem OMA.solution : type_of% @OMA.S_mo_437064.main :=
  OMA.P_mo_437064.solution
