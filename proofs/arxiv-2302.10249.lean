import OMAStatements.S_arxiv_2302_10249

namespace OMA.X_arxiv_2302_10249
open MeasureTheory OMA.S_arxiv_2302_10249
open scoped ENNReal

theorem moment_ne_zero {α : Type} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (q : ℝ) (hq : 0 < q) :
    renyiMoment q μ ν ≠ 0 := by
  unfold renyiMoment
  split_ifs with h
  · intro h0
    have hae : (fun x => μ.rnDeriv ν x ^ q) =ᵐ[ν] 0 :=
      (lintegral_eq_zero_iff' ((Measure.measurable_rnDeriv μ ν).pow_const q).aemeasurable).mp h0
    have hae2 : μ.rnDeriv ν =ᵐ[ν] 0 := by
      filter_upwards [hae, Measure.rnDeriv_lt_top μ ν] with x hx hlt
      simp only [Pi.zero_apply, ENNReal.rpow_eq_zero_iff] at hx
      rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1
      · exact absurd h1 hlt.ne
    have hμ : μ = 0 := by
      rw [← Measure.withDensity_rnDeriv_eq μ ν h, withDensity_congr_ae hae2]
      simp
    have := measure_univ (μ := μ)
    rw [hμ] at this
    simp at this
  · exact ENNReal.top_ne_zero

theorem key {α : Type} [MeasurableSpace α] (μ ν π : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure π]
    (q l : ℝ) (hq : 1 < q) (hl0 : 0 < l) (hl1 : l < 1) :
    renyiMoment q μ π ≤
      renyiMoment (q / l) μ ν ^ l * renyiMoment ((q - l) / (1 - l)) ν π ^ (1 - l) := by
  have hA := moment_ne_zero μ ν (q / l) (by positivity)
  have hB := moment_ne_zero ν π ((q - l) / (1 - l)) (div_pos (by linarith) (by linarith))
  by_cases hμν : μ ≪ ν
  swap
  · have : renyiMoment (q / l) μ ν = ⊤ := by simp [renyiMoment, hμν]
    rw [this, ENNReal.top_rpow_of_pos hl0, ENNReal.top_mul]
    · exact le_top
    · rw [Ne, ENNReal.rpow_eq_zero_iff]; push Not
      exact ⟨fun h => absurd h hB, fun _ => by linarith⟩
  by_cases hνπ : ν ≪ π
  swap
  · have : renyiMoment ((q - l) / (1 - l)) ν π = ⊤ := by simp [renyiMoment, hνπ]
    rw [this, ENNReal.top_rpow_of_pos (by linarith), ENNReal.mul_top]
    · exact le_top
    · rw [Ne, ENNReal.rpow_eq_zero_iff]; push Not
      exact ⟨fun h => absurd h hA, fun _ => by positivity⟩
  have hμπ : μ ≪ π := hμν.trans hνπ
  set f := μ.rnDeriv ν with hf
  set g := ν.rnDeriv π with hg
  have fm : Measurable f := Measure.measurable_rnDeriv μ ν
  have gm : Measurable g := Measure.measurable_rnDeriv ν π
  have e1 : renyiMoment q μ π = ∫⁻ x, g x * (f x ^ q * g x ^ (q - 1)) ∂π := by
    simp only [renyiMoment, hμπ, if_true]
    apply lintegral_congr_ae
    filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := π) hμν] with x hx
    rw [← hx]
    simp only [Pi.mul_apply]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith : (0:ℝ) ≤ q)]
    have : g x ^ q = g x ^ (q - 1) * g x ^ (1 : ℝ) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num)]; ring_nf
    rw [this, ENNReal.rpow_one]; ring
  have e2 : ∫⁻ x, g x * (f x ^ q * g x ^ (q - 1)) ∂π = ∫⁻ x, f x ^ q * g x ^ (q - 1) ∂ν :=
    lintegral_rnDeriv_mul hνπ ((fm.pow_const _).mul (gm.pow_const _)).aemeasurable
  have hH : (l⁻¹).HolderConjugate (1 - l)⁻¹ :=
    Real.HolderConjugate.inv_inv hl0 (by linarith) (by ring)
  have e3 := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hH (fm.pow_const q).aemeasurable
    (gm.pow_const (q - 1)).aemeasurable
  have eA : ∫⁻ x, (f x ^ q) ^ l⁻¹ ∂ν = renyiMoment (q / l) μ ν := by
    simp only [renyiMoment, hμν, if_true]
    apply lintegral_congr; intro x
    rw [← ENNReal.rpow_mul]; rfl
  have eB : ∫⁻ x, (g x ^ (q - 1)) ^ (1 - l)⁻¹ ∂ν = renyiMoment ((q - l) / (1 - l)) ν π := by
    simp only [renyiMoment, hνπ, if_true]
    rw [← lintegral_rnDeriv_mul hνπ ((gm.pow_const _).pow_const _).aemeasurable]
    apply lintegral_congr; intro x
    rw [← ENNReal.rpow_mul]
    have : g x * g x ^ ((q - 1) * (1 - l)⁻¹) = g x ^ ((1 : ℝ) + (q - 1) * (1 - l)⁻¹) := by
      rw [ENNReal.rpow_add_of_nonneg _ _ (by norm_num)
        (mul_nonneg (by linarith) (inv_nonneg.mpr (by linarith))), ENNReal.rpow_one]
    rw [this]
    congr 1
    have hi : (1 - l) * (1 - l)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
    linear_combination (-1 : ℝ) * hi
  rw [e1, e2]
  refine le_trans (by simpa only [Pi.mul_apply] using e3) ?_
  rw [eA, eB]
  simp only [one_div, inv_inv]
  exact le_rfl

end OMA.X_arxiv_2302_10249

open OMA.X_arxiv_2302_10249 OMA.S_arxiv_2302_10249 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_10249.main := by
  intro α _ μ ν π _ _ _ q l hq hl0 hl1
  have hlog : ENNReal.log (renyiMoment q μ π) ≤
      (l : EReal) * ENNReal.log (renyiMoment (q / l) μ ν) +
        ((1 - l : ℝ) : EReal) * ENNReal.log (renyiMoment ((q - l) / (1 - l)) ν π) := by
    calc ENNReal.log (renyiMoment q μ π)
        ≤ ENNReal.log (renyiMoment (q / l) μ ν ^ l *
            renyiMoment ((q - l) / (1 - l)) ν π ^ (1 - l)) :=
          ENNReal.log_le_log (key μ ν π q l hq hl0 hl1)
      _ = _ := by rw [ENNReal.log_mul_add, ENNReal.log_rpow, ENNReal.log_rpow]
  have hc : (0 : ℝ) < (q - 1)⁻¹ := inv_pos.mpr (by linarith)
  have c1 : (q - l) / (q - 1) * (q / l - 1)⁻¹ = (q - 1)⁻¹ * l := by
    have h1 : q - 1 ≠ 0 := by linarith
    have h2 : q - l ≠ 0 := by linarith
    have h3 : l ≠ 0 := hl0.ne'
    rw [show q / l - 1 = (q - l) / l by field_simp]
    field_simp
  have c2 : ((q - l) / (1 - l) - 1)⁻¹ = (q - 1)⁻¹ * (1 - l) := by
    have h1 : q - 1 ≠ 0 := by linarith
    have h3 : 1 - l ≠ 0 := by linarith
    rw [show (q - l) / (1 - l) - 1 = (q - 1) / (1 - l) by field_simp; ring]
    field_simp
  unfold renyi
  calc (((q - 1)⁻¹ : ℝ) : EReal) * ENNReal.log (renyiMoment q μ π)
      ≤ (((q - 1)⁻¹ : ℝ) : EReal) * ((l : EReal) * ENNReal.log (renyiMoment (q / l) μ ν) +
        ((1 - l : ℝ) : EReal) * ENNReal.log (renyiMoment ((q - l) / (1 - l)) ν π)) :=
        mul_le_mul_of_nonneg_left hlog (by exact_mod_cast hc.le)
    _ = (((q - 1)⁻¹ * l : ℝ) : EReal) * ENNReal.log (renyiMoment (q / l) μ ν) +
        (((q - 1)⁻¹ * (1 - l) : ℝ) : EReal) *
          ENNReal.log (renyiMoment ((q - l) / (1 - l)) ν π) := by
        rw [EReal.left_distrib_of_nonneg_of_ne_top (by exact_mod_cast hc.le) (EReal.coe_ne_top _),
          ← mul_assoc, ← mul_assoc, ← EReal.coe_mul, ← EReal.coe_mul]
    _ = _ := by
        rw [← mul_assoc, ← EReal.coe_mul, c1, c2]
