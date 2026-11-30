import OMAStatements.S_mo_407247
import Mathlib

open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_407247.main := by
  rintro ⟨v, hv, _h₁, h₂⟩
  let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let w : ℕ → ℝ → ℝ := fun n x => -iteratedDeriv 2 (v n) x - 2
  change Tendsto (fun n => eLpNorm (w n) 2 μ) atTop (𝓝 0) at h₂
  have hμ : μ Set.univ = 1 := by
    simp [μ]
  have : IsProbabilityMeasure μ := ⟨hμ⟩
  have hd (n m : ℕ) : Differentiable ℝ (iteratedDeriv m (v n)) :=
    (hv n).1.differentiable_iteratedDeriv m (by exact_mod_cast ENat.coe_lt_top m)
  have hcont (n : ℕ) : Continuous (iteratedDeriv 2 (v n)) :=
    (hd n 2).continuous
  have integrable_of_continuous {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ := by
    change IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume
    exact hf.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hw_int (n : ℕ) : Integrable (w n) μ := by
    apply integrable_of_continuous
    change Continuous (fun x => -iteratedDeriv 2 (v n) x - 2)
    exact (hcont n).neg.sub continuous_const
  have hle (n : ℕ) : eLpNorm (w n) 1 μ ≤ eLpNorm (w n) 2 μ :=
    eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (hw_int n).aestronglyMeasurable
  have hL1 : Tendsto (fun n => eLpNorm (w n) 1 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂ (fun _ => bot_le) hle
  have htoReal : Tendsto (fun n => (eLpNorm (w n) 1 μ).toReal) atTop (𝓝 0) := by
    have hz : (0 : ENNReal) ≠ ⊤ := by simp
    have h0 := (ENNReal.tendsto_toReal hz).comp hL1
    rw [ENNReal.toReal_zero] at h0
    exact h0
  have hnorm_bound (n : ℕ) :
      ‖∫ x, w n x ∂μ‖ ≤ (eLpNorm (w n) 1 μ).toReal := by
    calc
      ‖∫ x, w n x ∂μ‖ ≤ ∫ x, ‖w n x‖ ∂μ := norm_integral_le_integral_norm _
      _ = (eLpNorm (w n) 1 μ).toReal := by
        have hnonneg : 0 ≤ ∫ x, ‖w n x‖ ∂μ :=
          integral_nonneg fun _ => norm_nonneg _
        rw [eLpNorm_one_eq_lintegral_enorm,
          ← ofReal_integral_norm_eq_lintegral_enorm (hw_int n),
          ENNReal.toReal_ofReal hnonneg]
  have hnorm : Tendsto (fun n => ‖∫ x, w n x ∂μ‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) hnorm_bound htoReal
  have hInt : Tendsto (fun n => ∫ x, w n x ∂μ) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hzero (n : ℕ) (x : ℝ) (hx : x ∉ Set.Ioo (0 : ℝ) 1) :
      v n =ᶠ[𝓝 x] 0 := by
    apply notMem_tsupport_iff_eventuallyEq.mp
    intro hxts
    exact hx ((hv n).2.2 hxts)
  have hv0 (n : ℕ) : deriv (v n) 0 = 0 := by
    have h := (hzero n 0 (by norm_num)).deriv_eq
    simpa using h
  have hv1 (n : ℕ) : deriv (v n) 1 = 0 := by
    have h := (hzero n 1 (by norm_num)).deriv_eq
    simpa using h
  have hsecond_interval (n : ℕ) :
      ∫ x in (0 : ℝ)..1, iteratedDeriv 2 (v n) x = 0 := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (iteratedDeriv 1 (v n)) (iteratedDeriv 2 (v n) x) x := by
      intro x _
      simpa [iteratedDeriv_succ] using (hd n 1 x).hasDerivAt
    have hint : IntervalIntegrable (iteratedDeriv 2 (v n)) volume 0 1 :=
      (hcont n).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, iteratedDeriv_one, hv1 n, hv0 n, sub_zero]
  have hμ_eq : μ = volume.restrict (Set.Ioc (0 : ℝ) 1) := by
    dsimp [μ]
    exact Measure.restrict_congr_set Ioo_ae_eq_Ioc
  have hsecond_integral (n : ℕ) : ∫ x, iteratedDeriv 2 (v n) x ∂μ = 0 := by
    rw [hμ_eq, ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
    exact hsecond_interval n
  have hIntval (n : ℕ) : ∫ x, w n x ∂μ = -2 := by
    have hi : Integrable (fun x => iteratedDeriv 2 (v n) x) μ :=
      integrable_of_continuous (hcont n)
    have hc : Integrable (fun _ : ℝ => (2 : ℝ)) μ := integrable_const _
    change ∫ x, (-iteratedDeriv 2 (v n) x - 2) ∂μ = -2
    have hneg : Integrable (fun x => -iteratedDeriv 2 (v n) x) μ := hi.neg
    rw [integral_sub hneg hc, integral_neg, hsecond_integral n, integral_const]
    simp [Measure.real, hμ]
  have hconstTendsto : Tendsto (fun _ : ℕ => (-2 : ℝ)) atTop (𝓝 0) := by
    simpa only [hIntval] using hInt
  have hcontra : (0 : ℝ) = -2 :=
    tendsto_nhds_unique hconstTendsto tendsto_const_nhds
  norm_num at hcontra
