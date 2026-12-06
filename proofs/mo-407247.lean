import OMAStatements.S_mo_407247

open MeasureTheory Filter Topology

lemma OMA.aux_int (v : ℝ → ℝ) (hv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v)
    (hs : tsupport v ⊆ Set.Ioo (0 : ℝ) 1) :
    ∫ x in Set.Ioo (0:ℝ) 1, iteratedDeriv 2 v x = 0 := by
  have h2 : iteratedDeriv 2 v = deriv (deriv v) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd : Differentiable ℝ (deriv v) := by
    have := (hv.iterate_deriv 1).differentiable (by simp)
    simpa using this
  have hc : Continuous (deriv (deriv v)) := by
    have := hv.continuous_iteratedDeriv 2 (WithTop.coe_le_coe.mpr (le_top : ((2:ℕ):ℕ∞) ≤ ⊤))
    rwa [h2] at this
  rw [h2, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hd x)
      (hc.intervalIntegrable _ _)]
  have h0 : ∀ y : ℝ, y ∉ Set.Ioo (0:ℝ) 1 → deriv v y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport (fun h => hy (hs (tsupport_deriv_subset h)))
  rw [h0 1 (by simp), h0 0 (by simp), sub_zero]

theorem OMA.solution : type_of% @OMA.S_mo_407247.main := by
  rintro ⟨v, hv, -, h⟩
  set μ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have key : ∀ n, (2 : ENNReal) ≤ eLpNorm (fun x => - iteratedDeriv 2 (v n) x - 2) 2 μ := by
    intro n
    obtain ⟨hc, -, hs⟩ := hv n
    have hcont : Continuous (iteratedDeriv 2 (v n)) :=
      hc.continuous_iteratedDeriv 2 (WithTop.coe_le_coe.mpr (le_top : ((2:ℕ):ℕ∞) ≤ ⊤))
    have hint : Integrable (iteratedDeriv 2 (v n)) μ :=
      (hcont.continuousOn).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hI : ∫ x, (- iteratedDeriv 2 (v n) x - 2) ∂μ = -2 := by
      have e1 := integral_sub (hint.neg) (integrable_const (2:ℝ) (μ := μ))
      have e2 : ∫ x, iteratedDeriv 2 (v n) x ∂μ = 0 := OMA.aux_int _ hc hs
      simp only [Pi.neg_apply] at e1
      rw [e1, integral_neg, e2]
      simp
    calc (2 : ENNReal) = ‖∫ x, (- iteratedDeriv 2 (v n) x - 2) ∂μ‖ₑ := by
          rw [hI, enorm_neg, Real.enorm_eq_ofReal (by norm_num)]; simp
      _ ≤ ∫⁻ x, ‖- iteratedDeriv 2 (v n) x - 2‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
      _ = eLpNorm (fun x => - iteratedDeriv 2 (v n) x - 2) 1 μ := eLpNorm_one_eq_lintegral_enorm.symm
      _ ≤ _ := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
          ((hcont.neg.sub continuous_const).aestronglyMeasurable)
  have := ge_of_tendsto' h key
  exact absurd this (by norm_num)
