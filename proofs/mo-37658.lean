import OMAStatements.S_mo_37658
import Mathlib

namespace OMA.MO37658

open MeasureTheory Complex Filter Topology

theorem norm_ge (t : ℝ) (ht : 0 < t) (z : ℂ) (a : ℝ) (ha : 0 < a) (hz : a ≤ z.re) :
    min 1 a * (t + 1) ≤ ‖(t : ℂ) + z‖ := by
  have h1 : ((t : ℂ) + z).re ≤ ‖(t : ℂ) + z‖ := Complex.re_le_norm _
  have h2 : ((t : ℂ) + z).re = t + z.re := by simp
  have h3 : min 1 a ≤ 1 := min_le_left _ _
  have h4 : min 1 a ≤ a := min_le_right _ _
  have h5 : 0 < min 1 a := lt_min one_pos ha
  nlinarith

theorem norm_t1 (t : ℝ) (ht : 0 < t) : ‖(t : ℂ) + 1‖ = t + 1 := by
  rw [show ((t : ℂ) + 1) = ((t + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by linarith)]

theorem norm_div_le (ψ : ℝ → ℂ) (t : ℝ) (ht : 0 < t) (z : ℂ) (a : ℝ) (ha : 0 < a)
    (hz : a ≤ z.re) :
    ‖ψ t / ((t : ℂ) + z)‖ ≤ ‖ψ t / ((t : ℂ) + 1)‖ / min 1 a := by
  have hm : 0 < min 1 a := lt_min one_pos ha
  have hn := norm_ge t ht z a ha hz
  have hpos : 0 < min 1 a * (t + 1) := by positivity
  rw [norm_div, norm_div, norm_t1 t ht, div_div]
  rw [mul_comm (t + 1)]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hpos hn

theorem norm_div_sq_le (ψ : ℝ → ℂ) (t : ℝ) (ht : 0 < t) (z : ℂ) (a : ℝ) (ha : 0 < a)
    (hz : a ≤ z.re) :
    ‖ψ t / ((t : ℂ) + z) ^ 2‖ ≤ ‖ψ t / ((t : ℂ) + 1)‖ / (min 1 a) ^ 2 := by
  have hm : 0 < min 1 a := lt_min one_pos ha
  have hm1 : min 1 a ≤ 1 := min_le_left _ _
  have hn := norm_ge t ht z a ha hz
  have hpos : 0 < min 1 a * (t + 1) := by positivity
  have hsq : (min 1 a) ^ 2 * (t + 1) ≤ ‖(t : ℂ) + z‖ ^ 2 := by
    have : (min 1 a * (t + 1)) ^ 2 ≤ ‖(t : ℂ) + z‖ ^ 2 := by
      exact pow_le_pow_left₀ hpos.le hn 2
    nlinarith
  rw [norm_div, norm_pow, norm_div, norm_t1 t ht, div_div]
  rw [mul_comm (t + 1)]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hsq

theorem key (ψ : ℝ → ℂ)
    (h : ∀ y : ℝ, 0 < y →
      ∫ t in Set.Ioi (0 : ℝ), ψ t / ((t : ℂ) + (y : ℂ)) = Complex.exp (-(y : ℂ))) : False := by
  set μ : Measure ℝ := volume.restrict (Set.Ioi (0:ℝ)) with hμ
  have hg : Integrable (fun t : ℝ => ψ t / ((t : ℂ) + 1)) μ := by
    by_contra hni
    have h1 := h 1 one_pos
    simp only [Complex.ofReal_one] at h1
    rw [integral_undef hni] at h1
    exact (Complex.exp_ne_zero _) h1.symm
  have hmem : ∀ᵐ t ∂μ, t ∈ Set.Ioi (0:ℝ) := ae_restrict_mem measurableSet_Ioi
  have hψm : AEStronglyMeasurable ψ μ := by
    have : AEStronglyMeasurable (fun t : ℝ => ψ t / ((t : ℂ) + 1) * ((t : ℂ) + 1)) μ :=
      hg.aestronglyMeasurable.mul
        ((Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable)
    refine this.congr ?_
    filter_upwards [hmem] with t ht
    have ht' : (0:ℝ) < t := ht
    have : (t : ℂ) + 1 ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith
    field_simp
  have hψc : AEStronglyMeasurable (fun t => ψ t) μ := hψm
  have hmeas : ∀ z : ℂ, AEStronglyMeasurable (fun t : ℝ => ψ t / ((t : ℂ) + z)) μ := by
    intro z
    have hc : AEStronglyMeasurable (fun t : ℝ => ((t : ℂ) + z)⁻¹) μ := by
      apply Measurable.aestronglyMeasurable
      fun_prop
    simp only [div_eq_mul_inv]
    exact hψc.mul hc
  have hmeas2 : ∀ z : ℂ, AEStronglyMeasurable (fun t : ℝ => ψ t / ((t : ℂ) + z) ^ 2) μ := by
    intro z
    have hc : AEStronglyMeasurable (fun t : ℝ => (((t : ℂ) + z) ^ 2)⁻¹) μ := by
      apply Measurable.aestronglyMeasurable
      fun_prop
    simp only [div_eq_mul_inv]
    exact hψc.mul hc
  set F : ℂ → ℂ := fun z => ∫ t, ψ t / ((t : ℂ) + z) ∂μ with hF
  set H : Set ℂ := {z : ℂ | 0 < z.re} with hH
  have hHopen : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ F H := by
    intro z0 hz0
    have hz0' : 0 < z0.re := hz0
    set a := z0.re / 2 with ha
    have ha0 : 0 < a := by positivity
    set s : Set ℂ := {z : ℂ | a < z.re} with hs
    have hsn : s ∈ 𝓝 z0 :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by
        show a < z0.re
        linarith)
    have hint : Integrable (fun t : ℝ => ψ t / ((t : ℂ) + z0)) μ := by
      refine Integrable.mono' (hg.norm.div_const (min 1 a)) (hmeas z0) ?_
      filter_upwards [hmem] with t ht
      exact norm_div_le ψ t ht z0 a ha0 (by linarith)
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun z t => ψ t / ((t : ℂ) + z))
      (F' := fun z t => -(ψ t / ((t : ℂ) + z) ^ 2))
      (bound := fun t => ‖ψ t / ((t : ℂ) + 1)‖ / (min 1 a) ^ 2) hsn
      (Eventually.of_forall hmeas) hint ((hmeas2 z0).neg) ?_ (hg.norm.div_const _) ?_
    · exact key.2.differentiableAt.differentiableWithinAt
    · filter_upwards [hmem] with t ht z hz
      rw [norm_neg]
      exact norm_div_sq_le ψ t ht z a ha0 (le_of_lt hz)
    · filter_upwards [hmem] with t ht z hz
      have hz' : a < z.re := hz
      have ht' : (0:ℝ) < t := ht
      have hne : (t : ℂ) + z ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp at this
        linarith
      have h1 : HasDerivAt (fun z : ℂ => (t : ℂ) + z) 1 z := (hasDerivAt_id z).const_add _
      have h2 := (h1.inv hne).const_mul (ψ t)
      show HasDerivAt (fun w : ℂ => ψ t / ((t : ℂ) + w)) (-(ψ t / ((t : ℂ) + z) ^ 2)) z
      have hfun : (fun w : ℂ => ψ t / ((t : ℂ) + w)) =
          fun w => ψ t * (fun z => (t : ℂ) + z)⁻¹ w := by
        funext w; simp [div_eq_mul_inv]
      rw [hfun]
      exact h2.congr_deriv (by ring)
  have hanF : AnalyticOnNhd ℂ F H := hdiff.analyticOnNhd hHopen
  have hanE : AnalyticOnNhd ℂ (fun z => Complex.exp (-z)) H :=
    (Complex.differentiable_exp.comp differentiable_neg).differentiableOn.analyticOnNhd hHopen
  have hreal : ∀ y : ℝ, 0 < y → F y = Complex.exp (-(y : ℂ)) := by
    intro y hy
    exact h y hy
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), F z = Complex.exp (-z) := by
    set u : ℕ → ℂ := fun n => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) with hu
    have hut : Tendsto u atTop (𝓝[≠] (1 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at this
        have h3 := (Complex.continuous_ofReal.tendsto _).comp this
        rw [Complex.ofReal_one] at h3
        exact h3
      · refine Eventually.of_forall fun n => ?_
        simp only [hu, Set.mem_compl_iff, Set.mem_singleton_iff]
        intro h0
        have h0' : (1 + 1 / ((n : ℝ) + 1) : ℝ) = 1 := by exact_mod_cast h0
        have : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    exact hut.frequently (Eventually.of_forall (fun n => hreal _ (by positivity))).frequently
  have heq := hanF.eqOn_of_preconnected_of_frequently_eq hanE
    (convex_halfSpace_re_gt 0).isPreconnected (by simp [hH] : (1:ℂ) ∈ H) hfreq
  have hlim : Tendsto (fun n : ℕ => F (1 + n * I)) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun (n : ℕ) (t : ℝ) => ψ t / ((t : ℂ) + (1 + n * I))) (f := fun _ => (0:ℂ))
      (fun t => ‖ψ t / ((t : ℂ) + 1)‖) (fun n => hmeas _) hg.norm ?_ ?_
    · simpa using this
    · intro n
      filter_upwards [hmem] with t ht
      have := norm_div_le ψ t ht (1 + n * I) 1 one_pos (by simp)
      simpa using this
    · filter_upwards with t
      have hcob : Tendsto (fun n : ℕ => (t : ℂ) + (1 + n * I)) atTop (Bornology.cobounded ℂ) := by
        rw [← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
        calc (n:ℝ) = |((t : ℂ) + (1 + n * I)).im| := by simp
          _ ≤ _ := Complex.abs_im_le_norm _
      have := (tendsto_inv₀_cobounded.comp hcob).const_mul (ψ t)
      simpa [div_eq_mul_inv] using this
  have hconst : ∀ n : ℕ, ‖F (1 + n * I)‖ = Real.exp (-1) := by
    intro n
    rw [heq (by simp [hH] : (1 + n * I) ∈ H), Complex.norm_exp]
    simp
  have h2 := hlim.norm
  simp only [hconst, norm_zero] at h2
  exact (Real.exp_pos (-1)).ne' (tendsto_nhds_unique tendsto_const_nhds h2)

end OMA.MO37658

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_37658.main) := by
  rintro ⟨ψ, hψ⟩
  exact OMA.MO37658.key ψ hψ
