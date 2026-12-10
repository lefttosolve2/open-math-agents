import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of Layer 28 (`H1`): Continuous Logarithmic-Frequency Fejér–Arctan `L²` Inequality

Proves `OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1` (`0 sorryAx`) via the centered Fejér tent majorant on `[2D - 10D, 2D + 10D]`,
Fubini swap (`MeasureTheory.integral_integral_swap`), exact closed-form evaluation of the nonnegative
Fejér cosine transform `(1 - cos(10 D ω)) / (5 D ω²)`, Mean-Value lower bound
`|ln u₁ - ln u₂| ≥ (2/5) |u₁ - u₂|` on `[1/2, 5/2]`, and exact `arctan` integration (`10 π < 32`).
-/

open Complex Finset MeasureTheory
open scoped BigOperators

private lemma interval_fubini {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  apply MeasureTheory.integral_integral_swap
  rw [MeasureTheory.Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

private lemma mul_exp_ofReal_I_re (z : ℂ) (θ : ℝ) :
    (z * Complex.exp ((θ : ℂ) * Complex.I)).re =
      z.re * Real.cos θ - z.im * Real.sin θ := by
  rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private lemma norm_sq_integral_eq_double_re
    (g : ℝ → ℂ) (hg : Continuous g) :
    ‖∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ), g u‖ ^ (2 : ℕ) =
      ∫ u₁ in (1 / 2 : ℝ)..(5 / 2 : ℝ),
        ∫ u₂ in (1 / 2 : ℝ)..(5 / 2 : ℝ), (g u₁ * star (g u₂)).re := by
  have hInt : IntervalIntegrable g volume (1 / 2 : ℝ) (5 / 2 : ℝ) :=
    hg.intervalIntegrable (μ := volume) (1 / 2 : ℝ) (5 / 2 : ℝ)
  have hReEq : (∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ), g u).re =
      ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ), (g u).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hInt).symm
  have hImEq : (∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ), g u).im =
      ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ), (g u).im :=
    (Complex.imCLM.intervalIntegral_comp_comm hInt).symm
  let a : ℝ → ℝ := fun u => (g u).re
  let b : ℝ → ℝ := fun u => (g u).im
  have ha : Continuous a := Complex.continuous_re.comp hg
  have hb : Continuous b := Complex.continuous_im.comp hg
  let Ia : ℝ := ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ), a u
  let Ib : ℝ := ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ), b u
  rw [Complex.sq_norm, Complex.normSq_apply, hReEq, hImEq]
  change Ia * Ia + Ib * Ib = _
  have hIaProd : Ia * Ia =
      ∫ u₁ in (1 / 2 : ℝ)..(5 / 2 : ℝ), ∫ u₂ in (1 / 2 : ℝ)..(5 / 2 : ℝ), a u₁ * a u₂ := by
    calc Ia * Ia = ∫ u₁ in (1 / 2 : ℝ)..(5 / 2 : ℝ), a u₁ * Ia :=
          (intervalIntegral.integral_mul_const Ia a).symm
      _ = ∫ u₁ in (1 / 2 : ℝ)..(5 / 2 : ℝ), ∫ u₂ in (1 / 2 : ℝ)..(5 / 2 : ℝ), a u₁ * a u₂ := by
          refine intervalIntegral.integral_congr (fun u₁ _ => ?_)
          exact (intervalIntegral.integral_const_mul (a u₁) a).symm
  have hIbProd : Ib * Ib =
      ∫ u₁ in (1 / 2 : ℝ)..(5 / 2 : ℝ), ∫ u₂ in (1 / 2 : ℝ)..(5 / 2 : ℝ), b u₁ * b u₂ := by
    calc Ib * Ib = ∫ u₁ in (1 / 2 : ℝ)..(5 / 2 : ℝ), b u₁ * Ib :=
          (intervalIntegral.integral_mul_const Ib b).symm
      _ = ∫ u₁ in (1 / 2 : ℝ)..(5 / 2 : ℝ), ∫ u₂ in (1 / 2 : ℝ)..(5 / 2 : ℝ), b u₁ * b u₂ := by
          refine intervalIntegral.integral_congr (fun u₁ _ => ?_)
          exact (intervalIntegral.integral_const_mul (b u₁) b).symm
  rw [hIaProd, hIbProd]
  have hCA : Continuous (Function.uncurry (fun u₁ u₂ : ℝ => a u₁ * a u₂)) :=
    (ha.comp continuous_fst).mul (ha.comp continuous_snd)
  have hCB : Continuous (Function.uncurry (fun u₁ u₂ : ℝ => b u₁ * b u₂)) :=
    (hb.comp continuous_fst).mul (hb.comp continuous_snd)
  have hI1 : IntervalIntegrable (fun u₁ => ∫ u₂ in (1 / 2 : ℝ)..(5 / 2 : ℝ), a u₁ * a u₂)
      volume (1 / 2 : ℝ) (5 / 2 : ℝ) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (f := fun u₁ u₂ => a u₁ * a u₂) (a₀ := (1 / 2 : ℝ))
      hCA continuous_const).intervalIntegrable (μ := volume) (1 / 2 : ℝ) (5 / 2 : ℝ)
  have hI2 : IntervalIntegrable (fun u₁ => ∫ u₂ in (1 / 2 : ℝ)..(5 / 2 : ℝ), b u₁ * b u₂)
      volume (1 / 2 : ℝ) (5 / 2 : ℝ) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (f := fun u₁ u₂ => b u₁ * b u₂) (a₀ := (1 / 2 : ℝ))
      hCB continuous_const).intervalIntegrable (μ := volume) (1 / 2 : ℝ) (5 / 2 : ℝ)
  rw [← intervalIntegral.integral_add hI1 hI2]
  refine intervalIntegral.integral_congr (fun u₁ _ => ?_)
  have hIa1 : IntervalIntegrable (fun u₂ => a u₁ * a u₂) volume (1 / 2 : ℝ) (5 / 2 : ℝ) :=
    (continuous_const.fun_mul ha).intervalIntegrable (μ := volume) (1 / 2 : ℝ) (5 / 2 : ℝ)
  have hIb1 : IntervalIntegrable (fun u₂ => b u₁ * b u₂) volume (1 / 2 : ℝ) (5 / 2 : ℝ) :=
    (continuous_const.fun_mul hb).intervalIntegrable (μ := volume) (1 / 2 : ℝ) (5 / 2 : ℝ)
  rw [← intervalIntegral.integral_add hIa1 hIb1]
  refine intervalIntegral.integral_congr (fun u₂ _ => ?_)
  dsimp only [a, b]
  simp [Complex.mul_re]

private lemma fejer_fourier_bound
    (M ω : ℝ) (z : ℂ) (hM : 0 < M) :
    (∫ t in (-2 * M)..(2 * M),
      (1 - |t| / (2 * M)) * (z.re * Real.cos (ω * t) - z.im * Real.sin (ω * t))) ≤
      ‖z‖ * (4 * M / (1 + M ^ (2 : ℕ) * ω ^ (2 : ℕ))) := by
  let f : ℝ → ℝ := fun t =>
    (1 - |t| / (2 * M)) * (z.re * Real.cos (ω * t) - z.im * Real.sin (ω * t))
  have hfCont : Continuous f := by dsimp only [f]; fun_prop
  have hSplit := (intervalIntegral.integral_add_adjacent_intervals
    (hfCont.intervalIntegrable (μ := volume) (-2 * M) 0)
    (hfCont.intervalIntegrable (μ := volume) 0 (2 * M))).symm
  have hLeft : (∫ t in (-2 * M)..(0 : ℝ), f t) = ∫ t in (0 : ℝ)..(2 * M), f (-t) := by
    have hNeg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 2 * M) f
    have hNeg2M : -(2 * M) = -2 * M := by ring
    rw [neg_zero, hNeg2M] at hNeg
    exact hNeg.symm
  let h_cos : ℝ → ℝ := fun t => (1 - t / (2 * M)) * Real.cos (ω * t)
  have hhCont : Continuous h_cos := by dsimp only [h_cos]; fun_prop
  have hContNegF : Continuous (fun t : ℝ => f (-t)) := hfCont.comp continuous_neg
  have hFold : (∫ t in (-2 * M)..(2 * M), f t) =
      2 * z.re * ∫ t in (0 : ℝ)..(2 * M), h_cos t := by
    change (∫ t in (-2 * M)..(2 * M), f t) = _
    rw [hSplit, hLeft, ← intervalIntegral.integral_add
      (hContNegF.intervalIntegrable (μ := volume) 0 (2 * M))
      (hfCont.intervalIntegrable (μ := volume) 0 (2 * M))]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ 2 * M)] at ht
    dsimp only [f, h_cos]
    rw [abs_neg, abs_of_nonneg ht.1, mul_neg, Real.cos_neg, Real.sin_neg]
    ring
  let K : ℝ := 2 * ∫ t in (0 : ℝ)..(2 * M), h_cos t
  have hFoldK : (∫ t in (-2 * M)..(2 * M), f t) = z.re * K := by
    rw [hFold]; dsimp only [K]; ring
  have h2M_ne : (2 * M : ℝ) ≠ 0 := by linarith
  have h4M_ne : (4 * M : ℝ) ≠ 0 := by linarith
  have hTentInt : (∫ t in (0 : ℝ)..(2 * M), (1 - t / (2 * M))) = M := by
    let P : ℝ → ℝ := fun t => t - (t * t) / (4 * M)
    have hPDeriv : ∀ t : ℝ, HasDerivAt P (1 - t / (2 * M)) t := by
      intro t
      have h1 : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id' t
      have h2 : HasDerivAt (fun x : ℝ => x * x) (2 * t) t :=
        (h1.mul h1).congr_deriv (by ring)
      have h3 : HasDerivAt (fun x : ℝ => (x * x) / (4 * M)) ((2 * t) / (4 * M)) t :=
        h2.div_const (4 * M)
      exact (h1.sub h3).congr_deriv (by field_simp [h2M_ne, h4M_ne]; ring)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := 2 * M) (fun t _ => hPDeriv t)
      ((continuous_const.sub (continuous_id.div_const (2 * M))).intervalIntegrable
        (μ := volume) 0 (2 * M))
    rw [hFTC]
    dsimp only [P]
    field_simp [h4M_ne]
    ring
  have hK_le_2M : K ≤ 2 * M := by
    dsimp only [K]
    have hMono : (∫ t in (0 : ℝ)..(2 * M), h_cos t) ≤
        ∫ t in (0 : ℝ)..(2 * M), (1 - t / (2 * M)) := by
      refine intervalIntegral.integral_mono_on (by linarith : (0 : ℝ) ≤ 2 * M)
        (hhCont.intervalIntegrable (μ := volume) 0 (2 * M))
        ((continuous_const.sub (continuous_id.div_const (2 * M))).intervalIntegrable
          (μ := volume) 0 (2 * M))
        (fun t ht => ?_)
      have hTentNN : 0 ≤ 1 - t / (2 * M) := by
        rw [sub_nonneg, div_le_one (by linarith)]; exact ht.2
      dsimp only [h_cos]
      exact mul_le_of_le_one_right hTentNN (Real.cos_le_one _)
    linarith [hMono, hTentInt]
  have hK_nonneg_and_decay : 0 ≤ K ∧ (ω ≠ 0 → K ≤ 2 / (M * ω ^ (2 : ℕ))) := by
    by_cases hω : ω = 0
    · subst hω
      have hZeroEq : (∫ t in (0 : ℝ)..(2 * M), h_cos t) =
          ∫ t in (0 : ℝ)..(2 * M), (1 - t / (2 * M)) := by
        refine intervalIntegral.integral_congr (fun t _ => ?_)
        dsimp only [h_cos]
        simp
      have hKEq : K = 2 * M := by dsimp only [K]; rw [hZeroEq, hTentInt]
      exact ⟨by linarith, fun hne => (hne rfl).elim⟩
    · let Ψ : ℝ → ℝ := fun t =>
        (2 * M - t) * Real.sin (ω * t) / (2 * M * ω) -
          Real.cos (ω * t) / (2 * M * ω ^ (2 : ℕ))
      have hM_ne : M ≠ 0 := hM.ne'
      have hPsiDeriv : ∀ t : ℝ, HasDerivAt Ψ (h_cos t) t := by
        intro t
        have hLin : HasDerivAt (fun x : ℝ => 2 * M - x) (-1 : ℝ) t :=
          ((hasDerivAt_const t (2 * M)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
        have hArg : HasDerivAt (fun x : ℝ => ω * x) ω t :=
          ((hasDerivAt_id' t).const_mul ω).congr_deriv (by ring)
        have hSin : HasDerivAt (fun x : ℝ => Real.sin (ω * x)) (Real.cos (ω * t) * ω) t :=
          hArg.sin
        have hCos : HasDerivAt (fun x : ℝ => Real.cos (ω * x)) (-Real.sin (ω * t) * ω) t :=
          hArg.cos
        have hTerm1 := (hLin.mul hSin).div_const (2 * M * ω)
        have hTerm2 := hCos.div_const (2 * M * ω ^ (2 : ℕ))
        refine (hTerm1.sub hTerm2).congr_deriv ?_
        dsimp only [h_cos]
        field_simp [hM_ne, hω]
        ring
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := 0) (b := 2 * M) (fun t _ => hPsiDeriv t)
        (hhCont.intervalIntegrable (μ := volume) 0 (2 * M))
      have hKEq : K = (1 - Real.cos (2 * M * ω)) / (M * ω ^ (2 : ℕ)) := by
        dsimp only [K]
        rw [hFTC]
        dsimp only [Ψ]
        have hSub0 : 2 * M - 2 * M = 0 := sub_self _
        have hMul0 : ω * 0 = 0 := mul_zero _
        rw [hSub0, zero_mul, zero_div, hMul0, Real.sin_zero, mul_zero, zero_div, Real.cos_zero]
        field_simp [hM_ne, hω]
        ring
      have hDenPos : 0 < M * ω ^ (2 : ℕ) := mul_pos hM (sq_pos_of_ne_zero hω)
      have hNumNN : 0 ≤ 1 - Real.cos (2 * M * ω) := by linarith [Real.cos_le_one (2 * M * ω)]
      have hNumLe2 : 1 - Real.cos (2 * M * ω) ≤ 2 := by
        linarith [Real.neg_one_le_cos (2 * M * ω)]
      refine ⟨by rw [hKEq]; exact div_nonneg hNumNN hDenPos.le, fun _ => ?_⟩
      rw [hKEq]
      exact div_le_div_of_nonneg_right hNumLe2 hDenPos.le
  have hK_smooth : K ≤ 4 * M / (1 + M ^ (2 : ℕ) * ω ^ (2 : ℕ)) := by
    have hDen1 : 0 < 1 + M ^ (2 : ℕ) * ω ^ (2 : ℕ) := by positivity
    rcases le_or_gt (M ^ (2 : ℕ) * ω ^ (2 : ℕ)) 1 with hSmall | hBig
    · have hFrac : 2 * M ≤ 4 * M / (1 + M ^ (2 : ℕ) * ω ^ (2 : ℕ)) := by
        rw [le_div_iff₀ hDen1]
        nlinarith
      exact hK_le_2M.trans hFrac
    · have hω0 : ω ≠ 0 := by
        intro h0; subst h0; norm_num at hBig
      have hDec := hK_nonneg_and_decay.2 hω0
      have hDen0 : 0 < M * ω ^ (2 : ℕ) := mul_pos hM (sq_pos_of_ne_zero hω0)
      have hFrac : 2 / (M * ω ^ (2 : ℕ)) ≤ 4 * M / (1 + M ^ (2 : ℕ) * ω ^ (2 : ℕ)) := by
        rw [div_le_div_iff₀ hDen0 hDen1]
        nlinarith
      exact hDec.trans hFrac
  change (∫ t in (-2 * M)..(2 * M), f t) ≤ _
  rw [hFoldK]
  calc z.re * K ≤ ‖z‖ * K :=
        mul_le_mul_of_nonneg_right (Complex.re_le_norm z) hK_nonneg_and_decay.1
    _ ≤ ‖z‖ * (4 * M / (1 + M ^ (2 : ℕ) * ω ^ (2 : ℕ))) :=
        mul_le_mul_of_nonneg_left hK_smooth (norm_nonneg z)

private lemma log_lip_lower_on_band
    {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Set.Icc (1 / 2 : ℝ) (5 / 2 : ℝ))
    (hu₂ : u₂ ∈ Set.Icc (1 / 2 : ℝ) (5 / 2 : ℝ)) :
    (2 / 5 : ℝ) * |u₁ - u₂| ≤ |Real.log u₁ - Real.log u₂| := by
  have hAux : ∀ a b : ℝ, (1 / 2 : ℝ) ≤ a → a < b → b ≤ (5 / 2 : ℝ) →
      (2 / 5 : ℝ) * (b - a) ≤ Real.log b - Real.log a := by
    intro a b ha hab hb
    have hContLog : ContinuousOn Real.log (Set.Icc a b) := by
      refine Real.continuousOn_log.mono (fun x hx => ?_)
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      have hx1 : a ≤ x := hx.1
      linarith
    obtain ⟨c, hc, hSlope⟩ := exists_hasDerivAt_eq_slope Real.log (fun x => x⁻¹) hab hContLog
      (fun x hx => Real.hasDerivAt_log (by have hx1 : a < x := hx.1; linarith))
    have hc1 : a < c := hc.1
    have hc2 : c < b := hc.2
    have hcPos : 0 < c := by linarith
    have hcLe : c ≤ 5 / 2 := by linarith
    have hInvGe : (2 / 5 : ℝ) ≤ c⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hcPos]
      linarith
    have hbaPos : 0 < b - a := sub_pos.mpr hab
    have hMul := mul_le_mul_of_nonneg_right hInvGe hbaPos.le
    rw [hSlope, div_mul_cancel₀ _ hbaPos.ne'] at hMul
    exact hMul
  rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
  · have h := hAux u₁ u₂ hu₁.1 hlt hu₂.2
    have hLogNN : 0 ≤ Real.log u₂ - Real.log u₁ := le_trans (by positivity) h
    rw [abs_sub_comm u₁ u₂, abs_of_pos (sub_pos.mpr hlt),
      abs_sub_comm (Real.log u₁) (Real.log u₂), abs_of_nonneg hLogNN]
    exact h
  · simp
  · have h := hAux u₂ u₁ hu₂.1 hgt hu₁.2
    have hLogNN : 0 ≤ Real.log u₁ - Real.log u₂ := le_trans (by positivity) h
    rw [abs_of_pos (sub_pos.mpr hgt), abs_of_nonneg hLogNN]
    exact h

private lemma arctan_kernel_integral_le
    (D u₁ : ℝ) (_hD : 0 < D) :
    (∫ u₂ in (1 / 2 : ℝ)..(5 / 2 : ℝ),
      (20 * D / (1 + (2 * D * (u₂ - u₁)) ^ (2 : ℕ)))) ≤ 32 := by
  let A : ℝ → ℝ := fun u₂ => 10 * Real.arctan (2 * D * (u₂ - u₁))
  let k : ℝ → ℝ := fun u₂ => 20 * D / (1 + (2 * D * (u₂ - u₁)) ^ (2 : ℕ))
  have hkCont : Continuous k := by
    dsimp only [k]
    refine continuous_const.div ?_ (fun _ => by positivity)
    fun_prop
  have hADeriv : ∀ u₂ : ℝ, HasDerivAt A (k u₂) u₂ := by
    intro u₂
    have hInner : HasDerivAt (fun x : ℝ => 2 * D * (x - u₁)) (2 * D) u₂ := by
      have hSub : HasDerivAt (fun x : ℝ => x - u₁) 1 u₂ :=
        ((hasDerivAt_id' u₂).sub (hasDerivAt_const u₂ u₁)).congr_deriv (by ring)
      exact (hSub.const_mul (2 * D)).congr_deriv (by ring)
    have hAtan := (Real.hasDerivAt_arctan (2 * D * (u₂ - u₁))).comp u₂ hInner
    exact (hAtan.const_mul 10).congr_deriv (by dsimp only [k]; ring)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (1 / 2 : ℝ)) (b := (5 / 2 : ℝ)) (fun u₂ _ => hADeriv u₂)
    (hkCont.intervalIntegrable (μ := volume) (1 / 2 : ℝ) (5 / 2 : ℝ))
  change (∫ u₂ in (1 / 2 : ℝ)..(5 / 2 : ℝ), k u₂) ≤ 32
  rw [hFTC]
  dsimp only [A]
  have hUp := Real.arctan_lt_pi_div_two (2 * D * (5 / 2 - u₁))
  have hLo := Real.neg_pi_div_two_lt_arctan (2 * D * (1 / 2 - u₁))
  have hPi := Real.pi_lt_d2
  linarith

private lemma tent_window_majorant
    (D : ℝ) (J : ℝ → ℝ) (hD3 : 3 ≤ D) (hContJ : Continuous J) (hJNN : ∀ τ : ℝ, 0 ≤ J τ) :
    (∫ τ in (0 : ℝ)..(4 * D + 1), J τ) ≤
      2 * ∫ t in (-10 * D)..(10 * D), (1 - |t| / (10 * D)) * J (t + 2 * D) := by
  let w_tent : ℝ → ℝ := fun t => 1 - |t| / (10 * D)
  have hContTent : Continuous w_tent := by dsimp only [w_tent]; fun_prop
  let q : ℝ → ℝ := fun τ => 2 * (w_tent (τ - 2 * D) * J τ)
  have hCont_q : Continuous q := by
    dsimp only [q]
    exact continuous_const.mul ((hContTent.comp (continuous_id.sub continuous_const)).mul hContJ)
  have hOnMid : (∫ τ in (0 : ℝ)..(4 * D + 1), J τ) ≤ ∫ τ in (0 : ℝ)..(4 * D + 1), q τ := by
    refine intervalIntegral.integral_mono_on (by linarith)
      (hContJ.intervalIntegrable (μ := volume) 0 (4 * D + 1))
      (hCont_q.intervalIntegrable (μ := volume) 0 (4 * D + 1))
      (fun τ hτ => ?_)
    have hτ1 : 0 ≤ τ := hτ.1
    have hτ2 : τ ≤ 4 * D + 1 := hτ.2
    have hAbsLe : |τ - 2 * D| ≤ 5 * D := by
      rw [abs_le]; constructor <;> linarith
    have hHalf : (1 / 2 : ℝ) ≤ w_tent (τ - 2 * D) := by
      dsimp only [w_tent]
      have hDiv : |τ - 2 * D| / (10 * D) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      linarith
    have hJ0 := hJNN τ
    dsimp only [q]
    nlinarith
  have hqNN : ∀ τ ∈ Set.Icc (-8 * D) (12 * D), 0 ≤ q τ := by
    intro τ hτ
    have hτ1 : -8 * D ≤ τ := hτ.1
    have hτ2 : τ ≤ 12 * D := hτ.2
    have hAbs : |τ - 2 * D| ≤ 10 * D := by
      rw [abs_le]; constructor <;> linarith
    have hwNN : 0 ≤ w_tent (τ - 2 * D) := by
      dsimp only [w_tent]
      rw [sub_nonneg, div_le_one (by linarith)]
      exact hAbs
    have hJ0 := hJNN τ
    dsimp only [q]
    positivity
  have hLeftNN : 0 ≤ ∫ τ in (-8 * D)..(0 : ℝ), q τ :=
    intervalIntegral.integral_nonneg (by linarith)
      (fun τ hτ => hqNN τ ⟨hτ.1, by have h2 : τ ≤ 0 := hτ.2; linarith⟩)
  have hRightNN : 0 ≤ ∫ τ in (4 * D + 1)..(12 * D), q τ :=
    intervalIntegral.integral_nonneg (by linarith)
      (fun τ hτ => hqNN τ ⟨by have h1 : 4 * D + 1 ≤ τ := hτ.1; linarith, hτ.2⟩)
  have hAdj1 := intervalIntegral.integral_add_adjacent_intervals
    (hCont_q.intervalIntegrable (μ := volume) (-8 * D) 0)
    (hCont_q.intervalIntegrable (μ := volume) 0 (4 * D + 1))
  have hAdj2 := intervalIntegral.integral_add_adjacent_intervals
    (hCont_q.intervalIntegrable (μ := volume) (-8 * D) (4 * D + 1))
    (hCont_q.intervalIntegrable (μ := volume) (4 * D + 1) (12 * D))
  have hFactor : (∫ τ in (-8 * D)..(12 * D), q τ) =
      2 * ∫ τ in (-8 * D)..(12 * D), w_tent (τ - 2 * D) * J τ := by
    dsimp only [q]
    exact intervalIntegral.integral_const_mul 2 _
  have hShiftEq :
      (∫ τ in (-8 * D)..(12 * D), w_tent (τ - 2 * D) * J τ) =
      ∫ t in (-10 * D)..(10 * D), w_tent t * J (t + 2 * D) := by
    have hComp := intervalIntegral.integral_comp_sub_right
      (fun t => w_tent t * J (t + 2 * D)) (2 * D) (a := -8 * D) (b := 12 * D)
    have ha : -8 * D - 2 * D = -10 * D := by ring
    have hb : 12 * D - 2 * D = 10 * D := by ring
    rw [ha, hb] at hComp
    rw [← hComp]
    refine intervalIntegral.integral_congr (fun τ _ => ?_)
    have hCancel : τ - 2 * D + 2 * D = τ := by ring
    rw [hCancel]
  rw [← hShiftEq]
  linarith

private lemma double_kernel_symmetry_bound
    (D : ℝ) (H : ℝ → ℂ) (Ψ_in : ℝ → ℝ → ℝ)
    (hDPos : 0 < D) (hCH : Continuous H)
    (hCIn : Continuous (Function.uncurry Ψ_in))
    (hPt : ∀ u₁ ∈ Set.Icc (1 / 2 : ℝ) (5 / 2 : ℝ),
      ∀ u₂ ∈ Set.Icc (1 / 2 : ℝ) (5 / 2 : ℝ),
      Ψ_in u₁ u₂ ≤
        ((‖H u₁‖ ^ (2 : ℕ) + ‖H u₂‖ ^ (2 : ℕ)) / 2) *
          (20 * D / (1 + (2 * D * (u₂ - u₁)) ^ (2 : ℕ)))) :
    (∫ u₁ in (1 / 2 : ℝ)..(5 / 2 : ℝ), ∫ u₂ in (1 / 2 : ℝ)..(5 / 2 : ℝ), Ψ_in u₁ u₂) ≤
      32 * ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ), ‖H u‖ ^ (2 : ℕ) := by
  let Ker : ℝ → ℝ → ℝ := fun u₁ u₂ => 20 * D / (1 + (2 * D * (u₂ - u₁)) ^ (2 : ℕ))
  have hContKer : Continuous (Function.uncurry Ker) := by
    change Continuous (fun p : ℝ × ℝ => 20 * D / (1 + (2 * D * (p.2 - p.1)) ^ (2 : ℕ)))
    refine continuous_const.div ?_ (fun _ => by positivity)
    fun_prop
  let Ψ₂ : ℝ → ℝ → ℝ := fun u₁ u₂ =>
    ((‖H u₁‖ ^ (2 : ℕ) + ‖H u₂‖ ^ (2 : ℕ)) / 2) * Ker u₁ u₂
  have hContPsi2 : Continuous (Function.uncurry Ψ₂) := by
    change Continuous (fun p : ℝ × ℝ =>
      ((‖H p.1‖ ^ (2 : ℕ) + ‖H p.2‖ ^ (2 : ℕ)) / 2) * Function.uncurry Ker p)
    exact ((((Continuous.pow (Continuous.norm (hCH.comp continuous_fst)) 2).add
      (Continuous.pow (Continuous.norm (hCH.comp continuous_snd)) 2)).div_const 2)).mul hContKer
  have hMonoDouble :
      (∫ u₁ in (1 / 2 : ℝ)..(5 / 2 : ℝ), ∫ u₂ in (1 / 2 : ℝ)..(5 / 2 : ℝ), Ψ_in u₁ u₂) ≤
      ∫ u₁ in (1 / 2 : ℝ)..(5 / 2 : ℝ), ∫ u₂ in (1 / 2 : ℝ)..(5 / 2 : ℝ), Ψ₂ u₁ u₂ := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (μ := volume) (f := Ψ_in) (a₀ := (1 / 2 : ℝ)) hCIn continuous_const).intervalIntegrable
        (μ := volume) (1 / 2 : ℝ) (5 / 2 : ℝ))
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (μ := volume) (f := Ψ₂) (a₀ := (1 / 2 : ℝ)) hContPsi2 continuous_const).intervalIntegrable
        (μ := volume) (1 / 2 : ℝ) (5 / 2 : ℝ))
      (fun u₁ hu₁ => ?_)
    have hSlice1 : Continuous (fun u₂ : ℝ => Ψ_in u₁ u₂) :=
      hCIn.comp (continuous_const.prodMk continuous_id)
    have hSlice2 : Continuous (fun u₂ : ℝ => Ψ₂ u₁ u₂) :=
      hContPsi2.comp (continuous_const.prodMk continuous_id)
    exact intervalIntegral.integral_mono_on (by norm_num)
      (hSlice1.intervalIntegrable (μ := volume) (1 / 2 : ℝ) (5 / 2 : ℝ))
      (hSlice2.intervalIntegrable (μ := volume) (1 / 2 : ℝ) (5 / 2 : ℝ))
      (fun u₂ hu₂ => hPt u₁ hu₁ u₂ hu₂)
  let B1 : ℝ → ℝ → ℝ := fun u₁ u₂ => (1 / 2 : ℝ) * (‖H u₁‖ ^ (2 : ℕ) * Ker u₁ u₂)
  let B2 : ℝ → ℝ → ℝ := fun u₁ u₂ => (1 / 2 : ℝ) * (‖H u₂‖ ^ (2 : ℕ) * Ker u₁ u₂)
  have hCB1 : Continuous (Function.uncurry B1) :=
    continuous_const.mul
      ((Continuous.pow (Continuous.norm (hCH.comp continuous_fst)) 2).mul hContKer)
  have hCB2 : Continuous (Function.uncurry B2) :=
    continuous_const.mul
      ((Continuous.pow (Continuous.norm (hCH.comp continuous_snd)) 2).mul hContKer)
  have hB2Swap :
      (∫ u₁ in (1 / 2 : ℝ)..(5 / 2 : ℝ), ∫ u₂ in (1 / 2 : ℝ)..(5 / 2 : ℝ), B2 u₁ u₂) =
      ∫ u₁ in (1 / 2 : ℝ)..(5 / 2 : ℝ), ∫ u₂ in (1 / 2 : ℝ)..(5 / 2 : ℝ), B1 u₁ u₂ := by
    rw [interval_fubini (by norm_num) (by norm_num) hCB2]
    refine intervalIntegral.integral_congr (fun u₂ _ => ?_)
    refine intervalIntegral.integral_congr (fun u₁ _ => ?_)
    dsimp only [B1, B2, Ker]
    have hSqSymm : (2 * D * (u₂ - u₁)) ^ (2 : ℕ) = (2 * D * (u₁ - u₂)) ^ (2 : ℕ) := by ring
    rw [hSqSymm]
  have hSplitOuter :
      (∫ u₁ in (1 / 2 : ℝ)..(5 / 2 : ℝ), ∫ u₂ in (1 / 2 : ℝ)..(5 / 2 : ℝ), Ψ₂ u₁ u₂) =
      (∫ u₁ in (1 / 2 : ℝ)..(5 / 2 : ℝ), ∫ u₂ in (1 / 2 : ℝ)..(5 / 2 : ℝ), B1 u₁ u₂) +
      (∫ u₁ in (1 / 2 : ℝ)..(5 / 2 : ℝ), ∫ u₂ in (1 / 2 : ℝ)..(5 / 2 : ℝ), B2 u₁ u₂) := by
    rw [← intervalIntegral.integral_add
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (μ := volume) (f := B1) (a₀ := (1 / 2 : ℝ)) hCB1 continuous_const).intervalIntegrable
        (μ := volume) (1 / 2 : ℝ) (5 / 2 : ℝ))
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (μ := volume) (f := B2) (a₀ := (1 / 2 : ℝ)) hCB2 continuous_const).intervalIntegrable
        (μ := volume) (1 / 2 : ℝ) (5 / 2 : ℝ))]
    refine intervalIntegral.integral_congr (fun u₁ _ => ?_)
    have hSB1 : Continuous (fun u₂ : ℝ => B1 u₁ u₂) :=
      hCB1.comp (continuous_const.prodMk continuous_id)
    have hSB2 : Continuous (fun u₂ : ℝ => B2 u₁ u₂) :=
      hCB2.comp (continuous_const.prodMk continuous_id)
    rw [← intervalIntegral.integral_add
      (hSB1.intervalIntegrable (μ := volume) (1 / 2 : ℝ) (5 / 2 : ℝ))
      (hSB2.intervalIntegrable (μ := volume) (1 / 2 : ℝ) (5 / 2 : ℝ))]
    refine intervalIntegral.integral_congr (fun u₂ _ => ?_)
    dsimp only [Ψ₂, B1, B2]; ring
  have hSymmEq :
      (∫ u₁ in (1 / 2 : ℝ)..(5 / 2 : ℝ), ∫ u₂ in (1 / 2 : ℝ)..(5 / 2 : ℝ), Ψ₂ u₁ u₂) =
      ∫ u₁ in (1 / 2 : ℝ)..(5 / 2 : ℝ),
        ‖H u₁‖ ^ (2 : ℕ) * ∫ u₂ in (1 / 2 : ℝ)..(5 / 2 : ℝ), Ker u₁ u₂ := by
    rw [hSplitOuter, hB2Swap, ← two_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun u₁ _ => ?_)
    dsimp only [B1]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  have hBound1 :
      (∫ u₁ in (1 / 2 : ℝ)..(5 / 2 : ℝ),
        ‖H u₁‖ ^ (2 : ℕ) * ∫ u₂ in (1 / 2 : ℝ)..(5 / 2 : ℝ), Ker u₁ u₂) ≤
      32 * ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ), ‖H u‖ ^ (2 : ℕ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (((Continuous.pow (Continuous.norm hCH) 2).mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
          (μ := volume) (f := Ker) (a₀ := (1 / 2 : ℝ)) hContKer continuous_const)).intervalIntegrable
        (μ := volume) (1 / 2 : ℝ) (5 / 2 : ℝ))
      ((continuous_const.fun_mul (Continuous.pow (Continuous.norm hCH) 2)).intervalIntegrable
        (μ := volume) (1 / 2 : ℝ) (5 / 2 : ℝ))
      (fun u₁ _ => ?_)
    have hArctan := arctan_kernel_integral_le D u₁ hDPos
    calc ‖H u₁‖ ^ (2 : ℕ) * (∫ u₂ in (1 / 2 : ℝ)..(5 / 2 : ℝ), Ker u₁ u₂)
        ≤ ‖H u₁‖ ^ (2 : ℕ) * 32 := mul_le_mul_of_nonneg_left hArctan (by positivity)
      _ = 32 * ‖H u₁‖ ^ (2 : ℕ) := by ring
  exact hMonoDouble.trans (hSymmEq.trans_le hBound1)

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro D σ H hD3 hσ hCH
  have hDPos : 0 < D := by linarith
  let L : ℝ → ℝ := fun u => Real.log (max u (1 / 4 : ℝ))
  have hContL : Continuous L := by
    dsimp only [L]
    exact Continuous.log (continuous_id.max continuous_const) (fun _ => by positivity)
  have hLogEq : ∀ u ∈ Set.uIcc (1 / 2 : ℝ) (5 / 2 : ℝ), L u = Real.log u := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 5 / 2)] at hu
    have hu1 : (1 / 2 : ℝ) ≤ u := hu.1
    dsimp only [L]
    rw [max_eq_left (by linarith)]
  let J : ℝ → ℝ := fun τ =>
    ‖∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
      H u * Complex.exp (((σ * τ * L u : ℝ) : ℂ) * Complex.I)‖ ^ (2 : ℕ)
  have hContJ : Continuous J := by
    dsimp only [J]
    refine Continuous.pow (Continuous.norm ?_) 2
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (f := fun τ u => H u * Complex.exp (((σ * τ * L u : ℝ) : ℂ) * Complex.I))
      (a₀ := (1 / 2 : ℝ)) ?_ continuous_const
    exact (hCH.comp continuous_snd).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (((continuous_const.mul continuous_fst).mul (hContL.comp continuous_snd)))).mul
          continuous_const))
  have hLHS_J :
      (∫ τ in (0 : ℝ)..(4 * D + 1),
        ‖∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
          H u * Complex.exp (((σ * τ * Real.log u : ℝ) : ℂ) * Complex.I)‖ ^ (2 : ℕ)) =
      ∫ τ in (0 : ℝ)..(4 * D + 1), J τ := by
    refine intervalIntegral.integral_congr (fun τ _ => ?_)
    dsimp only [J]
    congr 2
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    rw [hLogEq u hu]
  rw [hLHS_J]
  have hStep1 := tent_window_majorant D J hD3 hContJ (fun τ => by dsimp only [J]; positivity)
  let H_sh : ℝ → ℂ := fun u =>
    H u * Complex.exp (((σ * (2 * D) * L u : ℝ) : ℂ) * Complex.I)
  have hContHsh : Continuous H_sh := by
    dsimp only [H_sh]
    exact hCH.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul hContL)).mul continuous_const))
  have hNormHsh : ∀ u : ℝ, ‖H_sh u‖ = ‖H u‖ := by
    intro u
    dsimp only [H_sh]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  let w_tent : ℝ → ℝ := fun t => 1 - |t| / (10 * D)
  have hContTent : Continuous w_tent := by dsimp only [w_tent]; fun_prop
  let Φ : ℝ → ℝ → ℝ → ℝ := fun t u₁ u₂ =>
    w_tent t *
      ((H_sh u₁ * star (H_sh u₂)).re * Real.cos (σ * (L u₁ - L u₂) * t) -
        (H_sh u₁ * star (H_sh u₂)).im * Real.sin (σ * (L u₁ - L u₂) * t))
  have hExpandT : ∀ t : ℝ,
      w_tent t * J (t + 2 * D) =
        ∫ u₁ in (1 / 2 : ℝ)..(5 / 2 : ℝ),
          ∫ u₂ in (1 / 2 : ℝ)..(5 / 2 : ℝ), Φ t u₁ u₂ := by
    intro t
    let g_t : ℝ → ℂ := fun u =>
      H_sh u * Complex.exp (((σ * t * L u : ℝ) : ℂ) * Complex.I)
    have hCont_gt : Continuous g_t := by
      dsimp only [g_t]
      exact hContHsh.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul hContL)).mul continuous_const))
    have hJtEq : J (t + 2 * D) = ‖∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ), g_t u‖ ^ (2 : ℕ) := by
      dsimp only [J, g_t, H_sh]
      congr 2
      refine intervalIntegral.integral_congr (fun u _ => ?_)
      have hExpAdd :
          Complex.exp (((σ * (t + 2 * D) * L u : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((σ * (2 * D) * L u : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((σ * t * L u : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hExpAdd, ← mul_assoc]
    rw [hJtEq, norm_sq_integral_eq_double_re g_t hCont_gt, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun u₁ _ => ?_)
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun u₂ _ => ?_)
    dsimp only [g_t, Φ]
    congr 1
    have hStarExp :
        star (Complex.exp (((σ * t * L u₂ : ℝ) : ℂ) * Complex.I)) =
          Complex.exp (((-(σ * t * L u₂) : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp
    have hExpSub :
        Complex.exp (((σ * t * L u₁ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-(σ * t * L u₂) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((σ * (L u₁ - L u₂) * t : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hProd :
        H_sh u₁ * Complex.exp (((σ * t * L u₁ : ℝ) : ℂ) * Complex.I) *
          star (H_sh u₂ * Complex.exp (((σ * t * L u₂ : ℝ) : ℂ) * Complex.I)) =
        (H_sh u₁ * star (H_sh u₂)) *
          Complex.exp (((σ * (L u₁ - L u₂) * t : ℝ) : ℂ) * Complex.I) := by
      rw [star_mul, hStarExp]
      calc H_sh u₁ * Complex.exp (((σ * t * L u₁ : ℝ) : ℂ) * Complex.I) *
            (Complex.exp (((-(σ * t * L u₂) : ℝ) : ℂ) * Complex.I) * star (H_sh u₂))
          = (H_sh u₁ * star (H_sh u₂)) *
              (Complex.exp (((σ * t * L u₁ : ℝ) : ℂ) * Complex.I) *
                Complex.exp (((-(σ * t * L u₂) : ℝ) : ℂ) * Complex.I)) := by ring
        _ = (H_sh u₁ * star (H_sh u₂)) *
              Complex.exp (((σ * (L u₁ - L u₂) * t : ℝ) : ℂ) * Complex.I) := by rw [hExpSub]
    rw [hProd, mul_exp_ofReal_I_re]
  have hFub1 :
      (∫ t in (-10 * D)..(10 * D),
        ∫ u₁ in (1 / 2 : ℝ)..(5 / 2 : ℝ),
          ∫ u₂ in (1 / 2 : ℝ)..(5 / 2 : ℝ), Φ t u₁ u₂) =
      ∫ u₁ in (1 / 2 : ℝ)..(5 / 2 : ℝ),
        ∫ t in (-10 * D)..(10 * D),
          ∫ u₂ in (1 / 2 : ℝ)..(5 / 2 : ℝ), Φ t u₁ u₂ := by
    refine interval_fubini (by linarith) (by norm_num) ?_
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (f := fun p : ℝ × ℝ => fun u₂ => Φ p.1 p.2 u₂) (a₀ := (1 / 2 : ℝ)) ?_
      continuous_const
    have hZ : Continuous (fun q : (ℝ × ℝ) × ℝ => H_sh q.1.2 * star (H_sh q.2)) :=
      (hContHsh.comp (continuous_snd.comp continuous_fst)).mul
        (continuous_star.comp (hContHsh.comp continuous_snd))
    have hArg : Continuous (fun q : (ℝ × ℝ) × ℝ => σ * (L q.1.2 - L q.2) * q.1.1) :=
      (continuous_const.mul
        ((hContL.comp (continuous_snd.comp continuous_fst)).sub (hContL.comp continuous_snd))).mul
        (continuous_fst.comp continuous_fst)
    exact (hContTent.comp (continuous_fst.comp continuous_fst)).mul
      (((Complex.continuous_re.comp hZ).mul (Real.continuous_cos.comp hArg)).sub
        ((Complex.continuous_im.comp hZ).mul (Real.continuous_sin.comp hArg)))
  have hFub2 : ∀ u₁ : ℝ,
      (∫ t in (-10 * D)..(10 * D), ∫ u₂ in (1 / 2 : ℝ)..(5 / 2 : ℝ), Φ t u₁ u₂) =
      ∫ u₂ in (1 / 2 : ℝ)..(5 / 2 : ℝ), ∫ t in (-10 * D)..(10 * D), Φ t u₁ u₂ := by
    intro u₁
    refine interval_fubini (by linarith) (by norm_num) ?_
    have hZ : Continuous (fun p : ℝ × ℝ => H_sh u₁ * star (H_sh p.2)) :=
      continuous_const.mul (continuous_star.comp (hContHsh.comp continuous_snd))
    have hArg : Continuous (fun p : ℝ × ℝ => σ * (L u₁ - L p.2) * p.1) :=
      (continuous_const.mul (continuous_const.sub (hContL.comp continuous_snd))).mul continuous_fst
    exact (hContTent.comp continuous_fst).mul
      (((Complex.continuous_re.comp hZ).mul (Real.continuous_cos.comp hArg)).sub
        ((Complex.continuous_im.comp hZ).mul (Real.continuous_sin.comp hArg)))
  have hEqSwap :
      (∫ t in (-10 * D)..(10 * D), w_tent t * J (t + 2 * D)) =
      ∫ u₁ in (1 / 2 : ℝ)..(5 / 2 : ℝ),
        ∫ u₂ in (1 / 2 : ℝ)..(5 / 2 : ℝ), ∫ t in (-10 * D)..(10 * D), Φ t u₁ u₂ := by
    calc (∫ t in (-10 * D)..(10 * D), w_tent t * J (t + 2 * D))
        = ∫ t in (-10 * D)..(10 * D),
            ∫ u₁ in (1 / 2 : ℝ)..(5 / 2 : ℝ), ∫ u₂ in (1 / 2 : ℝ)..(5 / 2 : ℝ), Φ t u₁ u₂ :=
          intervalIntegral.integral_congr (fun t _ => hExpandT t)
      _ = ∫ u₁ in (1 / 2 : ℝ)..(5 / 2 : ℝ),
            ∫ t in (-10 * D)..(10 * D), ∫ u₂ in (1 / 2 : ℝ)..(5 / 2 : ℝ), Φ t u₁ u₂ := hFub1
      _ = ∫ u₁ in (1 / 2 : ℝ)..(5 / 2 : ℝ),
            ∫ u₂ in (1 / 2 : ℝ)..(5 / 2 : ℝ), ∫ t in (-10 * D)..(10 * D), Φ t u₁ u₂ :=
          intervalIntegral.integral_congr (fun u₁ _ => hFub2 u₁)
  have hContInner : Continuous (Function.uncurry
      (fun u₁ u₂ : ℝ => ∫ t in (-10 * D)..(10 * D), Φ t u₁ u₂)) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (f := fun p : ℝ × ℝ => fun t => Φ t p.1 p.2) (a₀ := -10 * D) ?_
      continuous_const
    have hZ : Continuous (fun q : (ℝ × ℝ) × ℝ => H_sh q.1.1 * star (H_sh q.1.2)) :=
      (hContHsh.comp (continuous_fst.comp continuous_fst)).mul
        (continuous_star.comp (hContHsh.comp (continuous_snd.comp continuous_fst)))
    have hArg : Continuous (fun q : (ℝ × ℝ) × ℝ => σ * (L q.1.1 - L q.1.2) * q.2) :=
      (continuous_const.mul ((hContL.comp (continuous_fst.comp continuous_fst)).sub
        (hContL.comp (continuous_snd.comp continuous_fst)))).mul continuous_snd
    exact (hContTent.comp continuous_snd).mul
      (((Complex.continuous_re.comp hZ).mul (Real.continuous_cos.comp hArg)).sub
        ((Complex.continuous_im.comp hZ).mul (Real.continuous_sin.comp hArg)))
  have hPt : ∀ u₁ ∈ Set.Icc (1 / 2 : ℝ) (5 / 2 : ℝ),
      ∀ u₂ ∈ Set.Icc (1 / 2 : ℝ) (5 / 2 : ℝ),
      (∫ t in (-10 * D)..(10 * D), Φ t u₁ u₂) ≤
        ((‖H u₁‖ ^ (2 : ℕ) + ‖H u₂‖ ^ (2 : ℕ)) / 2) *
          (20 * D / (1 + (2 * D * (u₂ - u₁)) ^ (2 : ℕ))) := by
    intro u₁ hu₁ u₂ hu₂
    have h5D : 0 < 5 * D := by positivity
    have hFej := fejer_fourier_bound (5 * D) (σ * (L u₁ - L u₂)) (H_sh u₁ * star (H_sh u₂)) h5D
    have h10a : -2 * (5 * D) = -10 * D := by ring
    have h10b : 2 * (5 * D) = 10 * D := by ring
    rw [h10a, h10b] at hFej
    have hu1_lo : (1 / 2 : ℝ) ≤ u₁ := hu₁.1
    have hu2_lo : (1 / 2 : ℝ) ≤ u₂ := hu₂.1
    have hLu1 : L u₁ = Real.log u₁ := by dsimp only [L]; rw [max_eq_left (by linarith)]
    have hLu2 : L u₂ = Real.log u₂ := by dsimp only [L]; rw [max_eq_left (by linarith)]
    have hLip := log_lip_lower_on_band hu₁ hu₂
    have hAbsGe : 2 * D * |u₂ - u₁| ≤ (5 * D) * |σ * (L u₁ - L u₂)| := by
      rw [abs_mul, hσ, one_mul, hLu1, hLu2, abs_sub_comm u₂ u₁]
      calc 2 * D * |u₁ - u₂| = (5 * D) * ((2 / 5 : ℝ) * |u₁ - u₂|) := by ring
        _ ≤ (5 * D) * |Real.log u₁ - Real.log u₂| :=
            mul_le_mul_of_nonneg_left hLip h5D.le
    have hSqGe : (2 * D * (u₂ - u₁)) ^ (2 : ℕ) ≤
        (5 * D) ^ (2 : ℕ) * (σ * (L u₁ - L u₂)) ^ (2 : ℕ) := by
      have hNN1 : 0 ≤ 2 * D * |u₂ - u₁| := by positivity
      have hMulSq := mul_le_mul hAbsGe hAbsGe hNN1 (by positivity)
      have hL : (2 * D * |u₂ - u₁|) * (2 * D * |u₂ - u₁|) =
          (2 * D * (u₂ - u₁)) ^ (2 : ℕ) := by
        calc (2 * D * |u₂ - u₁|) * (2 * D * |u₂ - u₁|)
            = (2 * D) ^ (2 : ℕ) * |u₂ - u₁| ^ (2 : ℕ) := by ring
          _ = (2 * D) ^ (2 : ℕ) * (u₂ - u₁) ^ (2 : ℕ) := by rw [sq_abs]
          _ = (2 * D * (u₂ - u₁)) ^ (2 : ℕ) := by ring
      have hR : ((5 * D) * |σ * (L u₁ - L u₂)|) * ((5 * D) * |σ * (L u₁ - L u₂)|) =
          (5 * D) ^ (2 : ℕ) * (σ * (L u₁ - L u₂)) ^ (2 : ℕ) := by
        calc ((5 * D) * |σ * (L u₁ - L u₂)|) * ((5 * D) * |σ * (L u₁ - L u₂)|)
            = (5 * D) ^ (2 : ℕ) * |σ * (L u₁ - L u₂)| ^ (2 : ℕ) := by ring
          _ = (5 * D) ^ (2 : ℕ) * (σ * (L u₁ - L u₂)) ^ (2 : ℕ) := by rw [sq_abs]
      linarith
    have hKerGe : 4 * (5 * D) / (1 + (5 * D) ^ (2 : ℕ) * (σ * (L u₁ - L u₂)) ^ (2 : ℕ)) ≤
        20 * D / (1 + (2 * D * (u₂ - u₁)) ^ (2 : ℕ)) := by
      have h20 : 4 * (5 * D) = 20 * D := by ring
      rw [h20]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hNormProd : ‖H_sh u₁ * star (H_sh u₂)‖ ≤ (‖H u₁‖ ^ (2 : ℕ) + ‖H u₂‖ ^ (2 : ℕ)) / 2 := by
      rw [norm_mul, norm_star, hNormHsh u₁, hNormHsh u₂]
      nlinarith [sq_nonneg (‖H u₁‖ - ‖H u₂‖)]
    have hFejEq : (∫ t in (-10 * D)..(10 * D), Φ t u₁ u₂) ≤
        ‖H_sh u₁ * star (H_sh u₂)‖ *
          (4 * (5 * D) / (1 + (5 * D) ^ (2 : ℕ) * (σ * (L u₁ - L u₂)) ^ (2 : ℕ))) := hFej
    calc (∫ t in (-10 * D)..(10 * D), Φ t u₁ u₂)
        ≤ ‖H_sh u₁ * star (H_sh u₂)‖ *
            (20 * D / (1 + (2 * D * (u₂ - u₁)) ^ (2 : ℕ))) :=
          hFejEq.trans (mul_le_mul_of_nonneg_left hKerGe (norm_nonneg _))
      _ ≤ ((‖H u₁‖ ^ (2 : ℕ) + ‖H u₂‖ ^ (2 : ℕ)) / 2) *
            (20 * D / (1 + (2 * D * (u₂ - u₁)) ^ (2 : ℕ))) :=
          mul_le_mul_of_nonneg_right hNormProd (by positivity)
  have hStep2 := double_kernel_symmetry_bound D H
    (fun u₁ u₂ => ∫ t in (-10 * D)..(10 * D), Φ t u₁ u₂) hDPos hCH hContInner hPt
  rw [← hEqSwap] at hStep2
  have hStep2' :
      (∫ t in (-10 * D)..(10 * D), (1 - |t| / (10 * D)) * J (t + 2 * D)) ≤
        32 * ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ), ‖H u‖ ^ (2 : ℕ) := hStep2
  calc (∫ τ in (0 : ℝ)..(4 * D + 1), J τ)
      ≤ 2 * ∫ t in (-10 * D)..(10 * D), (1 - |t| / (10 * D)) * J (t + 2 * D) := hStep1
    _ ≤ 2 * (32 * ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ), ‖H u‖ ^ (2 : ℕ)) :=
        mul_le_mul_of_nonneg_left hStep2' zero_le_two
    _ = 64 * ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ), ‖H u‖ ^ (2 : ℕ) := by ring
