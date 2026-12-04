import OMAStatements.S_mo_483191
namespace OMA.X_mo_483191

open MeasureTheory Set Filter Real OMA.S_mo_483191
open scoped FourierTransform

private theorem complex_integrable {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable (fun y => (f y : ℂ)) := by
  exact Complex.ofRealCLM.integrable_comp hf

private theorem fourier_cos {f : ℝ → ℝ} (hf : Integrable f) (t : ℝ) :
    (𝓕 (fun y => (f y : ℂ)) t).re = ∫ y, f y * cos (2*π*y*t) := by
  let p : ℝ → ℂ := fun y => Complex.exp ((↑(-2*π*y*t) : ℂ)*Complex.I)
  have hp : Continuous p := by dsimp [p]; fun_prop
  have hnorm : ∀ y, ‖p y‖ = 1 := by
    intro y
    simp [p, Complex.norm_exp, Complex.mul_re]
  have hI := (complex_integrable hf).bdd_mul hp.aestronglyMeasurable
    (Eventually.of_forall fun y => (hnorm y).le)
  rw [fourier_real_eq_integral_exp_smul]
  change (∫ y, p y * (f y : ℂ)).re = _
  change RCLike.re (∫ y, p y * (f y : ℂ)) = _
  rw [← integral_re hI]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  simp [p, RCLike.re, Complex.mul_re, Complex.exp_re, mul_comm, Real.cos_neg]

private theorem fourier_sin_im {f : ℝ → ℝ} (hf : Integrable f) (t : ℝ) :
    (𝓕 (fun y => (f y : ℂ)) t).im = ∫ y, f y * sin (-2*π*y*t) := by
  let p : ℝ → ℂ := fun y => Complex.exp ((↑(-2*π*y*t) : ℂ)*Complex.I)
  have hp : Continuous p := by dsimp [p]; fun_prop
  have hnorm : ∀ y, ‖p y‖ = 1 := by
    intro y
    simp [p, Complex.norm_exp, Complex.mul_re]
  have hI := (complex_integrable hf).bdd_mul hp.aestronglyMeasurable
    (Eventually.of_forall fun y => (hnorm y).le)
  rw [fourier_real_eq_integral_exp_smul]
  change (∫ y, p y * (f y : ℂ)).im = _
  change RCLike.im (∫ y, p y * (f y : ℂ)) = _
  rw [← integral_im hI]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  simp [p, RCLike.im, Complex.mul_im, Complex.exp_im, mul_comm]

private theorem fourier_im_zero {f : ℝ → ℝ} (hf : Integrable f)
    (he : Function.Even f) (t : ℝ) : (𝓕 (fun y => (f y : ℂ)) t).im = 0 := by
  rw [fourier_sin_im hf]
  let F : ℝ → ℝ := fun y => f y * sin (-2*π*y*t)
  have hneg : (fun y => F (-y)) = fun y => -F y := by
    funext y
    simp [F, he y, Real.sin_neg]
  have h := integral_neg_eq_self (f := F) volume
  rw [hneg, integral_neg] at h
  change (∫ y, F y) = 0
  linarith

private theorem cos_kernel (x y : ℝ) :
    (∫ t in (0:ℝ)..x, cos (2*π*y*t)) = sineKernel x y := by
  by_cases hy : y = 0
  · simp [hy, sineKernel]
  let k : ℝ := 2*π*y
  have hk : k ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hy
  let H : ℝ → ℝ := fun t => sin (k*t)/k
  have hd (t : ℝ) : HasDerivAt H (cos (k*t)) t := by
    have h := ((Real.hasDerivAt_sin (k*t)).comp t ((hasDerivAt_id t).const_mul k)).div_const k
    simpa [H, Function.comp_def, mul_div_cancel_right₀ _ hk] using h
  have hi : IntervalIntegrable (fun t => cos (k*t)) volume 0 x :=
    (continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi
  simpa [H, k, sineKernel, hy] using h

private theorem interval_fourier {f : ℝ → ℝ} (hf : Integrable f) (hc : Continuous f)
    {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in (0:ℝ)..x, (𝓕 (fun y => (f y : ℂ)) t).re) =
      ∫ y, f y * sineKernel x y := by
  let ν := volume.restrict (Ioc (0:ℝ) x)
  have : IsFiniteMeasure ν := ⟨by
    unfold ν
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  let F (t y : ℝ) := f y * cos (2*π*y*t)
  have hcont : Continuous (Function.uncurry F) := by dsimp [F, Function.uncurry]; fun_prop
  have hI : Integrable (Function.uncurry F) (ν.prod volume) := by
    apply (hf.norm.comp_snd ν).mono' hcont.aestronglyMeasurable
    apply Eventually.of_forall
    intro z
    dsimp [Function.uncurry, F]
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  rw [intervalIntegral.integral_of_le hx]
  simp_rw [fourier_cos hf]
  change (∫ t, (∫ y, F t y) ∂ν) = _
  rw [integral_integral_swap hI]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp [F]
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hx, cos_kernel]

private theorem cumulative_formula {F : ℝ → ℝ} (hi : Integrable F) (he : Function.Even F)
    {total : ℝ} (ht : (∫ y, F y) = total) :
    (∀ x, 0 ≤ ∫ t in Iic x, F t) ↔
      (∀ x : ℝ, 0 ≤ x → |∫ t in (0:ℝ)..x, F t| ≤ total/2) := by
  let C : ℝ → ℝ := fun x => ∫ t in Iic x, F t
  have hs (x : ℝ) : C x + C (-x) = total := by
    have hr : C (-x) = ∫ t in Ioi x, F t := by
      calc
        C (-x) = ∫ t in Iic (-x), F (-t) :=
          setIntegral_congr_fun measurableSet_Iic fun t _ => (he t).symm
        _ = _ := by rw [integral_comp_neg_Iic, neg_neg]
    rw [hr]
    simpa [C, compl_Iic, ht] using integral_add_compl measurableSet_Iic hi (s := Iic x)
  have h0 : C 0 = total/2 := by
    have hh := hs 0
    rw [neg_zero] at hh
    linarith
  have hb (x : ℝ) (hx : 0 ≤ x) : C x = total/2 + ∫ t in (0:ℝ)..x, F t := by
    have hu : Iic (0:ℝ) ∪ Ioc 0 x = Iic x := by
      ext y
      simp only [mem_union, mem_Iic, mem_Ioc]
      constructor
      · rintro (h|h)
        · exact h.trans hx
        · exact h.2
      · intro h
        rcases le_or_gt y 0 with hy|hy
        · exact Or.inl hy
        · exact Or.inr ⟨hy,h⟩
    have hdj : Disjoint (Iic (0:ℝ)) (Ioc 0 x) := Set.disjoint_left.mpr fun y hy hy' =>
      not_lt_of_ge hy hy'.1
    calc
      C x = ∫ t in Iic (0:ℝ) ∪ Ioc 0 x, F t := by rw [hu]
      _ = C 0 + ∫ t in (0:ℝ)..x, F t := by
        rw [setIntegral_union hdj measurableSet_Ioc hi.integrableOn hi.integrableOn,
          intervalIntegral.integral_of_le hx]
      _ = _ := by rw [h0]
  change (∀ x, 0 ≤ C x) ↔ _
  constructor
  · intro h x hx
    have hpos := h x
    have hneg := h (-x)
    have hsum := hs x
    rw [hb x hx] at hpos hsum
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro h x
    rcases le_total 0 x with hx|hx
    · have hh := (abs_le.mp (h x hx)).1
      rw [hb x hx]
      linarith
    · have hz : 0 ≤ -x := neg_nonneg.mpr hx
      have hh := (abs_le.mp (h (-x) hz)).2
      have hsum := hs (-x)
      rw [hb (-x) hz, neg_neg] at hsum
      linarith

theorem result : type_of% @OMA.S_mo_483191.main := by
  intro f he hc hf hF
  refine ⟨fourier_im_zero hf he, ?_⟩
  let F : ℝ → ℝ := fun t => (𝓕 (fun y => (f y : ℂ)) t).re
  have hFi : Integrable F := hF.re
  have hFe : Function.Even F := by
    intro x
    dsimp [F]
    simp_rw [fourier_cos hf, mul_neg, Real.cos_neg]
  have htot : (∫ t, F t) = f 0 := by
    have h := (complex_integrable hf).fourierInv_fourier_eq hF
      ((Complex.continuous_ofReal.comp hc).continuousAt (x := (0:ℝ)))
    rw [fourierInv_eq', show (fun v : ℝ => Complex.exp (↑(2 * π * inner ℝ v (0:ℝ)) *
      Complex.I) • (𝓕 (fun y => (f y : ℂ)) v)) = 𝓕 (fun y => (f y : ℂ)) by
      funext v; simp] at h
    have hreal := congrArg (RCLike.re (K := ℂ)) h
    rw [← integral_re hF] at hreal
    exact hreal
  rw [cumulative_formula hFi hFe htot]
  exact forall_congr' fun x => imp_congr_right fun hx => by rw [interval_fourier hf hc hx]

end OMA.X_mo_483191

theorem OMA.solution : type_of% @OMA.S_mo_483191.main := OMA.X_mo_483191.result
