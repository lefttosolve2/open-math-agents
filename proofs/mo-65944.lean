import OMAStatements.S_mo_65944

namespace OMA.P65944

open OMA.S_mo_65944 MeasureTheory Filter Set Complex Metric Function
open scoped Topology Convolution ContDiff

variable {γ : ℝ → ℂ} {f : ℂ → ℂ}

lemma expandMom (hγ : ContDiff ℝ 1 γ) (a b : ℂ) :
    contourTest γ (fun t => a * ((γ t).re : ℂ) + b * ((γ t).im : ℂ)) =
    a * contourTest γ (fun t => ((γ t).re : ℂ)) + b * contourTest γ (fun t => ((γ t).im : ℂ)) := by
  have hv := hγ.continuous_deriv (by decide)
  unfold contourTest
  simp_rw [add_mul,mul_assoc]
  rw [intervalIntegral.integral_add,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  all_goals apply Continuous.intervalIntegrable <;> fun_prop (disch := assumption)

lemma linearTest (hγ : ContDiff ℝ 1 γ) (hcl : γ 0 = γ 1) :
    contourTest γ γ = 0 := by
  have hv := hγ.continuous_deriv (by decide)
  have hh (t : ℝ) : HasDerivAt (fun s => γ s * γ s / 2) (γ t * deriv γ t) t := by
    have h := ((hγ.differentiable (by decide)) t).hasDerivAt
    apply ((h.mul h).div_const 2).congr_deriv
    change (deriv γ t * γ t + γ t * deriv γ t) / 2 = _
    ring
  rw [contourTest,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hh t) (by
    apply Continuous.intervalIntegrable; exact hγ.continuous.mul hv),hcl,sub_self]

lemma momentCR (hγ : ContDiff ℝ 1 γ) (hcl : γ 0 = γ 1)
    (harea : contourTest γ (fun t => ((γ t).im : ℂ)) ≠ 0) (L : ℂ →L[ℝ] ℂ)
    (hl : contourTest γ (fun t => L (γ t)) = 0) : L I = I • L 1 := by
  have hbase (w : ℂ) : L w = L 1 * (w.re : ℂ) + L I * (w.im : ℂ) := by
    calc L w = L (w.re • (1 : ℂ) + w.im • I) := by
           congr 1
           simpa [Complex.real_smul] using w.re_add_im.symm
         _ = _ := by rw [map_add,map_smul,map_smul]; simp only [Complex.real_smul]; ring
  rw [show (fun t => L (γ t)) = (fun t => L 1 * ((γ t).re:ℂ) + L I * ((γ t).im:ℂ)) from
    funext fun t => hbase (γ t)] at hl
  rw [expandMom hγ] at hl
  have hz := expandMom hγ 1 I
  have hf : (fun t => (1:ℂ) * ((γ t).re:ℂ) + I * ((γ t).im:ℂ)) = γ := by
    funext t; simpa [mul_comm] using (γ t).re_add_im
  rw [hf,linearTest hγ hcl,one_mul] at hz
  have hh : (L I - I * L 1) * contourTest γ (fun t => ((γ t).im : ℂ)) = 0 := by
    linear_combination hl + (L 1) * hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right harea)

lemma firstVariation (hγ : ContDiff ℝ 1 γ) (hf : ContDiff ℝ 1 f) (z : ℂ) :
    HasDerivAt (fun r : ℝ => contourTest γ (fun t => f (z+r • γ t)))
      (contourTest γ (fun t => fderiv ℝ f z (γ t))) 0 := by
  let F (r t : ℝ) := f (z+r • γ t) * deriv γ t
  let D (r t : ℝ) := fderiv ℝ f (z+r • γ t) (γ t) * deriv γ t
  have hv := hγ.continuous_deriv (by decide)
  have hc := hf.continuous_fderiv (by decide)
  have hF (r : ℝ) : Continuous (F r) := by dsimp [F]; fun_prop (disch := assumption)
  have hD : Continuous (Function.uncurry D) := by
    dsimp [D,Function.uncurry]; fun_prop (disch := assumption)
  obtain ⟨C,hC⟩ := (isCompact_Icc (α := ℝ) (a := -1) (b := 1) |>.prod
    (isCompact_Icc (α := ℝ) (a := 0) (b := 1))).exists_bound_of_continuousOn hD.continuousOn
  have hd (r t : ℝ) : HasDerivAt (fun s => F s t) (D r t) r := by
    have hh : HasDerivAt (fun s : ℝ => z+s • γ t) (γ t) r := by
      simpa using ((hasDerivAt_id r).smul_const (γ t)).const_add z
    exact (((hf.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt r hh).mul_const _)
  have hh := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0:ℝ)) (b := 1) (F := F) (F' := D) (x₀ := (0:ℝ))
    (s := Ioo (-1) 1) (bound := fun _ => C) (Ioo_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall (fun r => (hF r).aestronglyMeasurable))
    ((hF 0).intervalIntegrable _ _) ((hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall (fun t ht r hr => hC (r,t) ⟨⟨hr.1.le,hr.2.le⟩,
      ⟨(by simpa using ht : 0 < t ∧ t ≤ 1).1.le,(by simpa using ht : 0 < t ∧ t ≤ 1).2⟩⟩))
    (intervalIntegrable_const) (Eventually.of_forall fun t _ r _ => hd r t)
  simpa [contourTest,F,D] using hh.2

lemma smoothCase (hγ : ContDiff ℝ 1 γ) (hcl : γ 0 = γ 1)
    (harea : contourTest γ (fun t => ((γ t).im : ℂ)) ≠ 0) (hf : ContDiff ℝ 1 f)
    (ht : ∀ (z : ℂ) (r : ℝ), 0 < r → contourTest γ (fun t => f (z+r • γ t)) = 0) :
    Differentiable ℂ f := by
  intro z
  have hd := firstVariation hγ hf z
  have h0 : contourTest γ (fun t => f (z+(0:ℝ) • γ t)) = 0 := by
    have hv := hγ.continuous_deriv (by decide)
    simp only [zero_smul,add_zero,contourTest,intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hγ.differentiable (by decide) x)
      (hv.intervalIntegrable _ _),hcl,sub_self,mul_zero]
  have he : EqOn (fun r : ℝ => contourTest γ (fun t => f (z+r • γ t))) (fun _ => 0) (Ici 0) :=
    fun r hr => by
      rcases eq_or_lt_of_le (show 0 ≤ r from hr) with he|hl
      · subst r; exact h0
      · exact ht z r hl
  have hz : contourTest γ (fun t => fderiv ℝ f z (γ t)) = 0 := by
    have hx := (hasDerivAt_const (x := (0:ℝ)) (c := (0:ℂ))).hasDerivWithinAt.congr he h0
    exact UniqueDiffWithinAt.eq_deriv (Ici 0) (uniqueDiffWithinAt_Ici 0) hd.hasDerivWithinAt hx
  exact differentiableAt_complex_iff_differentiableAt_real.mpr
    ⟨hf.differentiable (by decide) z,momentCR hγ hcl harea _ hz⟩

noncomputable def moll (φ : ContDiffBump (0:ℂ)) (f : ℂ → ℂ) : ℂ → ℂ :=
  (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f)

lemma mollTest (φ : ContDiffBump (0:ℂ)) (hγ : ContDiff ℝ 1 γ) (hf : Continuous f)
    (ht : ∀ (z : ℂ) (r : ℝ), 0 < r → contourTest γ (fun t => f (z+r • γ t)) = 0)
    (z : ℂ) (r : ℝ) (hr : 0 < r) : contourTest γ (fun t => moll φ f (z+r • γ t)) = 0 := by
  let g := φ.normed (volume : Measure ℂ)
  let K := tsupport g
  have hK : IsCompact K := φ.hasCompactSupport_normed
  have hg : Continuous g := φ.continuous_normed
  have hv := hγ.continuous_deriv (by decide)
  let F (t : ℝ) (y : ℂ) := (g y • f ((z+r • γ t)-y)) * deriv γ t
  have hct : Continuous (Function.uncurry F) := by
    dsimp [F,Function.uncurry]; fun_prop (disch := assumption)
  have hI : Integrable (Function.uncurry F)
      (((volume : Measure ℝ).restrict (uIoc 0 1)).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict]
    apply IntegrableOn.mono_set (hct.continuousOn.integrableOn_compact ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod hK))
    exact Set.prod_mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self) (Subset.rfl)
  have he (t : ℝ) : moll φ f (z+r • γ t) * deriv γ t = ∫ y in K, F t y := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => ?_)]
    · simp only [moll,convolution_lsmul,F,g, integral_mul_const]
    · have hzero : g y = 0 := by
        by_contra h; exact hy (subset_tsupport g h)
      simp [F,hzero]
  unfold contourTest
  simp_rw [he]
  rw [intervalIntegral_integral_swap hI]
  have hz (y : ℂ) : (∫ t in (0:ℝ)..1, F t y) = 0 := by
    have heq (t : ℝ) : F t y = g y • (f ((z-y)+r • γ t) * deriv γ t) := by
      change (g y • f (z+r • γ t-y)) * deriv γ t = _
      rw [show z+r • γ t-y = z-y+r • γ t by abel,smul_mul_assoc]
    simp_rw [heq,intervalIntegral.integral_smul]
    change g y • contourTest γ (fun t => f ((z-y)+r • γ t)) = 0
    rw [ht _ _ hr,smul_zero]
  simp [hz]

noncomputable def bump (n : ℕ) : ContDiffBump (0:ℂ) :=
  ⟨(1/(n+1))/2,1/(n+1), by positivity,half_lt_self (by positivity)⟩

lemma bumpLimit : Tendsto (fun n => (bump n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

lemma mollLimit (hf : Continuous f) :
    TendstoLocallyUniformly (fun n => moll (bump n) f) f atTop := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro z
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 z
  have hy : Tendsto (fun p : ℕ × ℂ => moll (bump p.1) f p.2) l (𝓝 (f z)) := by
    apply ContDiffBump.convolution_tendsto_right (φ := fun p : ℕ × ℂ => bump p.1)
      (g := fun _ => f) (x₀ := z) (l := l)
    · exact bumpLimit.comp tendsto_fst
    · exact Eventually.of_forall fun _ => hf.aestronglyMeasurable
    · exact (hf.tendsto z).comp tendsto_snd
    · exact tendsto_snd
  exact (((hf.tendsto z).comp tendsto_snd).prodMk_nhds hy).mono_right (nhds_le_uniformity _)

end OMA.P65944

open OMA.S_mo_65944 OMA.P65944 MeasureTheory Filter Set in
theorem OMA.solution : type_of% @OMA.S_mo_65944.main := by
  intro γ hγ hcl harea f hf ht
  apply differentiableOn_univ.mp
  apply (tendstoLocallyUniformlyOn_univ.mpr (mollLimit hf)).differentiableOn _ isOpen_univ
  apply Eventually.of_forall
  intro n
  apply Differentiable.differentiableOn
  apply smoothCase hγ hcl harea _ (mollTest (bump n) hγ hf ht)
  exact (bump n).hasCompactSupport_normed.contDiff_convolution_left _
    (bump n).contDiff_normed hf.locallyIntegrable

