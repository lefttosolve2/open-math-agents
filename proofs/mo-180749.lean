import OMAStatements.S_mo_180749
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

/- The crux is that for every h : ℝ → ℝ and every r : ℝ with r > 0,
if h is smooth at 0, h(0) = 0, and h'(0) ≠ 0, then the function
x ↦ ((1 + spike(h(x))) h'(x)^2 - 1) / x^2 is not Lebesgue integrable
on (-r,r), where spike(t) = |t| / (1 + log(1 + |t|) - log|t|).
The symmetric sum removes the linear term of the smooth factor. -/

open OMA.S_mo_180749 MeasureTheory Set Filter Asymptotics Bornology
open scoped ContDiff Manifold Topology RealInnerProductSpace Interval

namespace OMA.MO180749

private noncomputable def weight (r : ℝ) : ℝ :=
  (1 + Real.log (1 + r) - Real.log r)⁻¹

private noncomputable def spike (x : ℝ) : ℝ := |x| * weight |x|

private theorem weight_denom_pos {x : ℝ} (hx : 0 < x) :
    0 < 1 + Real.log (1 + x) - Real.log x := by
  have h := Real.log_lt_log hx (show x < 1 + x by linarith)
  linarith

private theorem spike_zero : spike 0 = 0 := by simp [spike]

private theorem spike_nonneg (x : ℝ) : 0 ≤ spike x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [spike_zero]
  · exact mul_nonneg (abs_nonneg x) (inv_nonneg.mpr (weight_denom_pos (abs_pos.mpr hx)).le)

private theorem weight_tendsto : Tendsto weight (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply tendsto_inv_atTop_zero.comp
  have h : Tendsto (fun x : ℝ => 1 - Real.log x) (𝓝[>] (0 : ℝ)) atTop := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      tendsto_atTop_add_const_left _ (1 : ℝ)
        (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  apply tendsto_atTop_mono' _ ?_ h
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
  have hx₀ : 0 < x := hx
  linarith [Real.log_nonneg (show 1 ≤ 1 + x by linarith)]

private theorem spike_deriv_zero : HasDerivAt spike 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h := weight_tendsto.comp tendsto_abs_nhdsNE_zero
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ))] with x hx
  have hx₀ : x ≠ 0 := hx
  have hW : 0 ≤ weight |x| := inv_nonneg.mpr (weight_denom_pos (abs_pos.mpr hx₀)).le
  simp only [Function.comp_apply, zero_add, spike_zero, sub_zero, smul_eq_mul]
  simp only [spike, Real.norm_eq_abs, abs_mul, abs_inv, abs_abs, abs_of_nonneg hW]
  rw [← mul_assoc, inv_mul_cancel₀ (abs_pos.mpr hx₀).ne', one_mul]

private theorem weight_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt weight (weight x ^ 2 / (x * (1 + x))) x := by
  have hz : 0 < 1 + x := by linarith
  have h₁ : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
  have h₂ := ((Real.hasDerivAt_log hz.ne').comp x h₁).const_add 1
  have h₃ := h₂.sub (Real.hasDerivAt_log hx.ne')
  convert! h₃.inv (weight_denom_pos hx).ne' using 1 <;> try rfl
  simp only [weight, Pi.sub_apply, Function.comp_apply, inv_pow]
  field_simp
  <;> ring

private noncomputable def speed (x : ℝ) : ℝ := weight x + weight x ^ 2 / (1 + x)

private theorem radial_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => y * weight y) (speed x) x := by
  convert! (hasDerivAt_id x).mul (weight_deriv hx) using 1 <;> try rfl
  simp only [speed, id_eq]
  field_simp
  <;> ring

private theorem speed_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt speed ((weight x ^ 2 + 2 * weight x ^ 3) / (x * (1 + x)^2)) x := by
  have hz : 0 < 1 + x := by linarith
  have h₁ : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
  convert! (weight_deriv hx).add (((weight_deriv hx).pow 2).div h₁ hz.ne') using 1 <;> try rfl
  simp only [Pi.pow_apply]
  field_simp
  <;> ring

private theorem speed_pos {x : ℝ} (hx : 0 < x) : 0 < speed x := by
  have h := inv_pos.mpr (weight_denom_pos hx)
  have hn : 0 ≤ weight x ^ 2 / (1 + x) := div_nonneg (sq_nonneg _) (by linarith)
  exact add_pos_of_pos_of_nonneg h hn

private theorem spike_deriv_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt spike (speed x) x := by
  apply (radial_deriv hx).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  simp [spike, abs_of_pos (show 0 < y from hy)]

private theorem spike_deriv_neg {x : ℝ} (hx : x < 0) :
    HasDerivAt spike (-speed (-x)) x := by
  have h := (radial_deriv (neg_pos.mpr hx)).comp x (hasDerivAt_id x).neg
  apply (show HasDerivAt (fun y => (-y) * weight (-y)) (-speed (-x)) x by simpa [Function.comp_def] using h).congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hx] with y hy
  simp [spike, abs_of_neg (show y < 0 from hy)]

private theorem spike_differentiable : Differentiable ℝ spike := by
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact (spike_deriv_neg hx).differentiableAt
  · exact spike_deriv_zero.differentiableAt
  · exact (spike_deriv_pos hx).differentiableAt

private theorem spike_continuous : Continuous spike := spike_differentiable.continuous

private theorem dSpike_deriv_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv spike) ((weight x ^ 2 + 2 * weight x ^ 3) / (x * (1 + x)^2)) x := by
  apply (speed_deriv hx).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact (spike_deriv_pos hy).deriv

private theorem dSpike_differentiable {x : ℝ} (hx : x ≠ 0) :
    DifferentiableAt ℝ (deriv spike) x := by
  rcases lt_or_gt_of_ne hx with h | h
  · have hd : DifferentiableAt ℝ (fun y : ℝ => -speed (-y)) x :=
      (((speed_deriv (neg_pos.mpr h)).differentiableAt.comp x differentiableAt_id.neg).neg)
    apply hd.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with y hy
    exact (spike_deriv_neg hy).deriv
  · exact (dSpike_deriv_pos h).differentiableAt

private theorem dSpike_continuous : Continuous (deriv spike) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    have H₁ : Tendsto (fun x : ℝ => 1 + x) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hc : ContinuousAt (fun x : ℝ => 1 + x) 0 := by fun_prop
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have H : Tendsto speed (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      unfold speed
      have H := weight_tendsto.add ((weight_tendsto.pow 2).div H₁ one_ne_zero)
      change Tendsto (fun x => weight x + weight x ^ 2 / (1 + x)) _ _ at H
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, add_zero] using H
    rw [ContinuousAt, spike_deriv_zero.deriv]
    have he : (fun x : ℝ => ‖deriv spike x‖) =ᶠ[𝓝[≠] 0] (speed ∘ abs) := by
      filter_upwards [self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ))] with y hy
      have hy₀ : y ≠ 0 := hy
      rcases lt_or_gt_of_ne hy₀ with hn | hp
      · simp [Real.norm_eq_abs, (spike_deriv_neg hn).deriv, abs_of_neg hn, abs_of_pos (speed_pos (neg_pos.mpr hn))]
      · simp [Real.norm_eq_abs, (spike_deriv_pos hp).deriv, abs_of_pos hp, abs_of_pos (speed_pos hp)]
    have hpunct : Tendsto (deriv spike) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr ((H.comp tendsto_abs_nhdsNE_zero).congr' he.symm)
    have hunion : ({0}ᶜ : Set ℝ) ∪ {0} = univ := compl_union_self _
    have heq : 𝓝 (0 : ℝ) = 𝓝[≠] 0 ⊔ 𝓝[{0}] 0 := by rw [← nhdsWithin_union, hunion, nhdsWithin_univ]
    nth_rw 1 [heq]
    rw [tendsto_sup]
    refine ⟨hpunct, ?_⟩
    rw [nhdsWithin_singleton]
    simpa only [spike_deriv_zero.deriv] using tendsto_pure_nhds (deriv spike) (0 : ℝ)
  · exact (dSpike_differentiable hx).continuousAt

private theorem dSpike_mono : Monotone (deriv spike) := by
  have hp : MonotoneOn (deriv spike) (Ioi (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _) dSpike_continuous.continuousOn
    · rw [isOpen_Ioi.interior_eq]
      exact fun x hx => (dSpike_deriv_pos hx).differentiableAt.differentiableWithinAt
    · rw [isOpen_Ioi.interior_eq]
      intro x hx
      rw [(dSpike_deriv_pos hx).deriv]
      have hW : 0 < weight x := inv_pos.mpr (weight_denom_pos hx)
      have hx₀ : 0 < x := hx
      positivity
  intro x y hxy
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · have H := hp (show -y ∈ Ioi 0 from neg_pos.mpr hy) (show -x ∈ Ioi 0 from neg_pos.mpr hx) (neg_le_neg hxy)
      rw [(spike_deriv_pos (neg_pos.mpr hy)).deriv, (spike_deriv_pos (neg_pos.mpr hx)).deriv] at H
      rw [(spike_deriv_neg hx).deriv, (spike_deriv_neg hy).deriv]
      linarith
    · rw [(spike_deriv_neg hx).deriv, spike_deriv_zero.deriv]
      linarith [speed_pos (neg_pos.mpr hx)]
    · rw [(spike_deriv_neg hx).deriv, (spike_deriv_pos hy).deriv]
      linarith [speed_pos (neg_pos.mpr hx), speed_pos hy]
  · rcases hxy.eq_or_lt with rfl | hy
    · rfl
    · rw [spike_deriv_zero.deriv, (spike_deriv_pos hy).deriv]
      exact (speed_pos hy).le
  · exact hp hx (hx.trans_le hxy) hxy

private theorem model_nonintegrable {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    ¬ IntegrableOn (fun x : ℝ => 1 / (x * (1 - Real.log (c * x)))) (Ioo 0 b) := by
  let F : ℝ → ℝ := fun x => Real.log (1 - Real.log (c * x))
  have hsmall : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ c * x < 1 := by
    have h : ∀ᶠ x : ℝ in 𝓝 0, c * x < 1 :=
      (isOpen_lt (continuous_const.mul continuous_id) continuous_const).mem_nhds (by simp)
    have hx : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
    exact hx.and (h.filter_mono nhdsWithin_le_nhds)
  have hd : ∀ᶠ x : ℝ in 𝓝[>] 0,
      HasDerivAt F (-(1 / (x * (1 - Real.log (c * x))))) x := by
    filter_upwards [hsmall] with x hx
    have hcx : 0 < c * x := mul_pos hc hx.1
    have hlog : 0 < 1 - Real.log (c * x) := by
      have := Real.log_neg hcx hx.2
      linarith
    have hlin : HasDerivAt (fun y : ℝ => c * y) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have h₁ := (Real.hasDerivAt_log hcx.ne').comp x hlin
    have h₂ := h₁.const_sub 1
    have h₃ := (Real.hasDerivAt_log hlog.ne').comp x h₂
    convert! h₃ using 1 <;> try rfl
    field_simp [hc.ne', hx.1.ne', hlog.ne']
  have ht : Tendsto (fun x : ℝ => c * x) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have H : ContinuousAt (fun x : ℝ => c * x) 0 := by fun_prop
      simpa using H.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [hsmall] with x hx using mul_pos hc hx.1
  have hu : Tendsto (fun x : ℝ => ‖F x‖) (𝓝[>] 0) atTop := by
    apply tendsto_norm_atTop_atTop.comp
    apply Real.tendsto_log_atTop.comp
    simpa only [sub_eq_add_neg, Function.comp_def] using
      tendsto_atTop_add_const_left _ (1 : ℝ)
        (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp ht))
  refine not_integrableOn_of_tendsto_norm_atTop_of_deriv_isBigO_filter (𝓝[>] 0)
    (Ioo_mem_nhdsGT hb) (hd.mono fun _ h => h.differentiableAt) hu ?_
  have he : deriv F =ᶠ[𝓝[>] 0] (fun x : ℝ => -(1 / (x * (1 - Real.log (c * x))))) :=
    hd.mono fun x h => h.deriv
  exact he.isBigO.trans (isBigO_of_le _ fun x => by simp)

private theorem weighted_zero {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousAt f 0)
    (hi : IntegrableOn (fun x => f x / x ^ 2) (Ioo (-r) r)) : f 0 = 0 := by
  by_contra h
  let C := |f 0| / 2
  have hC : 0 < C := half_pos (abs_pos.mpr h)
  have he : ∀ᶠ x in 𝓝[>] (0 : ℝ), C < |f x| :=
    (ContinuousAt.eventually_lt (f := fun _ : ℝ => C) continuousAt_const hf.abs
      (by dsimp [C]; linarith [abs_pos.mpr h])).filter_mono nhdsWithin_le_nhds
  obtain ⟨b, hb, hp⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp (he.and (Ioo_mem_nhdsGT hr))
  have hsub : Ioo 0 b ⊆ Ioo (-r) r := fun x hx => ⟨by linarith [hx.1], (hp hx).2.2⟩
  have hbad : IntegrableOn (fun x : ℝ => x ^ (-(2 : ℝ))) (Ioo 0 b) := by
    apply (hi.mono_set hsub).norm.const_mul C⁻¹ |>.mono'
    · exact (measurable_id.pow_const _).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hx0 : 0 < x := hx.1
      simp only [Real.rpow_neg hx0.le, Real.rpow_two, norm_inv, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg x), abs_div]
      have hL : 1 ≤ C⁻¹ * |f x| := by
        rw [← div_eq_inv_mul, le_div_iff₀ hC, one_mul]
        exact (hp hx).1.le
      calc
        (x ^ 2)⁻¹ = 1 / x ^ 2 := (one_div _).symm
        _ ≤ (C⁻¹ * |f x|) / x ^ 2 := div_le_div_of_nonneg_right hL (sq_nonneg _)
        _ = _ := by ring
  exact (not_lt_of_ge (by norm_num : (-(2 : ℝ)) ≤ -1))
    ((intervalIntegral.integrableOn_Ioo_rpow_iff hb).mp hbad)

private theorem quadratic_bound {a : ℝ → ℝ} (ha : ContDiffAt ℝ 2 a 0)
    (ha₀ : a 0 = 0) (ha₁ : deriv a 0 = 0) :
    ∃ C > (0 : ℝ), ∃ b > (0 : ℝ), ContinuousOn a (Ioo 0 b) ∧
      ∀ x ∈ Ioo 0 b, |a x| ≤ C * x ^ 2 := by
  have hd : DifferentiableAt ℝ (deriv a) 0 :=
    (ha.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  obtain ⟨C, hC, h⟩ := hd.hasDerivAt.isBigO_sub.exists_pos
  have he : ∀ᶠ x in 𝓝[>] (0 : ℝ), |deriv a x| ≤ C * |x| := by
    simpa [ha₁, Real.norm_eq_abs] using h.bound.filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  obtain ⟨b, hb, hbnd⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp he
  obtain ⟨s, hs, hsa⟩ := ha.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨C, hC, min b δ, lt_min hb hδ, hsa.continuousOn.mono ?_, ?_⟩
  · intro x hx
    apply hδs
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hx.1] using hx.2.trans_le (min_le_right b δ)
  intro x hx
  have hx0 : 0 < x := hx.1
  have hxδ : x < δ := hx.2.trans_le (min_le_right _ _)
  have hsub : Icc 0 x ⊆ s := by
    intro y hy
    apply hδs
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg hy.1] using hy.2.trans_lt hxδ
  obtain ⟨y, hy, hdy⟩ := exists_deriv_eq_slope a hx0
    (hsa.continuousOn.mono hsub)
    ((hsa.differentiableOn (by norm_num)).mono (Ioo_subset_Icc_self.trans hsub))
  have hyb : y ∈ Ioo 0 b := ⟨hy.1, hy.2.trans (hx.2.trans_le (min_le_left _ _))⟩
  have hM := hbnd hyb
  rw [hdy, ha₀, sub_zero, sub_zero, abs_div, abs_of_pos hx0, abs_of_pos hy.1] at hM
  calc
    |a x| ≤ C * y * x := (div_le_iff₀ hx0).mp hM
    _ ≤ C * x ^ 2 := by nlinarith [mul_nonneg (mul_nonneg hC.le hx0.le) (sub_nonneg.mpr hy.2.le)]

private theorem spike_lower {y c x : ℝ} (hx : 0 < x) (hc : 0 < c)
    (hcy : c * x ≤ |y|) (hy : |y| < 1) :
    c * x / (1 - Real.log ((c / 2) * x)) ≤ spike y := by
  have hcx := mul_pos hc hx
  have hy₀ := hcx.trans_le hcy
  have h₁ := Real.log_le_log hcx hcy
  have h₂ := Real.log_le_log (by linarith : (0 : ℝ) < 1 + |y|) (by linarith : 1 + |y| ≤ 2)
  have h₃ : Real.log ((c / 2) * x) = Real.log (c * x) - Real.log 2 := by
    rw [show c / 2 * x = (c * x) / 2 by ring, Real.log_div hcx.ne' (by norm_num)]
  have hd := weight_denom_pos hy₀
  have hD : 1 + Real.log (1 + |y|) - Real.log |y| ≤ 1 - Real.log (c / 2 * x) := by
    rw [h₃]
    linarith
  unfold spike weight
  rw [← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_right hcy (hd.trans_le hD).le).trans
    (div_le_div_of_nonneg_left (abs_nonneg y) hd hD)

private theorem pullback_nonintegrable {h : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hh : ContDiffAt ℝ ∞ h 0) (hzero : h 0 = 0) (hder : deriv h 0 ≠ 0) :
    ¬ IntegrableOn (fun x : ℝ => ((1 + spike (h x)) * deriv h x ^ 2 - 1) / x ^ 2)
      (Ioo (-r) r) := by
  intro hi
  let a : ℝ → ℝ := fun x => deriv h x ^ 2 - 1
  let F : ℝ → ℝ := fun x => (1 + spike (h x)) * deriv h x ^ 2 - 1
  let A : ℝ → ℝ := fun x => a x + a (-x)
  have hd : ContDiffAt ℝ ∞ (deriv h) 0 := hh.derivWithin (by simp)
  have ha : ContDiffAt ℝ ∞ a 0 := (hd.pow 2).sub contDiffAt_const
  have hn : ContDiffAt ℝ ∞ (fun x : ℝ => -x) 0 := contDiffAt_id.neg
  have ha' : ContDiffAt ℝ ∞ (fun x => a (-x)) 0 :=
    by
    have H : ContDiffAt ℝ ∞ a (-(0 : ℝ)) := by simpa using ha
    exact H.comp 0 hn
  have hA : ContDiffAt ℝ ∞ A 0 := ha.add ha'
  have hF : ContinuousAt F 0 :=
    ((continuousAt_const.add (spike_continuous.continuousAt.comp hh.continuousAt)).mul
      (hd.continuousAt.pow 2)).sub continuousAt_const
  have ha₀ : a 0 = 0 := by
    simpa [F, a, hzero, spike_zero] using weighted_zero hr hF hi
  have hA₀ : A 0 = 0 := by simp [A, ha₀]
  have hA₁ : deriv A 0 = 0 := by
    have H := (ha.differentiableAt (by simp)).hasDerivAt
    have H₁ := H.comp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).neg) (by simp)
    have he := (H.add H₁).deriv
    change deriv A 0 = _ at he
    simpa using he
  obtain ⟨C, hC, b, hb, hBc, hB⟩ := quadratic_bound (hA.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))) hA₀ hA₁
  let k := |deriv h 0| / 2
  have hk : 0 < k := half_pos (abs_pos.mpr hder)
  have hlin : ∀ᶠ x : ℝ in 𝓝[>] 0, k * x ≤ |h x| := by
    have H := (hh.differentiableAt (by simp)).hasDerivAt.isLittleO.def hk
    filter_upwards [H.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))),
      self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx hx₀
    have hxpos : 0 < x := hx₀
    simp only [hzero, sub_zero, Real.norm_eq_abs, smul_eq_mul, abs_of_pos hxpos] at hx
    have hm := abs_sub_abs_le_abs_sub (x * deriv h 0) (h x)
    rw [abs_sub_comm (x * deriv h 0), abs_mul, abs_of_pos hxpos] at hm
    dsimp [k] at hx ⊢
    linarith
  have hs : ∀ᶠ x : ℝ in 𝓝[>] 0, |h x| < 1 := by
    exact (hh.continuousAt.abs.eventually_lt (g := fun _ : ℝ => 1) continuousAt_const
      (by simp [hzero])).filter_mono nhdsWithin_le_nhds
  have hw : ∀ᶠ x : ℝ in 𝓝[>] 0, (1 / 2 : ℝ) < deriv h x ^ 2 := by
    have hsq : deriv h 0 ^ 2 = 1 := by linarith [show deriv h 0 ^ 2 - 1 = 0 from ha₀]
    have hw : ContinuousAt (fun x => deriv h x ^ 2) 0 := hd.continuousAt.pow 2
    exact (ContinuousAt.eventually_lt (f := fun _ => (1 / 2 : ℝ)) continuousAt_const hw
      (by change 1 / 2 < deriv h 0 ^ 2; rw [hsq]; norm_num)).filter_mono nhdsWithin_le_nhds
  have hloc := (((hlin.and hs).and hw).and (Ioo_mem_nhdsGT hb)).and (Ioo_mem_nhdsGT hr)
  obtain ⟨d, hd₀, hD⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hloc
  let U := Ioo (0 : ℝ) d
  have hUr : U ⊆ Ioo (-r) r := fun x hx => ⟨by linarith [hx.1], (hD hx).2.2⟩
  have hneg := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding).mpr hi
  have hpre : (fun x : ℝ => -x) ⁻¹' Ioo (-r) r = Ioo (-r) r := by
    ext x
    simp only [mem_preimage, mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [show Neg.neg ⁻¹' Ioo (-r) r = _ from hpre] at hneg
  have hsum : IntegrableOn (fun x => F x / x ^ 2 + F (-x) / x ^ 2) U := by
    have H := (hi.mono_set hUr).add (hneg.mono_set hUr)
    change IntegrableOn (fun x => F x / x ^ 2 + F (-x) / (-x) ^ 2) U at H
    simpa only [neg_sq] using H
  have hAb : ∀ x ∈ U, ‖A x / x ^ 2‖ ≤ C := by
    intro x hx
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg x)]
    exact (div_le_iff₀ (sq_pos_of_pos hx.1)).mpr (hB x (hD hx).1.2)
  have hAc : AEStronglyMeasurable (fun x => A x / x ^ 2) (volume.restrict U) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioo
    exact (hBc.mono (fun _ hx => (hD hx).1.2)).div
      (continuous_id.pow 2).continuousOn (fun x hx => pow_ne_zero _ (ne_of_gt hx.1))
  haveI : IsFiniteMeasure (volume.restrict U) := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  have hAi : IntegrableOn (fun x => A x / x ^ 2) U := by
    exact (integrable_const C).mono' hAc ((ae_restrict_mem measurableSet_Ioo).mono hAb)
  have hS := hsum.sub hAi
  have hM : IntegrableOn (fun x : ℝ => (k / 2) * (1 / (x * (1 - Real.log ((k / 2) * x))))) U := by
    apply hS.mono'
    · exact (by fun_prop : Measurable (fun x : ℝ => (k / 2) * (1 / (x * (1 - Real.log ((k / 2) * x)))))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      obtain ⟨⟨⟨hl, ht⟩, hp⟩, -⟩ := (hD hx).1
      have hx₀ : 0 < x := hx.1
      have hDpos : 0 < 1 - Real.log ((k / 2) * x) := by
        have hsmall : (k / 2) * x < 1 := by linarith [show 0 ≤ k * x from (mul_pos hk hx₀).le]
        linarith [Real.log_neg (mul_pos (half_pos hk) hx₀) hsmall]
      have hL := spike_lower hx₀ hk hl ht
      have hs₀ := spike_nonneg (h x)
      have hs₁ := spike_nonneg (h (-x))
      have he : F x / x ^ 2 + F (-x) / x ^ 2 - A x / x ^ 2 =
          (spike (h x) * deriv h x ^ 2 + spike (h (-x)) * deriv h (-x) ^ 2) / x ^ 2 := by
        simp only [F, A, a]
        ring
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Pi.sub_apply, he]
      apply (le_div_iff₀ (sq_pos_of_pos hx₀)).mpr
      calc
        k / 2 * (1 / (x * (1 - Real.log (k / 2 * x)))) * x ^ 2 =
            (1 / 2) * (k * x / (1 - Real.log (k / 2 * x))) := by field_simp
        _ ≤ _ := by
          nlinarith [mul_nonneg hs₁ (sq_nonneg (deriv h (-x))),
            mul_nonneg hs₀ (sub_nonneg.mpr hp.le)]
  apply model_nonintegrable (half_pos hk) hd₀
  have H := hM.const_mul (k / 2)⁻¹
  simp_rw [← mul_assoc, inv_mul_cancel₀ (half_pos hk).ne', one_mul] at H
  exact H

universe u
private abbrev E := EuclideanSpace ℝ (Fin 1)
private abbrev M := ULift.{u} E

private noncomputable def globalChart : OpenPartialHomeomorph M E :=
  Homeomorph.ulift.toOpenPartialHomeomorph

private theorem global_source : globalChart.source = (univ : Set M) := rfl

private noncomputable instance : ChartedSpace E M :=
  globalChart.singletonChartedSpace global_source

private instance : IsManifold 𝓘(ℝ, E) ∞ M :=
  globalChart.isManifold_singleton global_source

private instance : SecondCountableTopology M :=
  (Homeomorph.ulift : M ≃ₜ E).secondCountableTopology

private theorem achart_eq (x y : M) : achart E x = achart E y :=
  Subtype.ext rfl

private theorem tangentCoord_id (x y z : M) :
    tangentCoordChange 𝓘(ℝ, E) x y z = ContinuousLinearMap.id ℝ E := by
  change (tangentBundleCore 𝓘(ℝ, E) M).coordChange (achart E x) (achart E y) z = _
  rw [achart_eq x y]
  apply ContinuousLinearMap.ext
  intro v
  change tangentCoordChange 𝓘(ℝ, E) y y z v = v
  apply tangentCoordChange_self
  rw [extChartAt_source]
  exact mem_univ _

private theorem globalChart_mem : globalChart ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M :=
  IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (⟨0⟩ : M)

private theorem globalChart_mfderiv (z : M) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (globalChart : M → E) z = ContinuousLinearMap.id ℝ E := by
  have hz : z ∈ (chartAt E z).source := mem_chart_source E z
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E z : M → E) z = _
  rw [mfderiv_chartAt_eq_tangentCoordChange hz, tangentCoord_id]

private theorem tangent_symmL (x z : M) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL ℝ z = ContinuousLinearMap.id ℝ E := by
  rw [TangentBundle.symmL_trivializationAt_eq_core (show z ∈ (chartAt E x).source from mem_univ _)]
  exact tangentCoord_id x z z

private theorem tangent_lmap (x z : M) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).continuousLinearMapAt ℝ z =
      ContinuousLinearMap.id ℝ E := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core
    (show z ∈ (chartAt E x).source from mem_univ _)]
  exact tangentCoord_id z x z

private noncomputable def line : ℝ ≃ₗᵢ[ℝ] E :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr

private theorem line_one : line 1 = axis (0 : Fin 1) := by
  rw [axis, EuclideanSpace.basisFun_apply]
  have H := (OrthonormalBasis.singleton (Fin 1) ℝ).repr_self (0 : Fin 1)
  simp only [OrthonormalBasis.singleton_apply] at H
  exact H

private theorem line_mp : MeasurePreserving line volume volume :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr

private theorem line_ball (t r : ℝ) : line ⁻¹' Metric.ball (line t) r = Ioo (t-r) (t+r) := by
  ext x
  simp only [mem_preimage, Metric.mem_ball, line.isometry.dist_eq, Real.dist_eq, abs_lt, mem_Ioo]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

private noncomputable def metric :
    Bundle.ContinuousRiemannianMetric E (TangentSpace 𝓘(ℝ, E) : M → Type) where
  inner x := (1 + spike (line.symm x.down)) • (innerSL ℝ (E := E))
  symm x v w := by
    change (1 + spike (line.symm x.down)) * @inner ℝ E _ v w =
      (1 + spike (line.symm x.down)) * @inner ℝ E _ w v
    exact congrArg _ (real_inner_comm (show E from w) (show E from v))
  pos x v hv := by
    change 0 < (1 + spike (line.symm x.down)) * @inner ℝ E _ v v
    exact mul_pos (by linarith [spike_nonneg (line.symm x.down)]) ((real_inner_self_pos (x := (show E from v))).mpr hv)
  isVonNBounded x := by
    change IsVonNBounded ℝ {v : E | (1 + spike (line.symm x.down)) * @inner ℝ E _ v v < 1}
    apply (NormedSpace.isVonNBounded_ball ℝ E 1).subset
    intro v hv
    simp only [mem_setOf_eq, real_inner_self_eq_norm_sq] at hv
    simp only [Metric.mem_ball, dist_zero_right]
    have h := spike_nonneg (line.symm x.down)
    nlinarith [norm_nonneg v, mul_nonneg h (sq_nonneg ‖v‖)]
  continuous := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨continuousAt_id, ?_⟩
    have hreal (z : M) :
        (trivializationAt ℝ (fun _ : M => ℝ) x).continuousLinearMapAt ℝ z = .id ℝ ℝ :=
      Bundle.Trivial.continuousLinearMapAt_trivialization ℝ M ℝ z
    let B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ (E := E)
    have h₁ : Continuous (fun z : M => (1 + spike (line.symm z.down)) • B) :=
      (continuous_const.add (spike_continuous.comp (line.symm.continuous.comp Homeomorph.ulift.continuous))).smul
        continuous_const
    convert! h₁.continuousAt (x := x) using 1
    funext z
    ext v w
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, tangent_symmL,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hreal]
    have hm : z ∈ (trivializationAt (E →L[ℝ] ℝ)
        (fun p : M => TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ) x).baseSet := by
      rw [hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet]
      exact ⟨mem_univ _, mem_univ _⟩
    rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hm]
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, tangent_symmL,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hreal]
    rfl

private noncomputable def pull (e : OpenPartialHomeomorph M E) (t : ℝ) : ℝ :=
  line.symm (globalChart (e.symm (line t)))

private theorem pull_smooth {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) :
    ContDiffOn ℝ ∞ (pull e) (line ⁻¹' e.target) := by
  have hg : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (globalChart : M → E) univ := by
    simpa only [global_source] using contMDiffOn_of_mem_maximalAtlas globalChart_mem
  apply line.symm.toContinuousLinearEquiv.contDiff.contDiffOn.comp
  · apply (hg.comp (contMDiffOn_symm_of_mem_maximalAtlas he) (mapsTo_univ _ _)).contDiffOn.comp
      line.toContinuousLinearEquiv.contDiff.contDiffOn
    exact fun _ hx => hx
  · exact mapsTo_univ _ _

private theorem pull_deriv {e : OpenPartialHomeomorph M E} {t : ℝ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (ht : line t ∈ e.target) :
    deriv (pull e) t = line.symm (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e.symm : E → M) (line t) (axis 0)) := by
  let H : E → E := globalChart ∘ e.symm
  have hg := (contMDiffAt_of_mem_maximalAtlas globalChart_mem
      (show e.symm (line t) ∈ globalChart.source from mem_univ _)).mdifferentiableAt (by simp)
  have hs := (contMDiffAt_symm_of_mem_maximalAtlas he ht).mdifferentiableAt (by simp)
  have hf : fderiv ℝ H (line t) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e.symm : E → M) (line t) := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp _ hg hs, globalChart_mfderiv]
    rfl
  have h₁ : HasDerivAt line (axis 0) t := by
    rw [← line_one]
    exact line.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.hasDerivAt
  have H' : DifferentiableAt ℝ H (line t) := (hg.comp _ hs).differentiableAt
  rw [← hf]
  exact (line.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (H'.hasFDerivAt.comp_hasDerivAt t h₁)).deriv

private theorem pull_deriv_ne_zero {e : OpenPartialHomeomorph M E} {t : ℝ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (ht : line t ∈ e.target) :
    deriv (pull e) t ≠ 0 := by
  rw [pull_deriv he ht]
  intro h
  have hd : e.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  have hD := hd.symm.mfderiv_injective ht
  have h₁ : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e.symm : E → M) (line t) (axis 0) = 0 :=
    line.symm.injective (h.trans line.symm.map_zero.symm)
  have h₂ : axis (0 : Fin 1) = 0 := hD (h₁.trans (ContinuousLinearMap.map_zero _).symm)
  exact one_ne_zero (line.injective (line_one.trans (h₂.trans line.map_zero.symm)))

private theorem coeff_pull {e : OpenPartialHomeomorph M E} {t : ℝ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (ht : line t ∈ e.target) :
    metricCoeff metric e 0 0 (line t) = (1 + spike (pull e t)) * deriv (pull e) t ^ 2 := by
  rw [pull_deriv he ht]
  let v : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e.symm : E → M) (line t) (axis 0)
  change (1 + spike (pull e t)) * inner ℝ v v =
    (1 + spike (pull e t)) * line.symm v ^ 2
  rw [← line.symm.inner_map_map, RCLike.inner_apply]
  simp [pow_two]

private theorem ibp_piecewise {f d v vd : ℝ → ℝ} {a b c : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hd : IntervalIntegrable d volume a b) (hvd : IntervalIntegrable vd volume a b)
    (hf' : ∀ x ∈ Ioo a b, x ≠ c → HasDerivAt f (d x) x)
    (hv' : ∀ x ∈ Ioo a b, HasDerivAt v (vd x) x)
    (ha : v a = 0) (hb : v b = 0) :
    (∫ x in a..b, f x * vd x) = -(∫ x in a..b, d x * v x) := by
  have hab := hac.trans hcb
  have hsub₁ : uIcc a c ⊆ uIcc a b := by
    rw [uIcc_of_le hac, uIcc_of_le hab]
    exact Icc_subset_Icc le_rfl hcb
  have hsub₂ : uIcc c b ⊆ uIcc a b := by
    rw [uIcc_of_le hcb, uIcc_of_le hab]
    exact Icc_subset_Icc hac le_rfl
  have hf₁ := hf.mono (uIcc_of_le hab ▸ hsub₁)
  have hf₂ := hf.mono (uIcc_of_le hab ▸ hsub₂)
  have hv₁ := hv.mono (uIcc_of_le hab ▸ hsub₁)
  have hv₂ := hv.mono (uIcc_of_le hab ▸ hsub₂)
  have hd₁ := hd.mono_set hsub₁
  have hd₂ := hd.mono_set hsub₂
  have hvd₁ := hvd.mono_set hsub₁
  have hvd₂ := hvd.mono_set hsub₂
  have hleft : (∫ x in a..c, f x * vd x) =
      f c * v c - f a * v a - ∫ x in a..c, d x * v x := by
    apply intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hf₁ hv₁ _ _ hd₁ hvd₁
    · rw [min_eq_left hac, max_eq_right hac]
      exact fun x hx => hf' x ⟨hx.1, hx.2.trans_le hcb⟩ hx.2.ne
    · rw [min_eq_left hac, max_eq_right hac]
      exact fun x hx => hv' x ⟨hx.1, hx.2.trans_le hcb⟩
  have hright : (∫ x in c..b, f x * vd x) =
      f b * v b - f c * v c - ∫ x in c..b, d x * v x := by
    apply intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hf₂ hv₂ _ _ hd₂ hvd₂
    · rw [min_eq_left hcb, max_eq_right hcb]
      exact fun x hx => hf' x ⟨hac.trans_lt hx.1, hx.2⟩ hx.1.ne'
    · rw [min_eq_left hcb, max_eq_right hcb]
      exact fun x hx => hv' x ⟨hac.trans_lt hx.1, hx.2⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hvd₁.continuousOn_mul hf₁)
        (hvd₂.continuousOn_mul hf₂), hleft, hright,
      ← intervalIntegral.integral_add_adjacent_intervals (hd₁.mul_continuousOn hv₁)
        (hd₂.mul_continuousOn hv₂), ha, hb]
  ring

private theorem integrable_line {f : E → ℝ} {t r : ℝ} (hr : 0 < r)
    (hf : IntervalIntegrable (f ∘ line) volume (t-r) (t+r)) :
    IntegrableOn f (Metric.ball (line t) r) := by
  apply (line_mp.integrableOn_comp_preimage line.toHomeomorph.measurableEmbedding).mp
  rw [line_ball]
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mp hf

private theorem weak_from_interval {f d : E → ℝ} {t r c : ℝ}
    (hr : 0 < r) (hc : c ∈ Icc (t-r) (t+r))
    (hfc : ContinuousOn (f ∘ line) (Icc (t-r) (t+r)))
    (hdi : IntervalIntegrable (d ∘ line) volume (t-r) (t+r))
    (hder : ∀ x ∈ Ioo (t-r) (t+r), x ≠ c → HasDerivAt (f ∘ line) (d (line x)) x) :
    HasWeakPartial (Metric.ball (line t) r) 0 f d := by
  have hab : t - r ≤ t + r := by linarith
  refine ⟨(integrable_line hr (hfc.intervalIntegrable_of_Icc hab)).locallyIntegrableOn,
    (integrable_line hr hdi).locallyIntegrableOn, ?_⟩
  intro φ hφ _ hsup
  let ψ : ℝ → ℝ := φ ∘ line
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp line.toContinuousLinearEquiv.contDiff
  have hφ' (x : ℝ) : HasDerivAt ψ (fderiv ℝ φ (line x) (axis 0)) x := by
    have hl : HasDerivAt line (axis 0) x := by
      rw [← line_one]
      exact line.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.hasDerivAt
    exact (hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x hl
  have hzero (x : ℝ) (hx : x ∉ Ioo (t-r) (t+r)) : ψ x = 0 := by
    change φ (line x) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact hx (line_ball t r ▸ hsup h)
  have hψd : IntervalIntegrable (fun x => fderiv ℝ φ (line x) (axis 0)) volume (t-r) (t+r) := by
    simp_rw [← fun x => (hφ' x).deriv]
    exact (hψ.continuous_deriv (by simp)).intervalIntegrable _ _
  rw [← line_mp.setIntegral_preimage_emb line.toHomeomorph.measurableEmbedding,
    ← line_mp.setIntegral_preimage_emb line.toHomeomorph.measurableEmbedding, line_ball,
    ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab]
  exact ibp_piecewise hc.1 hc.2 hfc hψ.continuous.continuousOn hdi hψd hder
    (fun x _ => hφ' x) (hzero _ (by simp)) (hzero _ (by simp))

private theorem scalar_coeff_derivatives {h : ℝ → ℝ} {S : Set ℝ} {a b c : ℝ}
    (hS : IsOpen S) (hs : ContDiffOn ℝ ∞ h S) (hab : a ≤ b) (hK : Icc a b ⊆ S)
    (hmono : MonotoneOn h (Icc a b) ∨ AntitoneOn h (Icc a b))
    (hne : ∀ x ∈ Ioo a b, x ≠ c → h x ≠ 0) :
    let F := fun x => (1 + spike (h x)) * deriv h x ^ 2
    ∃ D DD : ℝ → ℝ,
      ContinuousOn F (Icc a b) ∧ ContinuousOn D (Icc a b) ∧
      IntervalIntegrable DD volume a b ∧
      (∀ x ∈ Ioo a b, HasDerivAt F (D x) x) ∧
      ∀ x ∈ Ioo a b, x ≠ c → HasDerivAt D (DD x) x := by
  let Q := deriv spike ∘ h
  let w := fun x => deriv h x ^ 2
  let R := fun x => 1 + spike (h x)
  let B := fun x => deriv h x * w x
  let A := deriv w
  let D := fun x => Q x * B x + R x * A x
  let DD := fun x => deriv Q x * B x + Q x * deriv B x +
    ((Q x * deriv h x) * A x + R x * deriv A x)
  have hds : ContDiffOn ℝ ∞ (deriv h) S := hs.deriv_of_isOpen hS (by simp)
  have hws : ContDiffOn ℝ ∞ w S := hds.pow 2
  have hBs : ContDiffOn ℝ ∞ B S := hds.mul hws
  have hAs : ContDiffOn ℝ ∞ A S := hws.deriv_of_isOpen hS (by simp)
  have hch := hs.continuousOn.mono hK
  have hRc : ContinuousOn R (Icc a b) :=
    continuousOn_const.add (spike_continuous.comp_continuousOn hch)
  have hQc : ContinuousOn Q (Icc a b) := dSpike_continuous.comp_continuousOn hch
  have hBc := hBs.continuousOn.mono hK
  have hAc := hAs.continuousOn.mono hK
  have hqc : IntervalIntegrable (deriv Q) volume a b := by
    rcases hmono with hm | hm
    · apply MonotoneOn.intervalIntegrable_deriv
      rw [uIcc_of_le hab]
      exact dSpike_mono.comp_monotoneOn hm
    · have hn : MonotoneOn (fun x => -Q x) (uIcc a b) := by
        rw [uIcc_of_le hab]
        exact fun x hx y hy hxy => neg_le_neg (dSpike_mono (hm hx hy hxy))
      change MonotoneOn (-Q) (uIcc a b) at hn
      have H := hn.intervalIntegrable_deriv.neg
      change IntervalIntegrable (fun x => -deriv (-Q) x) volume a b at H
      simpa only [deriv.neg, neg_neg] using H
  have hdd : IntervalIntegrable DD volume a b := by
    have H₁ : ContinuousOn (fun x => Q x * deriv B x) (Icc a b) :=
      hQc.mul ((hBs.continuousOn_deriv_of_isOpen hS (by simp)).mono hK)
    have H₂ : ContinuousOn (fun x => (Q x * deriv h x) * A x + R x * deriv A x) (Icc a b) :=
      ((hQc.mul (hds.continuousOn.mono hK)).mul hAc).add
        (hRc.mul ((hAs.continuousOn_deriv_of_isOpen hS (by simp)).mono hK))
    exact ((hqc.mul_continuousOn (uIcc_of_le hab ▸ hBc)).add
      (H₁.intervalIntegrable_of_Icc hab)).add (H₂.intervalIntegrable_of_Icc hab)
  refine ⟨D, DD, hRc.mul (hws.continuousOn.mono hK), (hQc.mul hBc).add (hRc.mul hAc), hdd, ?_, ?_⟩
  · intro x hx
    have hn := hS.mem_nhds (hK (mem_Icc_of_Ioo hx))
    have hd := ((hs.contDiffAt hn).differentiableAt (by simp)).hasDerivAt
    have hr := ((spike_differentiable (h x)).hasDerivAt.comp x hd).const_add 1
    have hw := ((hws.contDiffAt hn).differentiableAt (by simp)).hasDerivAt
    convert! hr.mul hw using 1 <;> try rfl
    simp only [D, B, Q, Function.comp_apply]
    ring
  · intro x hx hxc
    have hn := hS.mem_nhds (hK (mem_Icc_of_Ioo hx))
    have hd := ((hs.contDiffAt hn).differentiableAt (by simp)).hasDerivAt
    have hr := ((spike_differentiable (h x)).hasDerivAt.comp x hd).const_add 1
    have hq : DifferentiableAt ℝ Q x :=
      (dSpike_differentiable (hne x hx hxc)).comp x hd.differentiableAt
    have hb := ((hBs.contDiffAt hn).differentiableAt (by simp)).hasDerivAt
    have ha := ((hAs.contDiffAt hn).differentiableAt (by simp)).hasDerivAt
    exact (hq.hasDerivAt.mul hb).add (hr.mul ha)

private theorem metric_w2p : IsW2pMetric (n := 1) (M := M) 1 metric := by
  intro e he z hz
  let t := line.symm z
  have ht : line t = z := line.apply_symm_apply z
  let S := line ⁻¹' e.target
  let h := pull e
  have hS : IsOpen S := e.open_target.preimage line.continuous
  have hts : t ∈ S := by change line t ∈ e.target; rwa [ht]
  have hs : ContDiffOn ℝ ∞ h S := pull_smooth he
  have hd : ContDiffOn ℝ ∞ (deriv h) S := hs.deriv_of_isOpen hS (by simp)
  have hdt : ContinuousAt (deriv h) t := hd.continuousOn.continuousAt (hS.mem_nhds hts)
  have hdt' : deriv h t ≠ 0 := pull_deriv_ne_zero he hts
  let σ : ℝ := if 0 < deriv h t then 1 else -1
  have hσ : 0 < σ * deriv h t := by
    dsimp [σ]
    split_ifs with hpos
    · simpa using hpos
    · simpa using lt_of_le_of_ne (not_lt.mp hpos) hdt'
  have hgt : ∀ᶠ x in 𝓝 t, 0 < σ * deriv h x :=
    continuousAt_const.eventually_lt (continuousAt_const.mul hdt) hσ
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (hS.mem_nhds hts) hgt)
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  have hab : t-r ≤ t+r := by linarith
  have hK' : Icc (t-r) (t+r) ⊆ S ∩ {x | 0 < σ * deriv h x} := by
    intro x hx
    apply hδsub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hlt : r < δ := half_lt_self hδ
    have h₁ := hx.1
    have h₂ := hx.2
    constructor <;> linarith
  have hK : Icc (t-r) (t+r) ⊆ S := fun x hx => (hK' hx).1
  have hinj : InjOn h S := by
    intro x hx y hy hxy
    apply line.injective
    apply e.symm.injOn hx hy
    exact Homeomorph.ulift.injective (line.symm.injective hxy)
  obtain ⟨c, hc, hne⟩ : ∃ c ∈ Icc (t-r) (t+r),
      ∀ x ∈ Ioo (t-r) (t+r), x ≠ c → h x ≠ 0 := by
    by_cases H : ∃ x ∈ Icc (t-r) (t+r), h x = 0
    · obtain ⟨c, hc, hc₀⟩ := H
      exact ⟨c, hc, fun x hx hxc hx₀ => hxc (hinj (hK (mem_Icc_of_Ioo hx)) (hK hc) (hx₀.trans hc₀.symm))⟩
    · exact ⟨t, ⟨by linarith, by linarith⟩, fun x hx _ hx₀ => H ⟨x, mem_Icc_of_Ioo hx, hx₀⟩⟩
  have hmono : MonotoneOn h (Icc (t-r) (t+r)) ∨ AntitoneOn h (Icc (t-r) (t+r)) := by
    by_cases hh : 0 < deriv h t
    · left
      apply StrictMonoOn.monotoneOn
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hs.continuousOn.mono hK)
      rw [interior_Icc]
      intro x hx
      simpa [σ, hh] using (hK' (mem_Icc_of_Ioo hx)).2
    · right
      apply StrictAntiOn.antitoneOn
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hs.continuousOn.mono hK)
      rw [interior_Icc]
      intro x hx
      simpa [σ, hh] using (hK' (mem_Icc_of_Ioo hx)).2
  obtain ⟨D, DD, hFc, hDc, hDDi, hF', hD'⟩ := scalar_coeff_derivatives hS hs hab hK hmono hne
  have hb : Metric.ball (line t) r ⊆ e.target := by
    intro x hx
    have hx' : line.symm x ∈ line ⁻¹' Metric.ball (line t) r := by
      change line (line.symm x) ∈ Metric.ball (line t) r
      simpa only [line.apply_symm_apply x] using hx
    rw [line_ball] at hx'
    have hsx := hK (mem_Icc_of_Ioo hx')
    change line (line.symm x) ∈ e.target at hsx
    simpa using hsx
  rw [← ht]
  refine ⟨r, hr, hb, ?_⟩
  intro i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  let f := metricCoeff metric e 0 0
  let d := D ∘ line.symm
  let dd := DD ∘ line.symm
  have hEq : EqOn (f ∘ line) (fun x => (1 + spike (h x)) * deriv h x ^ 2) S :=
    fun x hx => coeff_pull he hx
  have hfc : ContinuousOn (f ∘ line) (Icc (t-r) (t+r)) := hFc.congr (fun _ hx => hEq (hK hx))
  have hdc : ContinuousOn (d ∘ line) (Icc (t-r) (t+r)) := by
    simpa only [d, Function.comp_def, line.symm_apply_apply] using hDc
  have hddi : IntervalIntegrable (dd ∘ line) volume (t-r) (t+r) := by
    simpa only [dd, Function.comp_def, line.symm_apply_apply] using hDDi
  have hdi : IntervalIntegrable (d ∘ line) volume (t-r) (t+r) := hdc.intervalIntegrable_of_Icc hab
  refine ⟨?_, fun _ => d, ?_, ?_⟩
  · simpa only [ENNReal.ofReal_one, memLp_one_iff_integrable, IntegrableOn] using
      integrable_line hr (hfc.intervalIntegrable_of_Icc hab)
  · intro i
    rw [Subsingleton.elim i 0]
    refine ⟨weak_from_interval hr hc hfc hdi ?_, ?_⟩
    · intro x hx _
      have hn : ∀ᶠ y in 𝓝 x, y ∈ S := hS.mem_nhds (hK (mem_Icc_of_Ioo hx))
      have hxeq : (f ∘ line) =ᶠ[𝓝 x] (fun x => (1 + spike (h x)) * deriv h x ^ 2) :=
        hn.mono (fun y hy => hEq hy)
      simpa only [d, Function.comp_apply, line.symm_apply_apply] using
        (hF' x hx).congr_of_eventuallyEq hxeq
    · simpa only [ENNReal.ofReal_one, memLp_one_iff_integrable, IntegrableOn] using integrable_line hr hdi
  · intro i j
    rw [Subsingleton.elim j 0]
    refine ⟨dd, weak_from_interval hr hc hdc hddi ?_, ?_⟩
    · intro x hx hxc
      simpa only [d, dd, Function.comp_def, line.symm_apply_apply] using hD' x hx hxc
    · simpa only [ENNReal.ofReal_one, memLp_one_iff_integrable, IntegrableOn] using integrable_line hr hddi

end OMA.MO180749

open OMA.MO180749

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180749.main) := by
  intro h
  obtain ⟨e, he, hsrc, hcenter, r, hr, hball, hent⟩ :=
    h 1 1 le_rfl (by norm_num) (ULift E) metric metric_w2p ⟨0⟩
  have htarget : (0 : E) ∈ e.target := hcenter ▸ e.map_source hsrc
  have hz : pull e 0 = 0 := by
    rw [pull, line.map_zero, ← hcenter, e.left_inv hsrc]
    change line.symm (0 : E) = 0
    exact line.symm.map_zero
  have hh : ContDiffAt ℝ ∞ (pull e) 0 :=
    (pull_smooth he).contDiffAt ((e.open_target.preimage line.continuous).mem_nhds (by simpa using htarget))
  have hne : deriv (pull e) 0 ≠ 0 := pull_deriv_ne_zero he (by simpa using htarget)
  apply pullback_nonintegrable hr hh hz hne
  have hi := (hent 0 0).1
  have hi' : IntegrableOn (fun x : E => (metricCoeff metric e 0 0 x - 1) / ‖x‖ ^ 2)
      (Metric.ball 0 r) := by
    simpa [IntegrableOn, memLp_one_iff_integrable] using hi
  have hj := (line_mp.integrableOn_comp_preimage line.toHomeomorph.measurableEmbedding).mpr hi'
  have hpre : line ⁻¹' Metric.ball (0 : E) r = Ioo (-r) r := by simpa using line_ball 0 r
  rw [hpre] at hj
  refine hj.congr_fun (fun t ht => ?_) measurableSet_Ioo
  have ht' : line t ∈ Metric.ball (0 : E) r := by
    change t ∈ line ⁻¹' Metric.ball (0 : E) r
    rwa [hpre]
  simp only [Function.comp_apply, coeff_pull he (hball ht'), line.norm_map, Real.norm_eq_abs, sq_abs]
