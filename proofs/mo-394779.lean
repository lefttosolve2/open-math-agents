import OMAStatements.S_mo_394779
import Mathlib

-- Credit: @treybeathard-jpg

namespace OMA.S_mo_394779

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal


theorem f_pos (y : ℝ) : 0 < f y :=
  Real.log_pos (by linarith [Real.exp_pos y])

theorem c_bound {x : ℝ} (hx : 0 < x) : 0 < c x ∧ c x < 1 := by
  have h₁ : exp (-x) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  have h₂ := exp_pos (-x)
  unfold c
  constructor <;> linarith

theorem A_bound {x : ℝ} (hx : 0 < x) : 0 < A x ∧ A x < 1/2 := by
  obtain ⟨hc, hc'⟩ := c_bound hx
  have he : exp (-x) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  constructor
  · exact div_pos (mul_pos hc (exp_pos _)) (by norm_num)
  · unfold A
    have h := mul_lt_mul_of_pos_left he hc
    linarith [mul_one (c x)]

theorem g_f (y : ℝ) : g (f y) = y := by
  rw [g, f, exp_log (by positivity), add_sub_cancel_left, log_exp]

theorem f_g {x : ℝ} (hx : 0 < x) : f (g x) = x := by
  have hd : 0 < exp x - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hx)
  rw [f, g, exp_log hd, show 1 + (exp x - 1) = exp x by ring, log_exp]

private theorem f_continuous : Continuous f := by
  unfold f
  refine (continuous_const.add continuous_exp).log (fun y => ?_)
  change (1 + exp y) ≠ 0
  positivity

theorem f_der (y : ℝ) : HasDerivAt f (c (f y)) y := by
  have h : 0 < 1 + exp y := by positivity
  have h₁ := ((hasDerivAt_exp y).const_add 1).log h.ne'
  have he : exp y / (1 + exp y) = c (f y) := by
    rw [c, exp_neg, f, exp_log h]
    field_simp
    ring
  exact he ▸ h₁

theorem f_second (y : ℝ) : HasDerivAt (deriv f) (2 * A (f y)) y := by
  have h : ∀ x : ℝ, HasDerivAt c (exp (-x)) x := fun x => by
    have h := ((hasDerivAt_id x).neg.exp).const_sub 1
    simpa only [c, mul_neg, mul_one, neg_neg, Pi.neg_apply, id_eq] using! h
  rw [show deriv f = c ∘ f from funext fun y => (f_der y).deriv]
  have he : exp (-(f y)) * c (f y) = 2 * A (f y) := by unfold A; ring
  exact he ▸ (h (f y)).comp y (f_der y)

theorem g_der {x : ℝ} (hx : 0 < x) : HasDerivAt g (c x)⁻¹ x := by
  have h : 0 < exp x - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hx)
  have h₁ := ((hasDerivAt_exp x).sub_const 1).log h.ne'
  have he : exp x / (exp x - 1) = (c x)⁻¹ := by
    rw [c, exp_neg]
    field_simp [(exp_pos x).ne']
  exact he ▸ h₁

theorem μ_density (t : ℝ) (ht : 0 < t) :
    μ t = volume.withDensity (fun x => ENNReal.ofReal (p t x)) := by
  have hv : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  ext s hs
  rw [μ, Measure.map_apply f_continuous.measurable hs, gaussianReal_apply _ hv,
    MeasureTheory.withDensity_apply _ hs]
  have he : g '' (s ∩ Ioi (0 : ℝ)) = f ⁻¹' s := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxs, hx⟩, hxy⟩
      simpa only [← hxy, Set.mem_preimage, f_g hx] using hxs
    · intro hy
      exact ⟨f y, ⟨hy, f_pos y⟩, g_f y⟩
  have hg : Set.InjOn g (s ∩ Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    simpa only [f_g hx.2, f_g hy.2] using congrArg f hxy
  rw [← he, MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    (hs.inter measurableSet_Ioi) (fun x hx => (g_der hx.2).hasDerivWithinAt) hg]
  have hρ : (fun x => ENNReal.ofReal (p t x)) = (Ioi (0 : ℝ)).indicator
      (fun x => ENNReal.ofReal (heat t (g x) / c x)) := by
    funext x
    by_cases hx : 0 < x <;> simp [p, hx]
  rw [hρ, MeasureTheory.lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_comm (Ioi (0 : ℝ)) s]
  apply MeasureTheory.setLIntegral_congr_fun (hs.inter measurableSet_Ioi)
  intro x hx
  have hc := (c_bound hx.2).1
  change ENNReal.ofReal (|(c x)⁻¹|) * gaussianPDF 0 t.toNNReal (g x) =
    ENNReal.ofReal (heat t (g x) / c x)
  rw [abs_of_pos (inv_pos.mpr hc), gaussianPDF_def, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
  congr 1
  unfold heat
  ring

private lemma gain_den {a : ℝ → ℝ} (ha : ∀ t, a t ∈ Icc (0:ℝ) (1/2)) (x y : ℝ) :
    3/4 ≤ 1 - a x * a y ∧ 1 - a x * a y ≤ 1 := by
  have h₁ := mul_le_mul (ha x).2 (ha y).2 (ha y).1 (by norm_num)
  have h₂ := mul_nonneg (ha x).1 (ha y).1
  constructor <;> linarith

private lemma gain_bounds {a : ℝ → ℝ} (ha : ∀ t, a t ∈ Icc (0:ℝ) (1/2)) (x y : ℝ) :
    gain a x y ∈ Icc (1:ℝ) 2 := by
  obtain ⟨hl,hu⟩ := gain_den ha x y
  have hp : 0 < 1 - a x*a y := by linarith
  exact ⟨(le_div_iff₀ hp).mpr (by linarith [(ha x).1]),
    (div_le_iff₀ hp).mpr (by linarith [(ha x).2])⟩

private lemma expectation_bounds (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h : ℝ × ℝ → ℝ) (hh : Measurable h) (C : ℝ)
    (hr : ∀ z, h z ∈ Icc 0 C) :
    Integrable h (ν.prod ν) ∧ (∫ z, h z ∂ν.prod ν) ∈ Icc 0 C := by
  have hi : Integrable h (ν.prod ν) :=
    Integrable.of_bound hh.aestronglyMeasurable C (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hr z).1]
      exact (hr z).2)
  refine ⟨hi, integral_nonneg (fun z => (hr z).1), ?_⟩
  simpa using integral_mono hi (integrable_const C) (fun z => (hr z).2)

private lemma balance (a : ℝ → ℝ) (ha : ∀ t, a t ∈ Icc (0:ℝ) (1/2))
    (hm : Measurable a) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    scale a ν ∈ Icc (1/2:ℝ) (3/2) ∧
    Integrable (fun z : ℝ × ℝ => b a ν z.1 z.2 * a z.2) (ν.prod ν) ∧
    meanTerm a ν = 1 - scale a ν := by
  let u := fun z : ℝ × ℝ => a z.2
  let v := fun z : ℝ × ℝ => gain a z.1 z.2 * a z.2
  obtain ⟨hu,hu₁,hu₂⟩ := expectation_bounds ν u (hm.comp measurable_snd) (1/2) (fun z => ha z.2)
  have hv₀ : ∀ z, v z ∈ Icc (0:ℝ) 1 := by
    intro z
    obtain ⟨hl,hr⟩ := gain_bounds ha z.1 z.2
    exact ⟨mul_nonneg (by linarith) (ha z.2).1,
      (mul_le_mul hr (ha z.2).2 (ha z.2).1 (by norm_num)).trans (by norm_num)⟩
  obtain ⟨hv,hv₁,hv₂⟩ := expectation_bounds ν v (by unfold v gain; fun_prop) 1 hv₀
  have hd : 0 < 1 + ∫ z, v z ∂ν.prod ν := by linarith
  have hs : scale a ν = (1 + ∫ z, u z ∂ν.prod ν) / (1 + ∫ z, v z ∂ν.prod ν) := rfl
  have he : (fun z : ℝ × ℝ => b a ν z.1 z.2 * a z.2) =
      (fun z => scale a ν * v z - u z) := by
    funext z
    unfold v u b
    ring
  unfold meanTerm
  rw [he]
  refine ⟨?_, (hv.const_mul _).sub hu, ?_⟩
  · rw [hs]
    exact ⟨(le_div_iff₀ hd).mpr (by linarith), (div_le_iff₀ hd).mpr (by linarith)⟩
  · rw [integral_sub (hv.const_mul _) hu, integral_const_mul]
    linarith [(eq_div_iff hd.ne').mp hs]

private lemma design (a d : ℝ → ℝ) (ha : ∀ t, a t ∈ Icc (0:ℝ) (1/2))
    (hm : Measurable a) (ν : Measure ℝ) [IsProbabilityMeasure ν] (x y : ℝ) :
    b a ν x y ∈ Icc (-1/2:ℝ) 2 ∧
    b a ν x y + meanTerm a ν = (1 + b a ν y x) * a x ∧
    σ a d ν x y = (1 + b a ν y x) * d x := by
  obtain ⟨⟨hs,hs'⟩,_,he⟩ := balance a ha hm ν
  obtain ⟨hg,hg'⟩ := gain_bounds ha x y
  refine ⟨?_, ?_, rfl⟩
  · unfold b
    constructor <;> nlinarith
  · rw [he]
    have hd : 0 < 1 - a x*a y := by linarith [(gain_den ha x y).1]
    unfold b gain
    rw [mul_comm (a y) (a x)]
    field_simp
    ring

private lemma heat_spatial (t y : ℝ) :
    HasDerivAt (heat t) ((-y / t.toNNReal.val) * heat t y) y := by
  unfold heat
  simp only [gaussianPDFReal, sub_zero]
  apply (((((hasDerivAt_id' y).pow 2).neg.div_const (2 * t.toNNReal.val)).exp).const_mul
    (√(2 * Real.pi * t.toNNReal.val))⁻¹).congr_deriv
  simp only [Pi.pow_apply, Pi.neg_apply]
  ring!

private lemma heat_time (t y : ℝ) (ht : 0 < t) :
    HasDerivAt (fun u => heat u y) (((y/t)^2 - 1/t) * heat t y / 2) t := by
  have h₁ := ((hasDerivAt_id' t).const_mul (2 * Real.pi)).sqrt (by positivity)
  have h₂ := (hasDerivAt_const t (-y^2)).div ((hasDerivAt_id' t).const_mul 2)
    (by dsimp; positivity)
  have hs : 0 < √(2 * Real.pi * t) := by positivity
  have h := (h₁.inv hs.ne').mul h₂.exp
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [Pi.inv_apply, Pi.div_apply, heat, gaussianPDFReal, sub_zero, Real.coe_toNNReal t ht.le]
    have he := Real.sq_sqrt (show 0 ≤ 2 * Real.pi * t by positivity)
    field_simp
    rw [he]
    ring
  · filter_upwards [eventually_gt_nhds ht] with s hs'
    simp [heat, gaussianPDFReal, Real.coe_toNNReal s hs'.le]

private lemma density_flux (t x : ℝ) (ht : 0 < t) (hx : 0 < x) :
    c x * deriv (fun z => c z * p t z) x = (-g x / t) * heat t (g x) := by
  have hc := (c_bound hx).1
  have h : (fun z => c z * p t z) =ᶠ[nhds x] heat t ∘ g := by
    filter_upwards [eventually_gt_nhds hx] with z hz
    simp [p, hz, mul_div_cancel₀ _ (c_bound hz).1.ne']
  rw [h.deriv_eq, ((heat_spatial t (g x)).comp x (g_der hx)).deriv]
  change c x * ((-g x / (t.toNNReal : ℝ) * heat t (g x)) * (c x)⁻¹) = _
  rw [Real.coe_toNNReal t ht.le]
  field_simp

private lemma pde (t x : ℝ) (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (fun s => p s x)
      (deriv (fun y => c y * deriv (fun z => c z * p t z) y) x / 2) t := by
  have he : (fun y => c y * deriv (fun z => c z * p t z) y) =ᶠ[nhds x]
      (fun y => (-g y/t) * heat t (g y)) := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    exact density_flux t y ht hy
  have hd := ((g_der hx).neg.div_const t).mul ((heat_spatial t (g x)).comp x (g_der hx))
  rw [he.deriv_eq]
  simp only [Function.comp_def] at hd
  change HasDerivAt _ (deriv ((fun y => (-g) y/t) * fun y => heat t (g y)) x / 2) t
  rw [hd.deriv]
  simp only [p, if_pos hx]
  apply ((heat_time t (g x) ht).div_const (c x)).congr_deriv
  change _ = ((-(c x)⁻¹ / t) * heat t (g x) + -g x / t *
    ((-g x / (t.toNNReal : ℝ) * heat t (g x)) * (c x)⁻¹)) / 2
  rw [Real.coe_toNNReal t ht.le]
  ring

private lemma drift_bounds (x : ℝ) : a₀ x ∈ Icc (0:ℝ) (1/2) := by
  by_cases h : 0 < x
  · rw [a₀, max_eq_left h.le]
    exact ⟨(A_bound h).1.le, (A_bound h).2.le⟩
  · simp [a₀, max_eq_right (le_of_not_gt h), A, c]

private lemma drift_measurable : Measurable a₀ := by
  unfold a₀ A c
  fun_prop

private lemma μ_prob (t : ℝ) : IsProbabilityMeasure (μ t) :=
  Measure.isProbabilityMeasure_map f_continuous.measurable.aemeasurable

end OMA.S_mo_394779

open OMA.S_mo_394779

theorem OMA.solution : type_of% @OMA.S_mo_394779.main := by
  refine ⟨?_, drift_measurable, drift_bounds, ?_, ?_, ?_⟩
  · intro a d ha hm ν hν
    exact ⟨(balance a ha hm ν).2.1, (balance a ha hm ν).2.2, design a d ha hm ν⟩
  · intro y
    refine ⟨f_pos y, c_bound (f_pos y), f_der y, ?_⟩
    rw [a₀, max_eq_left (f_pos y).le]
    exact f_second y
  · intro t
    have := μ_prob t
    refine ⟨this, ?_⟩
    intro y z
    rw [(f_second y).deriv, (f_der y).deriv, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    have h := (design a₀ c drift_bounds drift_measurable (μ t) (f y) (f z)).2
    simpa only [a₀, max_eq_left (f_pos y).le] using h
  · exact fun t ht => ⟨μ_density t ht, fun x hx => pde t x ht hx⟩
