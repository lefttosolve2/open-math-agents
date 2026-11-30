import OMAStatements.S_mo_403352
import Mathlib

/-!
MathOverflow question 403352 (https://mathoverflow.net/questions/403352): three moments of a
spherical correlation kernel (statement formalized by @davidNbreslauer).

Proof sketch.
* Limits: at `q = 0` the kernel is `(d-2)/(2πd) * (1 - (x²+y²)/d)₊^((d-4)/2)`. Since
  `(1 - u/d)₊^((d-c)/2) ≤ e^(c/2) e^(-u/2)` and it tends to `e^(-u/2)`, dominated convergence gives
  the Gaussian product integral, which splits as a product of one-dimensional integrals.
* Derivative: for `d ≥ 8` the exponent `(d-4)/2 ≥ 2`, so `t ↦ (max 0 t)^p` is differentiable
  everywhere and the kernel is differentiable in `q` on `|q| ≤ 1/2`. Its `q`-derivative is jointly
  continuous, hence bounded on a compact box, and vanishes off that box; `h(x)h(y)` is integrable
  on the box, so one may differentiate under the integral sign.

AI-assisted (Claude). Credit @timlantin.
-/

namespace OMA.P403352

open MeasureTheory Filter Topology Real OMA.S_mo_403352

/-! ### Limit part -/

theorem W_le {d : ℕ} {c u : ℝ} (hc : 0 ≤ c) (hd : c < d) (hu : 0 ≤ u) :
    (max 0 (1 - u / (d:ℝ))) ^ (((d:ℝ) - c) / 2) ≤ Real.exp (c / 2) * Real.exp (-u / 2) := by
  have hD : (0:ℝ) < d := lt_of_le_of_lt hc hd
  have hD' : (d:ℝ) ≠ 0 := hD.ne'
  have hs : 0 < ((d:ℝ) - c) / 2 := by linarith
  rcases le_or_gt (d:ℝ) u with h | h
  · have h0 : 1 - u / (d:ℝ) ≤ 0 := by
      rw [sub_nonpos, one_le_div hD]; exact h
    rw [max_eq_left h0, Real.zero_rpow hs.ne']
    positivity
  · have hpos : 0 < 1 - u / (d:ℝ) := by
      rw [sub_pos, div_lt_one hD]; exact h
    rw [max_eq_right hpos.le]
    have h1 : 1 - u / (d:ℝ) ≤ Real.exp (-(u / (d:ℝ))) := by
      have := Real.add_one_le_exp (-(u / (d:ℝ))); linarith
    have hud : u / (d:ℝ) ≤ 1 := (div_le_one hD).mpr h.le
    have hud0 : 0 ≤ u / (d:ℝ) := div_nonneg hu hD.le
    have e : -(u / (d:ℝ)) * (((d:ℝ) - c) / 2) = -u / 2 + (u / (d:ℝ)) * (c / 2) := by
      field_simp
      ring
    calc (1 - u / (d:ℝ)) ^ (((d:ℝ) - c) / 2)
        ≤ (Real.exp (-(u / (d:ℝ)))) ^ (((d:ℝ) - c) / 2) :=
          Real.rpow_le_rpow hpos.le h1 hs.le
      _ = Real.exp (-(u / (d:ℝ)) * (((d:ℝ) - c) / 2)) := by rw [← Real.exp_mul]
      _ ≤ Real.exp (c / 2 + -u / 2) := by
          apply Real.exp_le_exp.mpr
          rw [e]
          nlinarith [mul_le_mul_of_nonneg_right hud (by linarith : 0 ≤ c / 2)]
      _ = Real.exp (c / 2) * Real.exp (-u / 2) := Real.exp_add _ _

theorem W_tendsto (c u : ℝ) :
    Tendsto (fun d : ℕ => (max 0 (1 - u / (d:ℝ))) ^ (((d:ℝ) - c) / 2)) atTop
      (𝓝 (Real.exp (-u / 2))) := by
  have hdiv : Tendsto (fun d : ℕ => (-u) / (d:ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (-u)
  have h1 : Tendsto (fun d : ℕ => 1 + (-u) / (d:ℝ)) atTop (𝓝 1) := by
    have := hdiv.const_add 1
    rwa [add_zero] at this
  have hlog : Tendsto (fun d : ℕ => Real.log (1 + (-u) / (d:ℝ))) atTop (𝓝 0) := by
    have := (Real.continuousAt_log (one_ne_zero)).tendsto.comp h1
    rwa [Real.log_one] at this
  have hmul : Tendsto (fun d : ℕ => (d:ℝ) * Real.log (1 + (-u) / (d:ℝ))) atTop (𝓝 (-u)) :=
    (Real.tendsto_mul_log_one_add_div_atTop (-u)).comp tendsto_natCast_atTop_atTop
  have key : Tendsto (fun d : ℕ => ((d:ℝ) * Real.log (1 + (-u) / (d:ℝ))) * (1 / 2)
      - Real.log (1 + (-u) / (d:ℝ)) * (c / 2)) atTop (𝓝 (-u * (1 / 2) - 0 * (c / 2))) :=
    (hmul.mul_const (1 / 2)).sub (hlog.mul_const (c / 2))
  have e2 : -u * (1 / 2) - 0 * (c / 2) = -u / 2 := by ring
  rw [e2] at key
  have hexp : Tendsto (fun d : ℕ => Real.exp (((d:ℝ) * Real.log (1 + (-u) / (d:ℝ))) * (1 / 2)
      - Real.log (1 + (-u) / (d:ℝ)) * (c / 2))) atTop (𝓝 (Real.exp (-u / 2))) :=
    (Real.continuous_exp.tendsto _).comp key
  refine hexp.congr' ?_
  have hev : ∀ᶠ d : ℕ in atTop, 0 < 1 + (-u) / (d:ℝ) := h1.eventually (lt_mem_nhds one_pos)
  filter_upwards [hev] with d hd
  have e : 1 - u / (d:ℝ) = 1 + (-u) / (d:ℝ) := by ring
  rw [e, max_eq_right hd.le, Real.rpow_def_of_pos hd]
  congr 1; ring

theorem measurable_W (D s : ℝ) (hs : 0 ≤ s) :
    Measurable (fun p : ℝ × ℝ => (max 0 (1 - (p.1 ^ 2 + p.2 ^ 2) / D)) ^ s) :=
  ((Real.continuous_rpow_const hs).comp (continuous_const.max (by fun_prop))).measurable

theorem bound_le (f g : ℝ → ℝ) (a c : ℝ) (d : ℕ) (hc : 0 ≤ c) (hcd : c < d) (p : ℝ × ℝ) :
    ‖f p.1 * g p.2 * (a * (max 0 (1 - (p.1 ^ 2 + p.2 ^ 2) / (d:ℝ))) ^ (((d:ℝ) - c) / 2))‖ ≤
      |a| * Real.exp (c / 2) *
        (|f p.1 * Real.exp (-p.1 ^ 2 / 2)| * |g p.2 * Real.exp (-p.2 ^ 2 / 2)|) := by
  have hW := W_le hc hcd (add_nonneg (sq_nonneg p.1) (sq_nonneg p.2))
  have hW0 : 0 ≤ (max 0 (1 - (p.1 ^ 2 + p.2 ^ 2) / (d:ℝ))) ^ (((d:ℝ) - c) / 2) :=
    Real.rpow_nonneg (le_max_left _ _) _
  have e : Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)
      = Real.exp (-p.1 ^ 2 / 2) * Real.exp (-p.2 ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have e1 : ‖f p.1 * g p.2 * (a * (max 0 (1 - (p.1 ^ 2 + p.2 ^ 2) / (d:ℝ))) ^ (((d:ℝ) - c) / 2))‖
      = |f p.1| * |g p.2| *
        (|a| * (max 0 (1 - (p.1 ^ 2 + p.2 ^ 2) / (d:ℝ))) ^ (((d:ℝ) - c) / 2)) := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hW0]
  have e3 : |a| * Real.exp (c / 2) *
        (|f p.1 * Real.exp (-p.1 ^ 2 / 2)| * |g p.2 * Real.exp (-p.2 ^ 2 / 2)|)
      = |f p.1| * |g p.2| * (|a| * (Real.exp (c / 2) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2))) := by
    rw [abs_mul (f p.1), abs_mul (g p.2), abs_of_pos (Real.exp_pos (-p.1 ^ 2 / 2)),
      abs_of_pos (Real.exp_pos (-p.2 ^ 2 / 2)), e]
    ring
  rw [e1, e3]
  have h0 : 0 ≤ |f p.1| * |g p.2| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW (abs_nonneg a)) h0

theorem integrable_W (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable (fun x => f x * Real.exp (-x ^ 2 / 2)))
    (hgi : Integrable (fun x => g x * Real.exp (-x ^ 2 / 2)))
    (a c : ℝ) (d : ℕ) (hc : 0 ≤ c) (hcd : c < d) :
    Integrable (fun p : ℝ × ℝ => f p.1 * g p.2 *
        (a * (max 0 (1 - (p.1 ^ 2 + p.2 ^ 2) / (d:ℝ))) ^ (((d:ℝ) - c) / 2))) := by
  have hb : Integrable (fun p : ℝ × ℝ => |a| * Real.exp (c / 2) *
        (|f p.1 * Real.exp (-p.1 ^ 2 / 2)| * |g p.2 * Real.exp (-p.2 ^ 2 / 2)|)) :=
    (hfi.abs.mul_prod hgi.abs).const_mul _
  refine Integrable.mono' hb ?_ (Eventually.of_forall fun p => bound_le f g a c d hc hcd p)
  exact (((hf.comp measurable_fst).mul (hg.comp measurable_snd)).mul
    (measurable_const.mul (measurable_W _ _ (by linarith)))).aestronglyMeasurable

theorem limit_lemma (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable (fun x => f x * Real.exp (-x ^ 2 / 2)))
    (hgi : Integrable (fun x => g x * Real.exp (-x ^ 2 / 2)))
    (a : ℕ → ℝ) (A c : ℝ) (hc : 0 ≤ c) (ha : Tendsto a atTop (𝓝 A)) :
    Tendsto (fun d : ℕ => ∫ p : ℝ × ℝ, f p.1 * g p.2 *
        (a d * (max 0 (1 - (p.1 ^ 2 + p.2 ^ 2) / (d:ℝ))) ^ (((d:ℝ) - c) / 2))) atTop
      (𝓝 (A * ((∫ x, f x * Real.exp (-x ^ 2 / 2)) * (∫ x, g x * Real.exp (-x ^ 2 / 2))))) := by
  have hlim : (∫ p : ℝ × ℝ, f p.1 * g p.2 * (A * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)))
      = A * ((∫ x, f x * Real.exp (-x ^ 2 / 2)) * (∫ x, g x * Real.exp (-x ^ 2 / 2))) := by
    have e0 : (fun p : ℝ × ℝ => f p.1 * g p.2 * (A * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)))
        = fun p : ℝ × ℝ => A * ((f p.1 * Real.exp (-p.1 ^ 2 / 2))
          * (g p.2 * Real.exp (-p.2 ^ 2 / 2))) := by
      funext p
      rw [show -(p.1 ^ 2 + p.2 ^ 2) / 2 = -p.1 ^ 2 / 2 + -p.2 ^ 2 / 2 by ring, Real.exp_add]
      ring
    rw [e0, integral_const_mul]
    congr 1
    exact integral_prod_mul (fun x => f x * Real.exp (-x ^ 2 / 2))
      (fun x => g x * Real.exp (-x ^ 2 / 2))
  rw [← hlim]
  have hb : Integrable (fun p : ℝ × ℝ => (|A| + 1) * Real.exp (c / 2) *
        (|f p.1 * Real.exp (-p.1 ^ 2 / 2)| * |g p.2 * Real.exp (-p.2 ^ 2 / 2)|)) :=
    (hfi.abs.mul_prod hgi.abs).const_mul _
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hb ?_
  · filter_upwards [eventually_gt_atTop ⌈c⌉₊] with d hd
    have hcd : c < d := Nat.lt_of_ceil_lt hd
    exact (((hf.comp measurable_fst).mul (hg.comp measurable_snd)).mul
      (measurable_const.mul (measurable_W _ _ (by linarith)))).aestronglyMeasurable
  · have hA : ∀ᶠ d in atTop, |a d| ≤ |A| + 1 :=
      ha.abs.eventually (ge_mem_nhds (by linarith))
    filter_upwards [hA, eventually_gt_atTop ⌈c⌉₊] with d hAd hd
    have hcd : c < d := Nat.lt_of_ceil_lt hd
    refine Eventually.of_forall fun p => (bound_le f g (a d) c d hc hcd p).trans ?_
    have h0 : 0 ≤ |f p.1 * Real.exp (-p.1 ^ 2 / 2)| * |g p.2 * Real.exp (-p.2 ^ 2 / 2)| :=
      mul_nonneg (abs_nonneg _) (abs_nonneg _)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hAd (Real.exp_pos _).le) h0
  · refine Eventually.of_forall fun p => ?_
    exact (ha.mul (W_tendsto c (p.1 ^ 2 + p.2 ^ 2))).const_mul (f p.1 * g p.2)

theorem sq_lemma (f : ℝ → ℝ) (hf : Measurable f)
    (hfi : Integrable (fun x => f x * Real.exp (-x ^ 2 / 2)))
    (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 (1 / (2 * π)))) (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun d : ℕ => ∫ p : ℝ × ℝ, f p.1 * f p.2 *
        (a d * (max 0 (1 - (p.1 ^ 2 + p.2 ^ 2) / (d:ℝ))) ^ (((d:ℝ) - c) / 2))) atTop
      (𝓝 ((∫ x, f x * gaussianDensity x) ^ 2)) := by
  have e : (∫ x, f x * gaussianDensity x)
      = (∫ x, f x * Real.exp (-x ^ 2 / 2)) / √(2 * π) := by
    rw [← integral_div]; congr 1; funext x; unfold gaussianDensity; ring
  have hs : √(2 * π) ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
  have e2 : (∫ x, f x * gaussianDensity x) ^ 2 = 1 / (2 * π) *
      ((∫ x, f x * Real.exp (-x ^ 2 / 2)) * (∫ x, f x * Real.exp (-x ^ 2 / 2))) := by
    rw [e, div_pow, hs]; ring
  rw [e2]
  exact limit_lemma f f hf hf hfi hfi a _ c hc ha

theorem a_tendsto :
    Tendsto (fun d : ℕ => ((d:ℝ) - 2) / (2 * π * (d:ℝ))) atTop (𝓝 (1 / (2 * π))) := by
  have h : Tendsto (fun d : ℕ => (1 / (2 * π)) * (1 - 2 / (d:ℝ))) atTop
      (𝓝 (1 / (2 * π) * (1 - 0))) :=
    ((tendsto_const_div_atTop_nhds_zero_nat 2).const_sub 1).const_mul _
  rw [sub_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  have hd0 : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp

theorem b_tendsto : Tendsto (fun d : ℕ => ((d:ℝ) - 4) / (d:ℝ)) atTop (𝓝 1) := by
  have h : Tendsto (fun d : ℕ => 1 - 4 / (d:ℝ)) atTop (𝓝 (1 - 0)) :=
    (tendsto_const_div_atTop_nhds_zero_nat 4).const_sub 1
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  have hd0 : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [sub_div, div_self hd0]

theorem integrable_E : Integrable (fun x : ℝ => Real.exp (-x ^ 2 / 2)) := by
  have e : (fun x : ℝ => Real.exp (-x ^ 2 / 2)) = fun x => Real.exp (-(1 / 2) * x ^ 2) := by
    funext x; congr 1; ring
  rw [e]; exact integrable_exp_neg_mul_sq (by norm_num)

theorem integrable_sqE (h : ℝ → ℝ) (hh : Integrable (fun x => h x ^ 2 * gaussianDensity x)) :
    Integrable (fun x => h x ^ 2 * Real.exp (-x ^ 2 / 2)) := by
  have e : (fun x => h x ^ 2 * Real.exp (-x ^ 2 / 2))
      = fun x => h x ^ 2 * gaussianDensity x * √(2 * π) := by
    funext x; unfold gaussianDensity
    have : √(2 * π) ≠ 0 := by positivity
    field_simp
  rw [e]; exact hh.mul_const _

theorem measurable_E : Measurable (fun x : ℝ => Real.exp (-x ^ 2 / 2)) :=
  (Real.continuous_exp.comp (by fun_prop : Continuous fun x : ℝ => -x ^ 2 / 2)).measurable

theorem integrable_hE (h : ℝ → ℝ) (hm : Measurable h)
    (hh : Integrable (fun x => h x ^ 2 * gaussianDensity x)) :
    Integrable (fun x => h x * Real.exp (-x ^ 2 / 2)) := by
  refine Integrable.mono' ((integrable_sqE h hh).add integrable_E)
    (hm.mul measurable_E).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 : |h x| ≤ h x ^ 2 + 1 := by
    nlinarith [sq_nonneg (|h x| - 1), sq_abs (h x), abs_nonneg (h x)]
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-x ^ 2 / 2)).le
  simp only [Pi.add_apply]
  nlinarith

theorem integrable_xhE (h : ℝ → ℝ) (hm : Measurable h)
    (hh : Integrable (fun x => h x ^ 2 * gaussianDensity x)) :
    Integrable (fun x => x * h x * Real.exp (-x ^ 2 / 2)) := by
  have hq : Integrable (fun x : ℝ => 4 * Real.exp (-(1 / 4) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num)).const_mul 4
  refine Integrable.mono' ((integrable_sqE h hh).add hq)
    ((measurable_id.mul hm).mul measurable_E).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  simp only [Pi.add_apply]
  have h1 : |x| * |h x| ≤ h x ^ 2 + x ^ 2 := by
    nlinarith [sq_nonneg (|x| - |h x|), sq_abs x, sq_abs (h x)]
  have he : 0 < Real.exp (-(1 / 4) * x ^ 2) := Real.exp_pos _
  have e : Real.exp (-x ^ 2 / 2)
      = Real.exp (-(1 / 4) * x ^ 2) * Real.exp (-(1 / 4) * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : x ^ 2 * Real.exp (-(1 / 4) * x ^ 2) ≤ 4 := by
    have h4 := Real.add_one_le_exp (x ^ 2 / 4)
    have h5 : Real.exp (-(1 / 4) * x ^ 2) * Real.exp (x ^ 2 / 4) = 1 := by
      rw [← Real.exp_add, show -(1 / 4) * x ^ 2 + x ^ 2 / 4 = 0 by ring, Real.exp_zero]
    have h6 := mul_le_mul_of_nonneg_right h4 he.le
    nlinarith
  have h2 : x ^ 2 * Real.exp (-x ^ 2 / 2) ≤ 4 * Real.exp (-(1 / 4) * x ^ 2) := by
    rw [e]
    have := mul_le_mul_of_nonneg_right h3 he.le
    nlinarith
  have h7 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-x ^ 2 / 2)).le
  nlinarith

theorem kernel_zero (d : ℕ) (x y : ℝ) :
    kernel d 0 x y = ((d:ℝ) - 2) / (2 * π * (d:ℝ)) *
      (max 0 (1 - (x ^ 2 + y ^ 2) / (d:ℝ))) ^ (((d:ℝ) - 4) / 2) := by
  unfold kernel
  rw [show √(1 - (0:ℝ) ^ 2) = 1 by norm_num, show x ^ 2 - 2 * 0 * x * y + y ^ 2 = x ^ 2 + y ^ 2 by ring,
    show (d:ℝ) * (1 - (0:ℝ) ^ 2) = d by ring, mul_one]

theorem weight_eq (d : ℕ) (u : ℝ) (hd : (6:ℝ) < d) :
    weight d 6 u = (max 0 (1 - u / (d:ℝ))) ^ (((d:ℝ) - 6) / 2) := by
  have hD : (0:ℝ) < d := by linarith
  have hs : ((d:ℝ) - 6) / 2 ≠ 0 := by
    have : 0 < ((d:ℝ) - 6) / 2 := by linarith
    exact this.ne'
  unfold weight
  split_ifs with hu
  · have h0 : 0 ≤ 1 - u / (d:ℝ) := by
      rw [sub_nonneg, div_le_one hD]; exact hu.le
    rw [max_eq_right h0]
  · have h0 : 1 - u / (d:ℝ) ≤ 0 := by
      rw [sub_nonpos, one_le_div hD]; exact not_lt.mp hu
    rw [max_eq_left h0, Real.zero_rpow hs]

theorem part2 (h : ℝ → ℝ) (hm : Measurable h)
    (hh : Integrable (fun x => h x ^ 2 * gaussianDensity x)) :
    Tendsto (fun d : ℕ => correlation d h 0) atTop
      (𝓝 ((∫ x : ℝ, h x * gaussianDensity x) ^ 2)) := by
  have key := sq_lemma h hm (integrable_hE h hm hh)
    (fun d : ℕ => ((d:ℝ) - 2) / (2 * π * (d:ℝ))) a_tendsto 4 (by norm_num)
  refine key.congr (fun d => ?_)
  have e : correlation d h 0 = spherical d h 0 := by
    unfold correlation
    rw [if_neg (by norm_num), if_neg (by norm_num)]
  rw [e]; unfold spherical
  congr 1; funext p; rw [kernel_zero]

theorem part4 (h : ℝ → ℝ) (hm : Measurable h)
    (hh : Integrable (fun x => h x ^ 2 * gaussianDensity x)) :
    Tendsto (fun d : ℕ => correlation d h 1) atTop
      (𝓝 (∫ x : ℝ, h x ^ 2 * gaussianDensity x)) := by
  have hone : Integrable (fun x : ℝ => (1:ℝ) * Real.exp (-x ^ 2 / 2)) := by
    simpa using integrable_E
  have key := limit_lemma (fun x => h x ^ 2) (fun _ => 1) (hm.pow_const 2) measurable_const
    (integrable_sqE h hh) hone (fun d : ℕ => ((d:ℝ) - 2) / (2 * π * (d:ℝ))) (1 / (2 * π)) 4
    (by norm_num) a_tendsto
  have hs : √(2 * π) ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
  have hs0 : √(2 * π) ≠ 0 := by positivity
  have eG : (∫ x : ℝ, (1:ℝ) * Real.exp (-x ^ 2 / 2)) = √(2 * π) := by
    have hg := integral_gaussian (1 / 2)
    have e : (fun x : ℝ => (1:ℝ) * Real.exp (-x ^ 2 / 2))
        = fun x => Real.exp (-(1 / 2) * x ^ 2) := by
      funext x; rw [one_mul]; congr 1; ring
    rw [e, hg]; congr 1; ring
  have e1 : (∫ x, h x ^ 2 * gaussianDensity x)
      = (∫ x, h x ^ 2 * Real.exp (-x ^ 2 / 2)) / √(2 * π) := by
    rw [← integral_div]; congr 1; funext x; unfold gaussianDensity; ring
  have e2 : (∫ x : ℝ, h x ^ 2 * gaussianDensity x) = 1 / (2 * π) *
      ((∫ x, h x ^ 2 * Real.exp (-x ^ 2 / 2)) * (∫ x : ℝ, (1:ℝ) * Real.exp (-x ^ 2 / 2))) := by
    rw [e1, eG]
    generalize (∫ x, h x ^ 2 * Real.exp (-x ^ 2 / 2)) = I
    generalize √(2 * π) = s at hs hs0 ⊢
    rw [← hs]
    field_simp
  rw [e2]
  refine key.congr (fun d => ?_)
  have e : correlation d h 1 = sphericalDiagonal d h := by
    unfold correlation; rw [if_pos rfl]
  rw [e]; unfold sphericalDiagonal
  congr 1; funext p; rw [kernel_zero]; ring

/-! ### Derivative part -/

theorem hasDerivAt_maxpow {p : ℝ} (hp : 2 ≤ p) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (max 0 t) ^ p) (p * (max 0 t) ^ (p - 1)) t := by
  have hp0 : p ≠ 0 := by
    have : 0 < p := by linarith
    exact this.ne'
  have hp1 : p - 1 ≠ 0 := by
    have : 0 < p - 1 := by linarith
    exact this.ne'
  rcases lt_trichotomy t 0 with h | h | h
  · have e : (fun t : ℝ => (max 0 t) ^ p) =ᶠ[𝓝 t] fun _ => (0:ℝ) := by
      filter_upwards [gt_mem_nhds h] with s hs
      rw [max_eq_left hs.le, Real.zero_rpow hp0]
    rw [max_eq_left h.le, Real.zero_rpow hp1, mul_zero]
    exact (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq e
  · subst h
    rw [max_self, Real.zero_rpow hp1, mul_zero]
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0:ℝ))]
    apply HasDerivWithinAt.union
    · refine (hasDerivWithinAt_const (0:ℝ) (Set.Iic 0) (0:ℝ)).congr ?_ ?_
      · intro s hs
        rw [max_eq_left hs, Real.zero_rpow hp0]
      · rw [max_self, Real.zero_rpow hp0]
    · have h1 := (Real.hasDerivAt_rpow_const (x := 0) (p := p)
        (Or.inr (by linarith))).hasDerivWithinAt (s := Set.Ici 0)
      rw [Real.zero_rpow hp1, mul_zero] at h1
      refine h1.congr ?_ ?_
      · intro s hs
        rw [max_eq_right hs]
      · rw [max_self]
  · have e : (fun t : ℝ => (max 0 t) ^ p) =ᶠ[𝓝 t] fun t => t ^ p := by
      filter_upwards [lt_mem_nhds h] with s hs
      rw [max_eq_right hs.le]
    rw [max_eq_right h.le]
    exact (Real.hasDerivAt_rpow_const (Or.inl h.ne')).congr_of_eventuallyEq e

/-- The inner argument of the kernel. -/
noncomputable def gq (D q x y : ℝ) : ℝ := 1 - (x ^ 2 - 2 * q * x * y + y ^ 2) / (D * (1 - q ^ 2))

/-- The `q`-derivative of the kernel (with `c = d - 2`, `D = d`, `p = (d - 4) / 2`). -/
noncomputable def KD (c D p q x y : ℝ) : ℝ :=
  (0 * (2 * π * D * √(1 - q ^ 2)) - c * (2 * π * D * ((-(2 * q)) / (2 * √(1 - q ^ 2)))))
      / (2 * π * D * √(1 - q ^ 2)) ^ 2 * (max 0 (gq D q x y)) ^ p
    + c / (2 * π * D * √(1 - q ^ 2)) * (p * (max 0 (gq D q x y)) ^ (p - 1) *
      -(((-(2 * x * y)) * (D * (1 - q ^ 2)) - (x ^ 2 - 2 * q * x * y + y ^ 2) * (D * (-(2 * q))))
        / (D * (1 - q ^ 2)) ^ 2))

theorem hasDerivAt_K (c D p : ℝ) (hD : D ≠ 0) (hp : 2 ≤ p) (x y q : ℝ) (hq : 0 < 1 - q ^ 2) :
    HasDerivAt (fun q : ℝ => c / (2 * π * D * √(1 - q ^ 2)) *
        (max 0 (1 - (x ^ 2 - 2 * q * x * y + y ^ 2) / (D * (1 - q ^ 2)))) ^ p)
      (KD c D p q x y) q := by
  have h0 : HasDerivAt (fun q : ℝ => 1 - q ^ 2) (-(2 * q)) q := by
    simpa using (hasDerivAt_pow 2 q).const_sub 1
  have hN : HasDerivAt (fun q : ℝ => x ^ 2 - 2 * q * x * y + y ^ 2) (-(2 * x * y)) q := by
    have h1 : HasDerivAt (fun q : ℝ => q * (-(2 * x * y)) + (x ^ 2 + y ^ 2)) (-(2 * x * y)) q := by
      have := ((hasDerivAt_id' q).mul_const (-(2 * x * y))).add_const (x ^ 2 + y ^ 2)
      rwa [one_mul] at this
    have e : (fun q : ℝ => x ^ 2 - 2 * q * x * y + y ^ 2)
        = fun q => q * (-(2 * x * y)) + (x ^ 2 + y ^ 2) := by funext q; ring
    rw [e]; exact h1
  have hden : HasDerivAt (fun q : ℝ => D * (1 - q ^ 2)) (D * (-(2 * q))) q := h0.const_mul D
  have hg : HasDerivAt (fun q : ℝ => gq D q x y)
      (-(((-(2 * x * y)) * (D * (1 - q ^ 2)) - (x ^ 2 - 2 * q * x * y + y ^ 2) * (D * (-(2 * q))))
        / (D * (1 - q ^ 2)) ^ 2)) q :=
    (hN.div hden (mul_ne_zero hD hq.ne')).const_sub 1
  have hs : HasDerivAt (fun q : ℝ => √(1 - q ^ 2)) ((-(2 * q)) / (2 * √(1 - q ^ 2))) q :=
    h0.sqrt hq.ne'
  have hA : HasDerivAt (fun q : ℝ => c / (2 * π * D * √(1 - q ^ 2)))
      ((0 * (2 * π * D * √(1 - q ^ 2)) - c * (2 * π * D * ((-(2 * q)) / (2 * √(1 - q ^ 2)))))
        / (2 * π * D * √(1 - q ^ 2)) ^ 2) q :=
    (hasDerivAt_const q c).div (hs.const_mul (2 * π * D))
      (mul_ne_zero (mul_ne_zero (by positivity) hD) (Real.sqrt_pos.mpr hq).ne')
  have hφ := (hasDerivAt_maxpow hp (gq D q x y)).comp q hg
  exact hA.mul hφ

theorem continuousOn_KD (c D p : ℝ) (hD : D ≠ 0) (hp : 2 ≤ p) :
    ContinuousOn (fun z : ℝ × ℝ × ℝ => KD c D p z.1 z.2.1 z.2.2) {z | 0 < 1 - z.1 ^ 2} := by
  have hpi : (2:ℝ) * π * D ≠ 0 := mul_ne_zero (by positivity) hD
  have hsq : ∀ z ∈ {z : ℝ × ℝ × ℝ | 0 < 1 - z.1 ^ 2}, √(1 - z.1 ^ 2) ≠ 0 :=
    fun z hz => (Real.sqrt_pos.mpr hz).ne'
  have h1 : ∀ z ∈ {z : ℝ × ℝ × ℝ | 0 < 1 - z.1 ^ 2}, 2 * π * D * √(1 - z.1 ^ 2) ≠ 0 :=
    fun z hz => mul_ne_zero hpi (hsq z hz)
  have h2 : ∀ z ∈ {z : ℝ × ℝ × ℝ | 0 < 1 - z.1 ^ 2}, D * (1 - z.1 ^ 2) ≠ 0 :=
    fun z hz => mul_ne_zero hD (ne_of_gt hz)
  have cgq : ContinuousOn (fun z : ℝ × ℝ × ℝ => gq D z.1 z.2.1 z.2.2)
      {z | 0 < 1 - z.1 ^ 2} := by
    unfold gq
    exact continuousOn_const.sub
      (ContinuousOn.div (Continuous.continuousOn (by fun_prop))
        (Continuous.continuousOn (by fun_prop)) h2)
  have cg : ContinuousOn (fun z : ℝ × ℝ × ℝ => max 0 (gq D z.1 z.2.1 z.2.2))
      {z | 0 < 1 - z.1 ^ 2} :=
    (show Continuous (fun t : ℝ => max 0 t) from
      continuous_const.max continuous_id).comp_continuousOn cgq
  have cp : ContinuousOn (fun z : ℝ × ℝ × ℝ => (max 0 (gq D z.1 z.2.1 z.2.2)) ^ p)
      {z | 0 < 1 - z.1 ^ 2} :=
    (Real.continuous_rpow_const (by linarith)).comp_continuousOn cg
  have cp1 : ContinuousOn (fun z : ℝ × ℝ × ℝ => (max 0 (gq D z.1 z.2.1 z.2.2)) ^ (p - 1))
      {z | 0 < 1 - z.1 ^ 2} :=
    (Real.continuous_rpow_const (by linarith)).comp_continuousOn cg
  have cA : ContinuousOn (fun z : ℝ × ℝ × ℝ => c / (2 * π * D * √(1 - z.1 ^ 2)))
      {z | 0 < 1 - z.1 ^ 2} :=
    ContinuousOn.div continuousOn_const (Continuous.continuousOn (by fun_prop)) h1
  have cA' : ContinuousOn (fun z : ℝ × ℝ × ℝ =>
      (0 * (2 * π * D * √(1 - z.1 ^ 2)) - c * (2 * π * D * ((-(2 * z.1)) / (2 * √(1 - z.1 ^ 2)))))
        / (2 * π * D * √(1 - z.1 ^ 2)) ^ 2) {z | 0 < 1 - z.1 ^ 2} := by
    refine ContinuousOn.div ?_ (Continuous.continuousOn (by fun_prop))
      (fun z hz => pow_ne_zero 2 (h1 z hz))
    refine ContinuousOn.sub (Continuous.continuousOn (by fun_prop))
      (continuousOn_const.mul (continuousOn_const.mul
        (ContinuousOn.div (Continuous.continuousOn (by fun_prop))
          (Continuous.continuousOn (by fun_prop))
          (fun z hz => mul_ne_zero two_ne_zero (hsq z hz)))))
  have cg' : ContinuousOn (fun z : ℝ × ℝ × ℝ =>
      -(((-(2 * z.2.1 * z.2.2)) * (D * (1 - z.1 ^ 2))
          - (z.2.1 ^ 2 - 2 * z.1 * z.2.1 * z.2.2 + z.2.2 ^ 2) * (D * (-(2 * z.1))))
        / (D * (1 - z.1 ^ 2)) ^ 2)) {z | 0 < 1 - z.1 ^ 2} :=
    (ContinuousOn.div (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) (fun z hz => pow_ne_zero 2 (h2 z hz))).neg
  unfold KD
  exact (cA'.mul cp).add (cA.mul ((continuousOn_const.mul cp1).mul cg'))

theorem KD_bound (c D p : ℝ) (hD : D ≠ 0) (hp : 2 ≤ p) (R : ℝ) :
    ∃ M : ℝ, ∀ q x y : ℝ, -(1 / 2) ≤ q → q ≤ 1 / 2 → -R ≤ x → x ≤ R → -R ≤ y → y ≤ R →
      |KD c D p q x y| ≤ M := by
  have hc : ContinuousOn (fun z : ℝ × ℝ × ℝ => KD c D p z.1 z.2.1 z.2.2)
      (Set.Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)) :=
    (continuousOn_KD c D p hD hp).mono (fun z hz => by
      have h1 : -(1 / 2) ≤ z.1 := hz.1.1
      have h2 : z.1 ≤ 1 / 2 := hz.1.2
      show 0 < 1 - z.1 ^ 2
      nlinarith)
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn hc
  refine ⟨M, fun q x y h1 h2 h3 h4 h5 h6 => ?_⟩
  have := hM (q, x, y) ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩
  simpa [Real.norm_eq_abs] using this

theorem KD_zero_of_far (c D p : ℝ) (hD : 0 < D) (hp : 2 ≤ p) (q x y : ℝ)
    (h1 : -(1 / 2) ≤ q) (h2 : q ≤ 1 / 2) (hxy : 2 * D ≤ x ^ 2 + y ^ 2) : KD c D p q x y = 0 := by
  have hp0 : p ≠ 0 := by
    have : 0 < p := by linarith
    exact this.ne'
  have hp1 : p - 1 ≠ 0 := by
    have : 0 < p - 1 := by linarith
    exact this.ne'
  have hN : D ≤ x ^ 2 - 2 * q * x * y + y ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 / 2 + q) (sq_nonneg (x - y)),
      mul_nonneg (by linarith : (0:ℝ) ≤ 1 / 2 - q) (sq_nonneg (x + y))]
  have hq : 0 < 1 - q ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 / 2 + q) (by linarith : (0:ℝ) ≤ 1 / 2 - q)]
  have hg : gq D q x y ≤ 0 := by
    unfold gq
    rw [sub_nonpos, one_le_div (mul_pos hD hq)]
    nlinarith [mul_nonneg hD.le (sq_nonneg q)]
  unfold KD
  rw [max_eq_left hg, Real.zero_rpow hp0, Real.zero_rpow hp1]
  ring

theorem KD_at_zero (c D p x y : ℝ) (hD : D ≠ 0) :
    KD c D p 0 x y = c / (2 * π * D) *
      (p * (max 0 (1 - (x ^ 2 + y ^ 2) / D)) ^ (p - 1) * (2 * x * y / D)) := by
  have hg : gq D 0 x y = 1 - (x ^ 2 + y ^ 2) / D := by
    unfold gq
    rw [show x ^ 2 - 2 * 0 * x * y + y ^ 2 = x ^ 2 + y ^ 2 by ring,
      show D * (1 - (0:ℝ) ^ 2) = D by ring]
  unfold KD
  rw [hg, show √(1 - (0:ℝ) ^ 2) = 1 by norm_num]
  generalize (max 0 (1 - (x ^ 2 + y ^ 2) / D)) ^ (p - 1) = X1
  generalize (max 0 (1 - (x ^ 2 + y ^ 2) / D)) ^ p = X0
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

theorem local_int (h : ℝ → ℝ) (hm : Measurable h)
    (hh : Integrable (fun x => h x ^ 2 * gaussianDensity x)) (R : ℝ) :
    Integrable (fun x : ℝ => (Set.Icc (-R) R).indicator (fun x => |h x|) x) := by
  refine (integrable_indicator_iff measurableSet_Icc).mpr ?_
  have hb : Integrable (fun x => h x ^ 2 * gaussianDensity x * (√(2 * π) * Real.exp (R ^ 2 / 2))
      + (1:ℝ)) (volume.restrict (Set.Icc (-R) R)) :=
    (hh.integrableOn.mul_const _).add (integrable_const (1:ℝ))
  refine Integrable.mono' hb (continuous_abs.measurable.comp hm).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun x hx => ?_)
  rw [Real.norm_eq_abs, abs_abs]
  have e : gaussianDensity x * (√(2 * π) * Real.exp (R ^ 2 / 2))
      = Real.exp ((R ^ 2 - x ^ 2) / 2) := by
    unfold gaussianDensity
    rw [show (R ^ 2 - x ^ 2) / 2 = -x ^ 2 / 2 + R ^ 2 / 2 by ring, Real.exp_add]
    have : √(2 * π) ≠ 0 := by positivity
    field_simp
  have h1 : 1 ≤ Real.exp ((R ^ 2 - x ^ 2) / 2) :=
    Real.one_le_exp (by
      nlinarith [mul_nonneg (sub_nonneg.2 hx.2) (by linarith [hx.1] : (0:ℝ) ≤ R + x)])
  have h2 : |h x| ≤ h x ^ 2 + 1 := by
    nlinarith [sq_nonneg (|h x| - 1), sq_abs (h x), abs_nonneg (h x)]
  have h3 : h x ^ 2 ≤ h x ^ 2 * gaussianDensity x * (√(2 * π) * Real.exp (R ^ 2 / 2)) := by
    rw [mul_assoc, e]
    nlinarith [sq_nonneg (h x)]
  linarith

theorem deriv_part (h : ℝ → ℝ) (hm : Measurable h)
    (hh : Integrable (fun x => h x ^ 2 * gaussianDensity x)) (d : ℕ) (hd : 8 ≤ d) :
    HasDerivAt (correlation d h)
      (∫ p : ℝ × ℝ, h p.1 * h p.2 * (((d:ℝ) - 2) / (2 * Real.pi * (d:ℝ)) *
        (((d:ℝ) - 4) / (d:ℝ)) * p.1 * p.2 * weight d 6 (p.1 ^ 2 + p.2 ^ 2))) 0 := by
  have hD : (8:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hD0 : (0:ℝ) < (d:ℝ) := by linarith
  have hpp : (2:ℝ) ≤ ((d:ℝ) - 4) / 2 := by linarith
  obtain ⟨M, hM⟩ := KD_bound ((d:ℝ) - 2) (d:ℝ) (((d:ℝ) - 4) / 2) hD0.ne' hpp (2 * (d:ℝ))
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _)
    (hM 0 0 0 (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith))
  have hu := local_int h hm hh (2 * (d:ℝ))
  have hbd : Integrable (fun P : ℝ × ℝ => M *
      ((Set.Icc (-(2 * (d:ℝ))) (2 * (d:ℝ))).indicator (fun x => |h x|) P.1 *
        (Set.Icc (-(2 * (d:ℝ))) (2 * (d:ℝ))).indicator (fun x => |h x|) P.2)) :=
    (hu.mul_prod hu).const_mul M
  have hkm : ∀ q : ℝ, Measurable (fun P : ℝ × ℝ => kernel d q P.1 P.2) := by
    intro q
    unfold kernel
    exact measurable_const.mul ((Real.continuous_rpow_const (by linarith)).comp
      (continuous_const.max (by fun_prop))).measurable
  have hhh : Measurable (fun P : ℝ × ℝ => h P.1 * h P.2) :=
    (hm.comp measurable_fst).mul (hm.comp measurable_snd)
  have hFm : ∀ᶠ q in 𝓝 (0:ℝ), AEStronglyMeasurable
      (fun P : ℝ × ℝ => h P.1 * h P.2 * kernel d q P.1 P.2) volume :=
    Eventually.of_forall fun q => (hhh.mul (hkm q)).aestronglyMeasurable
  have hFi : Integrable (fun P : ℝ × ℝ => h P.1 * h P.2 * kernel d 0 P.1 P.2) volume := by
    have e0 : (fun P : ℝ × ℝ => h P.1 * h P.2 * kernel d 0 P.1 P.2)
        = fun P : ℝ × ℝ => h P.1 * h P.2 * (((d:ℝ) - 2) / (2 * π * (d:ℝ)) *
          (max 0 (1 - (P.1 ^ 2 + P.2 ^ 2) / (d:ℝ))) ^ (((d:ℝ) - 4) / 2)) := by
      funext P; rw [kernel_zero]
    rw [e0]
    exact integrable_W h h hm hm (integrable_hE h hm hh) (integrable_hE h hm hh) _ 4 d
      (by norm_num) (by linarith)
  have hF'm : AEStronglyMeasurable (fun P : ℝ × ℝ => h P.1 * h P.2 *
      KD ((d:ℝ) - 2) (d:ℝ) (((d:ℝ) - 4) / 2) 0 P.1 P.2) volume := by
    have e0 : (fun P : ℝ × ℝ => h P.1 * h P.2 *
        KD ((d:ℝ) - 2) (d:ℝ) (((d:ℝ) - 4) / 2) 0 P.1 P.2)
        = fun P : ℝ × ℝ => h P.1 * h P.2 * (((d:ℝ) - 2) / (2 * π * (d:ℝ)) *
          ((((d:ℝ) - 4) / 2) * (max 0 (1 - (P.1 ^ 2 + P.2 ^ 2) / (d:ℝ))) ^ (((d:ℝ) - 4) / 2 - 1)
            * (2 * P.1 * P.2 / (d:ℝ)))) := by
      funext P; rw [KD_at_zero _ _ _ _ _ hD0.ne']
    rw [e0]
    exact (hhh.mul (measurable_const.mul ((measurable_const.mul
      (measurable_W _ _ (by linarith))).mul (by fun_prop)))).aestronglyMeasurable
  have hb : ∀ᵐ P : ℝ × ℝ ∂volume, ∀ q ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2),
      ‖h P.1 * h P.2 * KD ((d:ℝ) - 2) (d:ℝ) (((d:ℝ) - 4) / 2) q P.1 P.2‖ ≤ M *
      ((Set.Icc (-(2 * (d:ℝ))) (2 * (d:ℝ))).indicator (fun x => |h x|) P.1 *
        (Set.Icc (-(2 * (d:ℝ))) (2 * (d:ℝ))).indicator (fun x => |h x|) P.2) := by
    refine Eventually.of_forall fun P q hq => ?_
    by_cases hP : (-(2 * (d:ℝ)) ≤ P.1 ∧ P.1 ≤ 2 * (d:ℝ)) ∧ (-(2 * (d:ℝ)) ≤ P.2 ∧ P.2 ≤ 2 * (d:ℝ))
    · have hK := hM q P.1 P.2 hq.1 hq.2 hP.1.1 hP.1.2 hP.2.1 hP.2.2
      rw [Set.indicator_of_mem (show P.1 ∈ Set.Icc (-(2 * (d:ℝ))) (2 * (d:ℝ)) from hP.1),
        Set.indicator_of_mem (show P.2 ∈ Set.Icc (-(2 * (d:ℝ))) (2 * (d:ℝ)) from hP.2)]
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have := mul_le_mul_of_nonneg_left hK (mul_nonneg (abs_nonneg (h P.1)) (abs_nonneg (h P.2)))
      linarith
    · have hfar : 2 * (d:ℝ) ≤ P.1 ^ 2 + P.2 ^ 2 := by
        by_contra hcon
        rw [not_le] at hcon
        apply hP
        have hR : (0:ℝ) ≤ 2 * (d:ℝ) := by linarith
        exact ⟨abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg P.2]) hR,
          abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg P.1]) hR⟩
      rw [KD_zero_of_far _ _ _ hD0 hpp q P.1 P.2 hq.1 hq.2 hfar, mul_zero, norm_zero]
      exact mul_nonneg hM0 (mul_nonneg (Set.indicator_nonneg (fun _ _ => abs_nonneg _) _)
        (Set.indicator_nonneg (fun _ _ => abs_nonneg _) _))
  have hdiff : ∀ᵐ P : ℝ × ℝ ∂volume, ∀ q ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2),
      HasDerivAt (fun q : ℝ => h P.1 * h P.2 * kernel d q P.1 P.2)
        (h P.1 * h P.2 * KD ((d:ℝ) - 2) (d:ℝ) (((d:ℝ) - 4) / 2) q P.1 P.2) q := by
    refine Eventually.of_forall fun P q hq => ?_
    have hq' : 0 < 1 - q ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hq.2) (by linarith [hq.1] : (0:ℝ) ≤ 1 / 2 + q)]
    exact (hasDerivAt_K ((d:ℝ) - 2) (d:ℝ) (((d:ℝ) - 4) / 2) hD0.ne' hpp P.1 P.2 q hq').const_mul
      (h P.1 * h P.2)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (q : ℝ) (P : ℝ × ℝ) => h P.1 * h P.2 * kernel d q P.1 P.2)
    (F' := fun (q : ℝ) (P : ℝ × ℝ) => h P.1 * h P.2 *
      KD ((d:ℝ) - 2) (d:ℝ) (((d:ℝ) - 4) / 2) q P.1 P.2)
    (Icc_mem_nhds (by norm_num) (by norm_num)) hFm hFi hF'm hb hbd hdiff
  have hev : correlation d h =ᶠ[𝓝 0]
      fun q => ∫ P : ℝ × ℝ, h P.1 * h P.2 * kernel d q P.1 P.2 := by
    filter_upwards [Icc_mem_nhds (a := (-(1 / 2) : ℝ)) (b := 1 / 2) (by norm_num) (by norm_num)]
      with q hq
    have hq1 : q ≠ 1 := by
      have : q < 1 := by linarith [hq.2]
      exact this.ne
    have hq2 : q ≠ -1 := by
      have : -1 < q := by linarith [hq.1]
      exact this.ne'
    unfold correlation
    rw [if_neg hq1, if_neg hq2]
    rfl
  have hval : (∫ P : ℝ × ℝ, h P.1 * h P.2 *
      KD ((d:ℝ) - 2) (d:ℝ) (((d:ℝ) - 4) / 2) 0 P.1 P.2)
      = ∫ p : ℝ × ℝ, h p.1 * h p.2 * (((d:ℝ) - 2) / (2 * Real.pi * (d:ℝ)) *
        (((d:ℝ) - 4) / (d:ℝ)) * p.1 * p.2 * weight d 6 (p.1 ^ 2 + p.2 ^ 2)) := by
    congr 1
    funext P
    rw [KD_at_zero _ _ _ _ _ hD0.ne', weight_eq d _ (by linarith),
      show ((d:ℝ) - 4) / 2 - 1 = ((d:ℝ) - 6) / 2 by ring]
    generalize (max 0 (1 - (P.1 ^ 2 + P.2 ^ 2) / (d:ℝ))) ^ (((d:ℝ) - 6) / 2) = X
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have hd0 : (d:ℝ) ≠ 0 := hD0.ne'
    field_simp
  rw [← hval]
  exact key.2.congr_of_eventuallyEq hev

theorem part3 (h : ℝ → ℝ) (hm : Measurable h)
    (hh : Integrable (fun x => h x ^ 2 * gaussianDensity x)) :
    Tendsto (fun d : ℕ => deriv (correlation d h) 0) atTop
      (𝓝 ((∫ x : ℝ, x * h x * gaussianDensity x) ^ 2)) := by
  have ha : Tendsto (fun d : ℕ => ((d:ℝ) - 2) / (2 * π * (d:ℝ)) * (((d:ℝ) - 4) / (d:ℝ))) atTop
      (𝓝 (1 / (2 * π))) := by
    have := a_tendsto.mul b_tendsto
    rwa [mul_one] at this
  have key := sq_lemma (fun x => x * h x) (measurable_id.mul hm) (integrable_xhE h hm hh) _ ha 6
    (by norm_num)
  refine key.congr' ?_
  filter_upwards [eventually_ge_atTop 8] with d hd
  rw [(deriv_part h hm hh d hd).deriv]
  have hd' : (6:ℝ) < d := by
    have : (8:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  congr 1
  funext p
  rw [weight_eq d _ hd']
  ring

end OMA.P403352

theorem OMA.solution : type_of% @OMA.S_mo_403352.main := by
  intro h hm hh
  exact ⟨fun d hd => OMA.P403352.deriv_part h hm hh d hd, OMA.P403352.part2 h hm hh,
    OMA.P403352.part3 h hm hh, OMA.P403352.part4 h hm hh⟩
