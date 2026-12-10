import OMAStatements.S_mo_162982

/-!
A dyadic energy estimate implies absolute continuity on each interval. After subtracting
the affine chord, an endpoint reflection bounds the remainder by a square-root weight.
Integration by parts and evaluation of the integrable endpoint majorant give C = 16 K.
-/

open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace Zygmund162982

theorem left_weight {a x : ℝ} {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f a x) :
    (∫ y in a..x, deriv f y * (y-a)) = f x * (x-a) - ∫ y in a..x, f y := by
  have hw : AbsolutelyContinuousOnInterval (fun y : ℝ => y-a) a x :=
    (show ContDiff ℝ 1 (fun y : ℝ => y-a) by fun_prop).contDiffOn.absolutelyContinuousOnInterval
  have hd (y : ℝ) : deriv (fun z : ℝ => z-a) y = 1 := by simp
  simpa [hd, mul_comm] using hw.integral_mul_deriv_eq_deriv_mul hf

theorem right_weight {x c : ℝ} {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f x c) :
    (∫ y in x..c, deriv f y * (c-y)) = -(f x * (c-x)) + ∫ y in x..c, f y := by
  have hw : AbsolutelyContinuousOnInterval (fun y : ℝ => c-y) x c :=
    (show ContDiff ℝ 1 (fun y : ℝ => c-y) by fun_prop).contDiffOn.absolutelyContinuousOnInterval
  have hd (y : ℝ) : deriv (fun z : ℝ => c-z) y = -1 := by simp
  simpa [hd, mul_comm] using hw.integral_mul_deriv_eq_deriv_mul hf

theorem weighted_numerator_le {F I N h : ℝ} (hh : 0 < h)
    (hF : |F| ≤ N) (hI : |I| ≤ N * h) :
    |F * h - I| / h ^ 2 ≤ 2 * N / h := by
  apply (div_le_iff₀ (sq_pos_of_pos hh)).2
  calc
    |F * h - I| ≤ |F * h| + |I| := abs_sub _ _
    _ ≤ N * h + N * h := by
      rw [abs_mul, abs_of_pos hh]
      exact add_le_add (mul_le_mul_of_nonneg_right hF hh.le) hI
    _ = 2 * N / h * h ^ 2 := by field_simp; ring

theorem left_average_bound {f : ℝ → ℝ} {a x N : ℝ} (hax : a < x)
    (hf : AbsolutelyContinuousOnInterval f a x)
    (hb : ∀ y ∈ Icc a x, |f y| ≤ N) :
    |(∫ y in a..x, deriv f y * (y-a)) / (x-a)^2| ≤ 2*N/(x-a) := by
  have hint : |∫ y in a..x, f y| ≤ N * (x-a) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := x) (f := f) (C := N) (fun y hy => by
        rw [uIoc_of_le hax.le] at hy
        simpa only [Real.norm_eq_abs] using hb y ⟨hy.1.le, hy.2⟩)
    simpa only [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hax)] using h
  rw [left_weight hf, abs_div, abs_of_nonneg (sq_nonneg (x-a))]
  exact weighted_numerator_le (sub_pos.mpr hax) (hb x ⟨hax.le, le_rfl⟩) hint

theorem right_average_bound {f : ℝ → ℝ} {x c N : ℝ} (hxc : x < c)
    (hf : AbsolutelyContinuousOnInterval f x c)
    (hb : ∀ y ∈ Icc x c, |f y| ≤ N) :
    |(∫ y in x..c, deriv f y * (c-y)) / (c-x)^2| ≤ 2*N/(c-x) := by
  have hint : |∫ y in x..c, f y| ≤ N * (c-x) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := x) (b := c) (f := f) (C := N) (fun y hy => by
        rw [uIoc_of_le hxc.le] at hy
        simpa only [Real.norm_eq_abs] using hb y ⟨hy.1.le, hy.2⟩)
    simpa only [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hxc)] using h
  rw [right_weight hf, abs_div, abs_of_nonneg (sq_nonneg (c-x)),
    neg_add_eq_sub, abs_sub_comm]
  exact weighted_numerator_le (sub_pos.mpr hxc) (hb x ⟨le_rfl, hxc.le⟩) hint

def edgeDist (a c x : ℝ) : ℝ := min (x-a) (c-x)

theorem endpoint_reflection {f : ℝ → ℝ} {a c M : ℝ}
    (ha : f a = 0) (hc : f c = 0)
    (hz : ∀ x ∈ Icc a c, ∀ h : ℝ, 0 < h → h ≤ edgeDist a c x →
      |f (x+h) + f (x-h) - 2*f x| ≤ M*h) :
    ∀ x ∈ Icc a c, ∃ y ∈ Icc a c,
      edgeDist a c y ≤ 2 * edgeDist a c x ∧
      2*|f x| ≤ |f y| + M * edgeDist a c x := by
  intro x hx
  obtain ⟨hax, hxc⟩ := hx
  by_cases hk : x-a ≤ c-x
  · have he : edgeDist a c x = x-a := min_eq_left hk
    refine ⟨x+(x-a), ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [he]
      exact (min_le_left _ _).trans (le_of_eq (by ring))
    · rw [he]
      rcases eq_or_lt_of_le hax with heq | hlt
      · subst x
        simp [ha]
      · have h := hz x ⟨hax,hxc⟩ (x-a) (by linarith) (by rw [he])
        rw [show x-(x-a) = a by ring, ha, add_zero] at h
        have htri := abs_sub_le (2*f x) (f (x+(x-a))) 0
        rw [sub_zero, sub_zero, abs_sub_comm (2*f x), abs_mul,
          abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at htri
        linarith
  · have he : edgeDist a c x = c-x := min_eq_right (le_of_not_ge hk)
    refine ⟨x-(c-x), ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [he]
      exact (min_le_right _ _).trans (le_of_eq (by ring))
    · rw [he]
      rcases eq_or_lt_of_le hxc with heq | hlt
      · subst c
        simp [hc]
      · have h := hz x ⟨hax,hxc⟩ (c-x) (by linarith) (by rw [he])
        rw [show x+(c-x) = c by ring, hc, zero_add] at h
        have htri := abs_sub_le (2*f x) (f (x-(c-x))) 0
        rw [sub_zero, sub_zero, abs_sub_comm (2*f x), abs_mul,
          abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at htri
        linarith

theorem chord_sqrt_bound {f : ℝ → ℝ} {a c M : ℝ}
    (hac : a ≤ c) (hM : 0 ≤ M) (hf : ContinuousOn f (Icc a c))
    (ha : f a = 0) (hc : f c = 0)
    (hz : ∀ x ∈ Icc a c, ∀ h : ℝ, 0 < h → h ≤ edgeDist a c x →
      |f (x+h) + f (x-h) - 2*f x| ≤ M*h) :
    ∀ t ∈ Icc a c, |f t| ≤ 2*M*Real.sqrt ((c-a)*edgeDist a c t) := by
  let w (x : ℝ) := Real.sqrt ((c-a)*edgeDist a c x)
  let F (x : ℝ) := |f x| - 2*M*w x
  have hw : Continuous w := by
    dsimp [w, edgeDist]
    fun_prop
  have hF : ContinuousOn F (Icc a c) := hf.abs.sub (continuousOn_const.mul hw.continuousOn)
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hac) hF
  obtain ⟨y,hy,hdy,hval⟩ := endpoint_reflection ha hc hz x hx
  have hD : 0 ≤ edgeDist a c x := le_min (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
  have hDupper : edgeDist a c x ≤ c-a :=
    (min_le_left _ _).trans (sub_le_sub_right hx.2 a)
  have hDcomp : edgeDist a c x ≤ w x := by
    apply (Real.le_sqrt hD (mul_nonneg (sub_nonneg.mpr hac) hD)).2
    rw [sq]
    exact mul_le_mul_of_nonneg_right hDupper hD
  have hWcomp : w y ≤ 3/2 * w x := by
    have hDy : 0 ≤ edgeDist a c y := le_min (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hy.2)
    have hxw : (w x)^2 = (c-a)*edgeDist a c x := Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hac) hD)
    have hyw : (w y)^2 = (c-a)*edgeDist a c y := Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hac) hDy)
    have hs := mul_le_mul_of_nonneg_left hdy (sub_nonneg.mpr hac)
    have hxn : 0 ≤ w x := Real.sqrt_nonneg _
    have hyn : 0 ≤ w y := Real.sqrt_nonneg _
    nlinarith [sq_nonneg (w x), sq_nonneg (w y - 3/2*w x)]
  have hmaxy : F y ≤ F x := hmax hy
  have hmax0 : F x ≤ 0 := by
    dsimp [F] at hmaxy ⊢
    nlinarith [mul_le_mul_of_nonneg_left hDcomp hM,
      mul_le_mul_of_nonneg_left hWcomp hM]
  intro t ht
  have h := (hmax ht).trans hmax0
  exact sub_nonpos.mp h

theorem sqrt_average_scale {M L h : ℝ} (hL : 0 ≤ L) (hh : 0 < h) :
    2 * (2*M*Real.sqrt (L*h)) / h =
      (4*M*Real.sqrt L) * h ^ (-(1/2 : ℝ)) := by
  rw [Real.sqrt_mul hL, Real.rpow_neg hh.le, ← Real.sqrt_eq_rpow]
  have hpos := Real.sqrt_pos.2 hh
  calc
    _ = 2*(2*M*(Real.sqrt L * Real.sqrt h)) / (Real.sqrt h)^2 := by
      rw [Real.sq_sqrt hh.le]
    _ = _ := by field_simp; ring

theorem inv_sqrt_mass {L : ℝ} :
    (∫ x in 0..L, x ^ (-(1/2 : ℝ))) = 2 * Real.sqrt L := by
  rw [integral_rpow (Or.inl (by norm_num : -1 < -(1/2:ℝ)))]
  rw [show -(1/2:ℝ)+1 = 1/2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  simp
  ring

noncomputable def zygKernel (g : ℝ → ℝ) (a c x : ℝ) :=
  |(∫ y in a..x, deriv g y * (y-a)) / (x-a)^2 -
    (∫ y in x..c, deriv g y * (c-y)) / (c-x)^2|

theorem kernel_majorant {g : ℝ → ℝ} {a c M x : ℝ}
    (hM : 0 ≤ M) (hx : x ∈ Ioo a c) (hg : AbsolutelyContinuousOnInterval g a c)
    (hg0 : ∀ y ∈ Icc a c, |g y| ≤ 2*M*Real.sqrt ((c-a)*edgeDist a c y)) :
    zygKernel g a c x ≤ (4*M*Real.sqrt (c-a)) *
      ((x-a)^(-(1/2 : ℝ)) + (c-x)^(-(1/2 : ℝ))) := by
  obtain ⟨hax,hxc⟩ := hx
  have hac := hax.trans hxc
  have hleft : AbsolutelyContinuousOnInterval g a x :=
    hg.mono (by rw [uIcc_of_le hax.le, uIcc_of_le hac.le]; exact Icc_subset_Icc_right hxc.le)
  have hright : AbsolutelyContinuousOnInterval g x c :=
    hg.mono (by rw [uIcc_of_le hxc.le, uIcc_of_le hac.le]; exact Icc_subset_Icc_left hax.le)
  have lb : ∀ y ∈ Icc a x, |g y| ≤ 2*M*Real.sqrt ((c-a)*(x-a)) := by
    intro y hy
    apply (hg0 y ⟨hy.1, hy.2.trans hxc.le⟩).trans
    gcongr
    exact (min_le_left _ _).trans (sub_le_sub_right hy.2 a)
  have rb : ∀ y ∈ Icc x c, |g y| ≤ 2*M*Real.sqrt ((c-a)*(c-x)) := by
    intro y hy
    apply (hg0 y ⟨hax.le.trans hy.1, hy.2⟩).trans
    gcongr
    exact (min_le_right _ _).trans (sub_le_sub_left hy.1 c)
  have l := left_average_bound hax hleft lb
  have r := right_average_bound hxc hright rb
  rw [sqrt_average_scale (sub_nonneg.mpr hac.le) (sub_pos.mpr hax)] at l
  rw [sqrt_average_scale (sub_nonneg.mpr hac.le) (sub_pos.mpr hxc)] at r
  rw [mul_add]
  exact (abs_sub _ _).trans (add_le_add l r)

theorem endpoint_majorant_integral {a c U : ℝ} (_hac : a < c) :
    (∫ t in a..c, U * ((t-a)^(-(1/2 : ℝ)) + (c-t)^(-(1/2:ℝ)))) =
    4*U*Real.sqrt (c-a) := by
  have hpos : -1 < -(1/2:ℝ) := by norm_num
  have hleft : IntervalIntegrable (fun t : ℝ => (t-a)^(-(1/2 : ℝ))) volume a c := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := c-a) hpos).comp_sub_right a
    simpa using h
  have hright : IntervalIntegrable (fun t : ℝ => (c-t)^(-(1/2 : ℝ))) volume a c := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := c-a) (b := 0) hpos).comp_sub_left c
    simpa using h
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hleft hright]
  rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => t^(-(1/2:ℝ))),
    intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^(-(1/2:ℝ)))]
  simp only [sub_self, inv_sqrt_mass]
  ring

theorem integral_kernel_bound {g : ℝ → ℝ} {a c M : ℝ}
    (hac : a < c) (hM : 0 ≤ M) (hg : AbsolutelyContinuousOnInterval g a c)
    (hg0 : ∀ y ∈ Icc a c, |g y| ≤ 2*M*Real.sqrt ((c-a)*edgeDist a c y)) :
    (∫ x in a..c, zygKernel g a c x) ≤ 16*M*(c-a) := by
  let U := 4*M*Real.sqrt (c-a)
  let major (t : ℝ) := U * ((t-a)^(-(1/2 : ℝ)) + (c-t)^(-(1/2:ℝ)))
  have hpos : -1 < -(1/2:ℝ) := by norm_num
  have hleft : IntervalIntegrable (fun t : ℝ => (t-a)^(-(1/2 : ℝ))) volume a c := by
    simpa using (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := c-a) hpos).comp_sub_right a
  have hright : IntervalIntegrable (fun t : ℝ => (c-t)^(-(1/2 : ℝ))) volume a c := by
    simpa using (intervalIntegral.intervalIntegrable_rpow' (a := c-a) (b := 0) hpos).comp_sub_left c
  have hmajor : IntervalIntegrable major volume a c := (hleft.add hright).const_mul U
  have hbound (t) (ht : t ∈ Ioo a c) : zygKernel g a c t ≤ major t :=
    kernel_majorant hM ht hg hg0
  have hder := hg.intervalIntegrable_deriv
  have wl := hder.mul_continuousOn (show ContinuousOn (fun t : ℝ => t-a) (uIcc a c) by fun_prop)
  have wr := hder.mul_continuousOn (show ContinuousOn (fun t : ℝ => c-t) (uIcc a c) by fun_prop)
  have lcont := (wl.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc ..)).continuousOn
  have rcont := (wr.absolutelyContinuousOnInterval_intervalIntegral (right_mem_uIcc ..)).continuousOn
  have hsub : Ioo a c ⊆ uIcc a c := by rw [uIcc_of_le hac.le]; exact Ioo_subset_Icc_self
  have rc : ContinuousOn (fun x => ∫ y in x..c, deriv g y * (c-y)) (Ioo a c) := by
    convert (rcont.mono hsub).neg using 1
    funext x
    exact intervalIntegral.integral_symm _ _
  have kcont : ContinuousOn (zygKernel g a c) (Ioo a c) := by
    apply ContinuousOn.abs
    apply ContinuousOn.sub
    · exact (lcont.mono hsub).div (by fun_prop) (fun x hx => pow_ne_zero _ (sub_ne_zero.mpr hx.1.ne'))
    · exact rc.div (by fun_prop) (fun x hx => pow_ne_zero _ (sub_ne_zero.mpr hx.2.ne'))
  have hK : IntervalIntegrable (zygKernel g a c) volume a c := by
    apply hmajor.mono_fun'
    · rw [uIoc_of_le hac.le, ← restrict_Ioo_eq_restrict_Ioc]
      exact kcont.aestronglyMeasurable measurableSet_Ioo
    · rw [uIoc_of_le hac.le, ← restrict_Ioo_eq_restrict_Ioc]
      change ∀ᵐ x ∂volume.restrict (Ioo a c), ‖zygKernel g a c x‖ ≤ major x
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact Filter.Eventually.of_forall (fun x hx => by
        simpa only [Real.norm_eq_abs, zygKernel, abs_abs] using hbound x hx)
  calc
    _ ≤ ∫ x in a..c, major x := intervalIntegral.integral_mono_on_of_le_Ioo hac.le hK hmajor hbound
    _ = 4*U*Real.sqrt (c-a) := endpoint_majorant_integral hac
    _ = _ := by
      dsimp [U]
      rw [show 4*(4*M*Real.sqrt (c-a))*Real.sqrt (c-a) = 16*M*(Real.sqrt (c-a))^2 by ring,
        Real.sq_sqrt (sub_nonneg.mpr hac.le)]

theorem affine_integral (s b u v : ℝ) :
    (∫ t in u..v, s*t+b) = s*((v^2-u^2)/2) + b*(v-u) := by
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) ..)
    intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const]
  simp [mul_comm]

theorem kernel_sub_affine {f : ℝ → ℝ} {a c x : ℝ}
    (hx : x ∈ Ioo a c) (hf : AbsolutelyContinuousOnInterval f a c) (s b : ℝ) :
    zygKernel (fun t => f t-(s*t+b)) a c x = zygKernel f a c x := by
  obtain ⟨hax,hxc⟩ := hx
  have hac := hax.trans hxc
  have hleft : AbsolutelyContinuousOnInterval f a x :=
    hf.mono (by rw [uIcc_of_le hax.le, uIcc_of_le hac.le]; exact Icc_subset_Icc_right hxc.le)
  have hright : AbsolutelyContinuousOnInterval f x c :=
    hf.mono (by rw [uIcc_of_le hxc.le, uIcc_of_le hac.le]; exact Icc_subset_Icc_left hax.le)
  have haff : ∀ u v : ℝ, AbsolutelyContinuousOnInterval (fun t : ℝ => s*t+b) u v :=
    fun u v => (show ContDiff ℝ 1 (fun t : ℝ => s*t+b) by fun_prop).contDiffOn.absolutelyContinuousOnInterval
  have gl : AbsolutelyContinuousOnInterval (fun t : ℝ => f t-(s*t+b)) a x := hleft.sub (haff a x)
  have gr : AbsolutelyContinuousOnInterval (fun t : ℝ => f t-(s*t+b)) x c := hright.sub (haff x c)
  unfold zygKernel
  rw [left_weight gl, right_weight gr, left_weight hleft, right_weight hright,
    intervalIntegral.integral_sub hleft.continuousOn.intervalIntegrable (haff a x).continuousOn.intervalIntegrable,
    intervalIntegral.integral_sub hright.continuousOn.intervalIntegrable (haff x c).continuousOn.intervalIntegrable,
    affine_integral, affine_integral]
  congr 1
  field_simp [sub_ne_zero.mpr hax.ne', sub_ne_zero.mpr hxc.ne']
  ring

theorem local_zyg_kernel_bound {f : ℝ → ℝ} {a c M : ℝ}
    (hac : a < c) (hM : 0 ≤ M) (hf : AbsolutelyContinuousOnInterval f a c)
    (hz : ∀ x ∈ Icc a c, ∀ h : ℝ, 0 < h → h ≤ edgeDist a c x →
      |f (x+h) + f (x-h) - 2*f x| ≤ M*h) :
    (∫ x in a..c, zygKernel f a c x) ≤ 16*M*(c-a) := by
  let s := (f c-f a)/(c-a)
  let b := f a-s*a
  let g (t : ℝ) := f t - (s*t+b)
  have hg : AbsolutelyContinuousOnInterval g a c :=
    hf.sub ((show ContDiff ℝ 1 (fun t : ℝ => s*t+b) by fun_prop).contDiffOn.absolutelyContinuousOnInterval)
  have ga : g a = 0 := by dsimp [g,b]; ring
  have gc : g c = 0 := by
    dsimp [g,b,s]
    field_simp [sub_ne_zero.mpr hac.ne']
    ring
  have hz' : ∀ x ∈ Icc a c, ∀ h : ℝ, 0 < h → h ≤ edgeDist a c x →
      |g (x+h) + g (x-h) - 2*g x| ≤ M*h := by
    intro x hx h hh hd
    have e : g (x+h) + g (x-h) - 2*g x = f (x+h) + f (x-h) - 2*f x := by dsimp [g]; ring
    rw [e]
    exact hz x hx h hh hd
  have hb := chord_sqrt_bound hac.le hM (by simpa [uIcc_of_le hac.le] using hg.continuousOn) ga gc hz'
  have heq : EqOn (zygKernel g a c) (zygKernel f a c) (uIoo a c) := by
    rw [uIoo_of_le hac.le]
    exact fun x hx => kernel_sub_affine hx hf s b
  rw [← intervalIntegral.integral_congr_uIoo heq]
  exact integral_kernel_bound hac hM hg hb

theorem log_local_bound {f : ℝ → ℝ} {α K a c : ℝ} (ha : 0 ≤ α) (hac : a < c)
    (hL : c-a < 1) (hK : 0 ≤ K)
    (hz : ∀ x δ : ℝ, 0 < |δ| → |δ| < 1 →
      |f (x+δ) + f (x-δ) - 2*f x| ≤ K*|δ| / Real.log (1/|δ|)^α) :
    ∀ x ∈ Icc a c, ∀ h : ℝ, 0 < h → h ≤ edgeDist a c x →
      |f (x+h) + f (x-h) - 2*f x| ≤ (K / Real.log (1/(c-a))^α)*h := by
  intro x hx h hh hedge
  have hle : h ≤ c-a := hedge.trans ((min_le_left _ _).trans (sub_le_sub_right hx.2 a))
  have ht := hz x h (by rwa [abs_of_pos hh]) (by rw [abs_of_pos hh]; exact hle.trans_lt hL)
  rw [abs_of_pos hh] at ht
  have hbase : 0 < Real.log (1/(c-a)) := Real.log_pos ((one_lt_div (sub_pos.mpr hac)).2 hL)
  have hmono : Real.log (1/(c-a)) ≤ Real.log (1/h) :=
    Real.log_le_log (one_div_pos.mpr (sub_pos.mpr hac)) (one_div_le_one_div_of_le hh hle)
  calc
    _ ≤ _ := ht
    _ ≤ K*h / Real.log (1/(c-a))^α := div_le_div_of_nonneg_left (mul_nonneg hK hh.le)
      (Real.rpow_pos_of_pos hbase _) (Real.rpow_le_rpow hbase.le hmono ha)
    _ = _ := by ring

theorem original_from_ac {α : ℝ} (ha : 1/2 < α) {f : ℝ → ℝ}
    (hAC : ∀ a c : ℝ, a < c → c-a < 1 → AbsolutelyContinuousOnInterval f a c)
    (hz : ∃ K : ℝ, ∀ x δ : ℝ, 0 < |δ| → |δ| < 1 →
      |f (x+δ) + f (x-δ) - 2*f x| ≤ K*|δ| / Real.log (1/|δ|)^α) :
    ∃ C : ℝ, ∀ a c : ℝ, a < c → c-a < 1 →
      (∫ x in a..c, zygKernel f a c x) ≤ C*(c-a) / Real.log (1/(c-a))^α := by
  obtain ⟨K,hK⟩ := hz
  have hk : 0 ≤ K := by
    have h := hK 0 (1/2) (by norm_num) (by norm_num)
    by_contra! hn
    have neg : K*|(1/2:ℝ)| / Real.log (1/|(1/2:ℝ)|)^α < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn (by norm_num))
        (Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) _)
    exact (not_lt_of_ge ((abs_nonneg _).trans h)) neg
  refine ⟨16*K, fun a c hac hL => ?_⟩
  have hd := Real.rpow_pos_of_pos (Real.log_pos ((one_lt_div (sub_pos.mpr hac)).2 hL)) α
  have bound := local_zyg_kernel_bound hac (div_nonneg hk hd.le) (hAC a c hac hL)
    (log_local_bound (by linarith) hac hL hk hK)
  calc
    _ ≤ _ := bound
    _ = _ := by ring

theorem telescoping_abs (p : ℕ → ℝ) {u v : ℕ} (huv : u ≤ v) :
    |p v-p u| ≤ ∑ j ∈ Finset.Ico u v, |p (j+1)-p j| := by
  induction v, huv using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk]
    calc
      _ = |(p k-p u)+(p (k+1)-p k)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add ih le_rfl)

theorem discrete_family_energy {s : Finset ℕ} (p : ℕ → ℝ) (u v : ℕ → ℕ) {N : ℕ}
    (hs : ∀ i ∈ s, u i ≤ v i ∧ v i ≤ N)
    (hd : (s : Set ℕ).PairwiseDisjoint (fun i => Finset.Ico (u i) (v i))) :
    (∑ i ∈ s, |p (v i)-p (u i)|)^2 ≤
    (∑ i ∈ s, ((v i-u i : ℕ):ℝ)) * (∑ j ∈ Finset.range N, (p (j+1)-p j)^2) := by
  let d (j : ℕ) := |p (j+1)-p j|
  let J := s.biUnion (fun i => Finset.Ico (u i) (v i))
  have hJ : J ⊆ Finset.range N := by
    intro j hj
    obtain ⟨i,hi,hj'⟩ := Finset.mem_biUnion.mp hj
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hj').2.trans_le (hs i hi).2)
  have ht : (∑ i ∈ s, |p (v i)-p (u i)|) ≤ ∑ j ∈ J, d j := by
    rw [show (∑ j ∈ J, d j) = ∑ i ∈ s, ∑ j ∈ Finset.Ico (u i) (v i), d j from Finset.sum_biUnion hd]
    exact Finset.sum_le_sum (fun i hi => telescoping_abs p (hs i hi).1)
  have hsum : (∑ j ∈ J, (d j)^2) ≤ ∑ j ∈ Finset.range N, (d j)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hJ (fun j _ _ => sq_nonneg _)
  have hc : (J.card:ℝ) = ∑ i ∈ s, ((v i-u i : ℕ):ℝ) := by
    simp [J, Finset.card_biUnion hd]
  have hCS : (∑ j ∈ J, d j)^2 ≤ (J.card : ℝ) * ∑ j ∈ J, (d j)^2 := sq_sum_le_card_mul_sum_sq
  calc
    _ ≤ (∑ j ∈ J, d j)^2 := by gcongr
    _ ≤ _ := hCS
    _ ≤ (J.card:ℝ) * ∑ j ∈ Finset.range N, (d j)^2 := by gcongr
    _ = _ := by simp [hc,d]

noncomputable def mesh (L : ℝ) (n : ℕ) : ℝ := L/(2:ℝ)^n
noncomputable def node (a L : ℝ) (n j : ℕ) : ℝ := a+(j:ℝ)*mesh L n
noncomputable def snapIndex (a L x : ℝ) (n : ℕ) : ℕ := ⌊(x-a) / mesh L n⌋₊

theorem mesh_pos {L : ℝ} (hL : 0 < L) (n : ℕ) : 0 < mesh L n := by
  dsimp only [mesh]
  positivity

theorem mesh_halves (L : ℝ) (n : ℕ) : 2*mesh L (n+1) = mesh L n := by
  simp [mesh, pow_succ]
  ring

theorem node_at_top (a L : ℝ) (n : ℕ) : node a L n (2^n) = a+L := by
  simp [node, mesh]
  field_simp

theorem mesh_tendsto_zero (L : ℝ) : Tendsto (mesh L) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
  change Tendsto (fun n : ℕ => L / (2:ℝ)^n) atTop (𝓝 0)
  simpa [div_eq_mul_inv] using h.const_mul L

theorem snap_sandwich {a L x : ℝ} (hL : 0 < L) (hx : a ≤ x) (n : ℕ) :
    node a L n (snapIndex a L x n) ≤ x ∧ x < node a L n (snapIndex a L x n+1) := by
  have hh := mesh_pos hL n
  have hr : 0 ≤ (x-a)/mesh L n := div_nonneg (sub_nonneg.mpr hx) hh.le
  have low := (le_div_iff₀ hh).mp (Nat.floor_le hr)
  have high := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one ((x-a)/mesh L n))
  dsimp only [node, snapIndex]
  push_cast
  constructor <;> linarith

theorem node_strictMono {a L : ℝ} (hL : 0 < L) (n : ℕ) : StrictMono (node a L n) := by
  intro i j h
  dsimp [node]
  gcongr
  exact mesh_pos hL n

theorem snap_tendsto {a L x : ℝ} (hL : 0 < L) (hx : a ≤ x) :
    Tendsto (fun n => node a L n (snapIndex a L x n)) atTop (𝓝 x) := by
  have left : Tendsto (fun n => x-mesh L n) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.sub (mesh_tendsto_zero L)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le left tendsto_const_nhds
  · intro n
    obtain ⟨_,hu⟩ := snap_sandwich hL hx n
    dsimp [node] at hu ⊢
    push_cast at hu
    linarith
  · intro n
    exact (snap_sandwich hL hx n).1

theorem snapped_family_bound {s : Finset ℕ} {f : ℝ → ℝ} {a L B : ℝ}
    (hL : 0 < L) (hf : Continuous f) (u v : ℕ → ℝ)
    (hs : ∀ i ∈ s, a ≤ u i ∧ u i ≤ v i ∧ v i ≤ a+L)
    (hd : (s : Set ℕ).PairwiseDisjoint (fun i => Ioc (u i) (v i)))
    (hE : ∀ n, ∑ j ∈ Finset.range (2^n), (f (node a L n (j+1))-f (node a L n j))^2 ≤ mesh L n * B) :
    (∑ i ∈ s, |f (v i)-f (u i)|)^2 ≤ (∑ i ∈ s, (v i-u i)) * B := by
  let U (n i : ℕ) := snapIndex a L (u i) n
  let V (n i : ℕ) := snapIndex a L (v i) n
  have hi (n i : ℕ) (his : i ∈ s) : U n i ≤ V n i ∧ V n i ≤ 2^n := by
    obtain ⟨hau, huv, hvb⟩ := hs i his
    constructor
    · apply Nat.floor_mono
      gcongr
      exact (mesh_pos hL n).le
    · apply (node_strictMono (a := a) hL n).le_iff_le.mp
      rw [node_at_top]
      exact (snap_sandwich hL (hau.trans huv) n).1.trans hvb
  have disj (n : ℕ) : (s : Set ℕ).PairwiseDisjoint (fun i => Finset.Ico (U n i) (V n i)) := by
    intro i hie k hke hik
    apply Finset.disjoint_left.mpr
    intro j hji hjk
    have mem (b : ℕ) (hb : b ∈ s) (hj : j ∈ Finset.Ico (U n b) (V n b)) :
        node a L n (j+1) ∈ Ioc (u b) (v b) := by
      obtain ⟨hu,hv⟩ := Finset.mem_Ico.mp hj
      obtain ⟨hau, huv, _⟩ := hs b hb
      exact ⟨(snap_sandwich hL hau n).2.trans_le ((node_strictMono hL n).monotone (Nat.succ_le_succ hu)),
        ((node_strictMono hL n).monotone hv).trans (snap_sandwich hL (hau.trans huv) n).1⟩
    exact Set.disjoint_left.mp (hd hie hke hik) (mem i hie hji) (mem k hke hjk)
  have per (n : ℕ) :
      (∑ i ∈ s, |f (node a L n (V n i))-f (node a L n (U n i))|)^2 ≤
      (∑ i ∈ s, (node a L n (V n i)-node a L n (U n i))) * B := by
    have h := discrete_family_energy (fun j => f (node a L n j)) (U n) (V n) (hi n) (disj n)
    calc
      _ ≤ _ := h
      _ ≤ (∑ i ∈ s, ((V n i-U n i : ℕ):ℝ)) * (mesh L n * B) :=
        mul_le_mul_of_nonneg_left (hE n) (by positivity)
      _ = _ := by
        rw [← mul_assoc, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro i his
        rw [Nat.cast_sub (hi n i his).1]
        dsimp [node]
        ring
  apply le_of_tendsto_of_tendsto' (b := atTop) _ _ per
  · apply Filter.Tendsto.pow
    apply tendsto_finsetSum
    intro i his
    exact ((hf.continuousAt.tendsto.comp (snap_tendsto hL ((hs i his).1.trans (hs i his).2.1))).sub
      (hf.continuousAt.tendsto.comp (snap_tendsto hL (hs i his).1))).abs
  · apply Filter.Tendsto.mul_const
    apply tendsto_finsetSum
    intro i his
    exact (snap_tendsto hL ((hs i his).1.trans (hs i his).2.1)).sub (snap_tendsto hL (hs i his).1)

theorem ac_of_mesh_energy {f : ℝ → ℝ} {a c B : ℝ} (hac : a < c) (hf : Continuous f)
    (hB : 0 ≤ B)
    (hE : ∀ n, ∑ j ∈ Finset.range (2^n),
      (f (node a (c-a) n (j+1))-f (node a (c-a) n j))^2 ≤ mesh (c-a) n * B) :
    AbsolutelyContinuousOnInterval f a c := by
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  refine ⟨ε^2/(B+1), by positivity, ?_⟩
  rintro ⟨m,I⟩ hI hsmall
  let u (i : ℕ) := min (I i).1 (I i).2
  let v (i : ℕ) := max (I i).1 (I i).2
  have hends := hI.1
  have hs : ∀ i ∈ Finset.range m, a ≤ u i ∧ u i ≤ v i ∧ v i ≤ a+(c-a) := by
    intro i hi
    obtain ⟨hu,hv⟩ := hends i hi
    rw [uIcc_of_le hac.le] at hu hv
    exact ⟨le_min hu.1 hv.1, (min_le_left _ _).trans (le_max_left _ _), by
      dsimp [v]; rw [show a+(c-a)=c by ring]; exact max_le hu.2 hv.2⟩
  have hb := snapped_family_bound (sub_pos.mpr hac) hf u v hs hI.2 hE
  have hfabs (i : ℕ) : |f (v i)-f (u i)| = dist (f (I i).1) (f (I i).2) := by
    rcases le_total (I i).1 (I i).2 with h|h
    · simp [u,v,min_eq_left h,max_eq_right h,Real.dist_eq,abs_sub_comm]
    · simp [u,v,min_eq_right h,max_eq_left h,Real.dist_eq]
  have habs (i : ℕ) : v i-u i = dist (I i).1 (I i).2 := by
    rcases le_total (I i).1 (I i).2 with h|h
    · simp [u,v,min_eq_left h,max_eq_right h,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr h)]
    · simp [u,v,min_eq_right h,max_eq_left h,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
  simp only [hfabs,habs] at hb
  have hsmall' := (lt_div_iff₀ (by positivity : 0 < B+1)).mp hsmall
  have hnonneg : 0 ≤ ∑ i ∈ Finset.range m, dist (I i).1 (I i).2 := by positivity
  dsimp only at hsmall' ⊢
  nlinarith


theorem sum_even_odd (g : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (2*n), g j) = ∑ i ∈ Finset.range n, (g (2*i)+g (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

theorem nodes_refine (a L : ℝ) (n j : ℕ) :
    node a L (n+1) (2*j) = node a L n j ∧
    node a L (n+1) (2*j+2) = node a L n (j+1) ∧
    node a L (n+1) (2*j+1) - mesh L (n+1) = node a L n j ∧
    node a L (n+1) (2*j+1) + mesh L (n+1) = node a L n (j+1) := by
  dsimp only [node]
  push_cast
  rw [← mesh_halves L n]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

noncomputable def gridEnergy (f : ℝ → ℝ) (a L : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (2^n), (f (node a L n (j+1))-f (node a L n j))^2 / mesh L n

theorem two_cell_energy {u v w e h : ℝ} (hh : 0<h)
    (hs : |w+u-2*v| ≤ e*h) :
    (v-u)^2/h + (w-v)^2/h ≤ (w-u)^2/(2*h)+h*e^2/2 := by
  have hq : (w+u-2*v)^2 ≤ (e*h)^2 := by
    rw [← sq_abs (w+u-2*v)]
    gcongr
  field_simp
  nlinarith

theorem gridEnergy_step {f : ℝ → ℝ} {a L : ℝ} (hL : 0 < L) (e : ℕ → ℝ)
    (hs : ∀ n (x : ℝ), |f (x+mesh L (n+1))+f (x-mesh L (n+1))-2*f x| ≤ e n * mesh L (n+1))
    (n : ℕ) : gridEnergy f a L (n+1) ≤ gridEnergy f a L n + (L/4)*(e n)^2 := by
  let h := mesh L (n+1)
  let A := fun j => f (node a L n j)
  let M := fun j => f (node a L (n+1) (2*j+1))
  let Q := fun j => (f (node a L (n+1) (j+1)) - f (node a L (n+1) j))^2/h
  have cell (i : ℕ) : Q (2*i)+Q (2*i+1) ≤ (A (i+1)-A i)^2/mesh L n + h*(e n)^2/2 := by
    obtain ⟨he,he',hm,hp⟩ := nodes_refine a L n i
    have hs' := hs n (node a L (n+1) (2*i+1))
    rw [hm,hp] at hs'
    dsimp only [Q,A,M,h]
    rw [he,he',← mesh_halves L n]
    exact two_cell_energy (mesh_pos hL _) hs'
  change (∑ j ∈ Finset.range (2^(n+1)), Q j) ≤ _
  rw [pow_succ, Nat.mul_comm (2^n) 2, sum_even_odd]
  calc
    _ ≤ ∑ i ∈ Finset.range (2^n), ((A (i+1)-A i)^2/mesh L n+h*(e n)^2/2) :=
      Finset.sum_le_sum (fun i _ => cell i)
    _ = _ := by
      rw [Finset.sum_add_distrib]
      congr 1
      simp [h, mesh, pow_succ]
      field_simp
      ring

theorem energy_uniform {f : ℝ → ℝ} {a L : ℝ} (hL : 0 < L) (e : ℕ → ℝ)
    (hs : ∀ n (x : ℝ), |f (x+mesh L (n+1))+f (x-mesh L (n+1))-2*f x| ≤ e n * mesh L (n+1))
    (he : Summable (fun n => (e n)^2)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ∑ j ∈ Finset.range (2^n),
      (f (node a L n (j+1))-f (node a L n j))^2 ≤ mesh L n * B := by
  let B := gridEnergy f a L 0+(L/4)*∑' n, (e n)^2
  have base0 : 0 ≤ gridEnergy f a L 0 := by
    apply Finset.sum_nonneg
    intro i hi
    exact div_nonneg (sq_nonneg _) (mesh_pos hL 0).le
  refine ⟨B, add_nonneg base0 (mul_nonneg (by positivity) (tsum_nonneg (fun n => sq_nonneg _))), ?_⟩
  have hpart (n : ℕ) : gridEnergy f a L n ≤ gridEnergy f a L 0+(L/4)*(∑ i ∈ Finset.range n, (e i)^2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := gridEnergy_step (a := a) hL e hs n
      rw [Finset.sum_range_succ, mul_add]
      linarith
  intro n
  have hbound : gridEnergy f a L n ≤ B := by
    apply (hpart n).trans
    dsimp only [B]
    gcongr
    exact he.sum_le_tsum _ (fun i _ => sq_nonneg _)
  have hm := mul_le_mul_of_nonneg_left hbound (mesh_pos hL n).le
  rw [gridEnergy, Finset.mul_sum] at hm
  simpa [mul_div_cancel₀ _ (mesh_pos hL n).ne', mul_div_assoc'] using hm


theorem local_ac_of_log_condition {α : ℝ} (hα : 1/2 < α) {f : ℝ → ℝ} (hf : Continuous f)
    {K : ℝ} (hz : ∀ x δ : ℝ, 0 < |δ| → |δ| < 1 →
      |f (x+δ)+f (x-δ)-2*f x| ≤ K*|δ| / Real.log (1/|δ|)^α)
    {a c : ℝ} (hac : a < c) (hsmall : c-a<1) : AbsolutelyContinuousOnInterval f a c := by
  let L := c-a
  let D := |K| / (Real.log 2)^α
  let e (n : ℕ) := D / |(n:ℝ)+1|^α
  have hL : 0 < L := sub_pos.mpr hac
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha0 : 0 ≤ α := by linarith
  have hsum : Summable (fun n => (e n)^2) := by
    have hp : Summable (fun n : ℕ => 1/|(n:ℝ)+1|^(2*α)) :=
      (Real.summable_one_div_nat_add_rpow 1 (2*α)).2 (by linarith)
    apply (hp.mul_left (D^2)).congr
    intro n
    dsimp [e]
    conv_rhs => rw [div_pow]
    have power : (|(n:ℝ)+1|^α)^2 = |(n:ℝ)+1|^(2*α) := by
      rw [← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _), mul_comm]
    rw [power]
    ring
  have step (n) (x : ℝ) :
      |f (x+mesh L (n+1))+f (x-mesh L (n+1))-2*f x| ≤ e n*mesh L (n+1) := by
    have hh := mesh_pos hL (n+1)
    have hlt : mesh L (n+1) < 1 := by
      apply lt_of_le_of_lt _ hsmall
      apply div_le_self hL.le
      exact one_le_pow₀ (by norm_num)
    have h := hz x (mesh L (n+1)) (by rwa [abs_of_pos hh]) (by rwa [abs_of_pos hh])
    rw [abs_of_pos hh] at h
    have logid : Real.log (1/mesh L (n+1)) = ((n:ℝ)+1)*Real.log 2 - Real.log L := by
      dsimp only [mesh]
      rw [one_div_div, Real.log_div (by positivity) hL.ne', Real.log_pow]
      push_cast
      ring
    have logbound : ((n:ℝ)+1)*Real.log 2 ≤ Real.log (1/mesh L (n+1)) := by
      rw [logid]
      linarith [Real.log_neg hL hsmall]
    have bp : 0 < ((n:ℝ)+1)*Real.log 2 := by positivity
    have realp := Real.rpow_le_rpow bp.le logbound ha0
    have denpos := Real.rpow_pos_of_pos bp α
    calc
      _ ≤ _ := h
      _ ≤ |K| * mesh L (n+1) / Real.log (1/mesh L (n+1))^α := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K) hh.le)
          (denpos.le.trans realp)
      _ ≤ |K| * mesh L (n+1) / (((n:ℝ)+1)*Real.log 2)^α :=
        div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) hh.le) denpos realp
      _ = _ := by
        rw [Real.mul_rpow (by positivity : (0:ℝ) ≤ (n:ℝ)+1) hl2.le]
        dsimp [e,D]
        rw [abs_of_pos (by positivity : (0:ℝ)<(n:ℝ)+1)]
        ring
  obtain ⟨B,hB,hE⟩ := energy_uniform (a := a) hL e step hsum
  exact ac_of_mesh_energy hac hf hB hE


end Zygmund162982

theorem OMA.solution : type_of% @OMA.S_mo_162982.main := by
  intro α hα f hf hz
  apply Zygmund162982.original_from_ac hα _ hz
  intro a c hac hsmall
  obtain ⟨K,hK⟩ := hz
  exact Zygmund162982.local_ac_of_log_condition hα hf hK hac hsmall
