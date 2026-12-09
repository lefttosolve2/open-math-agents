import OMAStatements.S_mo_366816

noncomputable section

namespace OMA.S_mo_366816

open Complex Filter MeasureTheory Set
open scoped Topology ComplexConjugate

private def s : ℝ := Real.sqrt 3 / 2

private theorem s_eq : Real.sqrt 3 / 2 = s := rfl

private theorem s_pos : 0 < s := by dsimp [s]; positivity

private theorem s_sq : s ^ 2 = 3 / 4 := by
  rw [s, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem saddle_sq : saddle ^ 2 = (1 / 2 : ℂ) + s * I := by
  apply Complex.ext <;>
    simp [saddle, s_eq, pow_two, Complex.mul_re,
      Complex.mul_im, Complex.normSq, Complex.add_re, Complex.add_im] <;>
    nlinarith [s_sq]

private theorem saddle_cube : saddle ^ 3 = I := by
  rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, saddle_sq]
  apply Complex.ext <;>
    simp [saddle, s_eq, Complex.mul_re,
      Complex.mul_im, Complex.normSq, Complex.add_re, Complex.add_im] <;>
    nlinarith [s_sq]

private theorem kernel_re (k x y : ℝ) :
    (-(x + y * I : ℂ) ^ 4 + I * (k : ℂ) * (x + y * I)).re =
      -x ^ 4 + 6 * x ^ 2 * y ^ 2 - y ^ 4 - k * y := by
  simp [pow_succ, Complex.mul_re, Complex.mul_im]
  ring

private theorem uniform_bound (k x y Y : ℝ) (hy : 0 ≤ y) (hY : y ≤ Y) :
    ‖kernel k (x + y * I)‖ ≤ Real.exp ((6 * Y ^ 2 + 1) ^ 2 + |k| * Y - x ^ 2) := by
  rw [kernel, Complex.norm_exp, kernel_re]
  apply Real.exp_le_exp.mpr
  have hy2 : y ^ 2 ≤ Y ^ 2 := by gcongr
  have hxy : 6 * x ^ 2 * y ^ 2 ≤ 6 * x ^ 2 * Y ^ 2 := by gcongr
  have hky : -k * y ≤ |k| * Y :=
    (mul_le_mul_of_nonneg_right (neg_le_abs k) hy).trans
      (mul_le_mul_of_nonneg_left hY (abs_nonneg _))
  nlinarith [sq_nonneg (x ^ 2 - (6 * Y ^ 2 + 1) / 2), sq_nonneg (6 * Y ^ 2 + 1),
    pow_nonneg (by positivity : 0 ≤ y) 4]

private theorem horizontal_integrable (k y : ℝ) (hy : 0 ≤ y) :
    Integrable (fun x : ℝ => kernel k (x + y * I)) := by
  let C := (6 * y ^ 2 + 1) ^ 2 + |k| * y
  have hdom : Integrable (fun x : ℝ => Real.exp C * Real.exp (-x ^ 2)) :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul (Real.exp C)).congr
      (ae_of_all _ fun x => by simp)
  refine hdom.mono' (by unfold kernel; fun_prop) (ae_of_all _ fun x => ?_)
  rw [← Real.exp_add]
  exact uniform_bound k x y y hy le_rfl

private theorem vertical_limit (k y : ℝ) (hy : 0 ≤ y) (sgn : ℝ) (hs : sgn ^ 2 = 1) :
    Tendsto (fun R : ℝ => ∫ t : ℝ in 0..y, kernel k ((sgn * R : ℝ) + t * I)) atTop (𝓝 0) := by
  let C := (6 * y ^ 2 + 1) ^ 2 + |k| * y
  have hsquare : Tendsto (fun R : ℝ => R ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  have hsub : Tendsto (fun R : ℝ => C - R ^ 2) atTop atBot :=
    tendsto_atBot_add_const_left _ C (tendsto_neg_atTop_atBot.comp hsquare)
  have hsmall : Tendsto (fun R : ℝ => Real.exp (C - R ^ 2) * y) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hsub).mul_const y
  apply squeeze_zero_norm' _ hsmall
  refine Eventually.of_forall fun R => ?_
  have hle (t : ℝ) (ht : t ∈ uIoc 0 y) :
      ‖kernel k ((sgn * R : ℝ) + t * I)‖ ≤ Real.exp (C - R ^ 2) := by
    rw [uIoc_of_le hy] at ht
    simpa only [C, mul_pow, hs, one_mul] using uniform_bound k (sgn * R) t y ht.1.le ht.2
  simpa only [sub_zero, abs_of_nonneg hy] using intervalIntegral.norm_integral_le_of_norm_le_const hle

private theorem horizontal_shift (k y : ℝ) (hy : 0 ≤ y) :
    (∫ x : ℝ, kernel k x) = ∫ x : ℝ, kernel k (x + y * I) := by
  let bottom := fun R : ℝ => ∫ x : ℝ in -R..R, kernel k x
  let top := fun R : ℝ => ∫ x : ℝ in -R..R, kernel k (x + y * I)
  let east := fun R : ℝ => ∫ t : ℝ in 0..y, kernel k (R + t * I)
  let west := fun R : ℝ => ∫ t : ℝ in 0..y, kernel k ((-R : ℝ) + t * I)
  have hdiff : Differentiable ℂ (kernel k) := by unfold kernel; fun_prop
  have hrect (R : ℝ) : bottom R - top R + I • east R - I • west R = 0 := by
    simpa [bottom, top, east, west] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn (kernel k) ⟨-R, 0⟩ ⟨R, y⟩
        hdiff.differentiableOn
  have hb : Tendsto bottom atTop (𝓝 (∫ x : ℝ, kernel k x)) := by
    have h0 : Integrable (fun x : ℝ => kernel k x) := by
      simpa using horizontal_integrable k 0 le_rfl
    exact intervalIntegral_tendsto_integral h0 tendsto_neg_atTop_atBot tendsto_id
  have ht : Tendsto top atTop (𝓝 (∫ x : ℝ, kernel k (x + y * I))) :=
    intervalIntegral_tendsto_integral (horizontal_integrable k y hy) tendsto_neg_atTop_atBot tendsto_id
  have he : Tendsto east atTop (𝓝 0) := by simpa [east] using vertical_limit k y hy 1 (by norm_num)
  have hw : Tendsto west atTop (𝓝 0) := by simpa [west] using vertical_limit k y hy (-1) (by norm_num)
  have hall := ((hb.sub ht).add (he.const_smul I)).sub (hw.const_smul I)
  have hzero : Tendsto (fun R : ℝ => bottom R - top R + I • east R - I • west R) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun R => (hrect R).symm
  have h := tendsto_nhds_unique hall hzero
  simpa only [smul_zero, add_zero, sub_zero, sub_eq_zero] using h

private def angle (r : ℝ) : ℂ := I * ((3 * s * r ^ 4 : ℝ) : ℂ)
private def decay (r : ℝ) : ℝ := 3 / 2 * r ^ 4
private def offset (r : ℝ) : ℂ := (decay r : ℂ) - angle r
private def shifted (r x : ℝ) : ℂ := kernel (4 * r ^ 3) (x + (r / 2 : ℝ) * I)

private def delta (r t : ℝ) : ℂ :=
  -(6 * saddle ^ 2) * (t : ℂ) ^ 2 - 4 * saddle * (t : ℂ) ^ 3 * ((r⁻¹ : ℝ) : ℂ) ^ 2 -
    (t : ℂ) ^ 4 * ((r⁻¹ : ℝ) : ℂ) ^ 4

private theorem saddle_value : -saddle ^ 4 + 4 * I * saddle = -(3 / 2 : ℂ) + 3 * s * I := by
  rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ, saddle_cube]
  apply Complex.ext <;> simp [saddle, s_eq, Complex.mul_re, Complex.mul_im] <;> ring

private theorem at_rescaled_point {r : ℝ} (hr : 0 < r) (t : ℝ) :
    exp (offset r) * shifted r (s * r + r⁻¹ * t) = exp (delta r t) := by
  rw [shifted, kernel, ← Complex.exp_add]
  congr 1
  have harg : ((s * r + r⁻¹ * t : ℝ) : ℂ) + ((r / 2 : ℝ) : ℂ) * I =
      (r : ℂ) * saddle + ((r⁻¹ : ℝ) : ℂ) * (t : ℂ) := by
    simp only [saddle, s_eq, ofReal_add, ofReal_mul, ofReal_div, ofReal_ofNat]
    ring
  have hinv : (r : ℂ) * ((r⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hr.ne'
  rw [harg]
  push_cast
  calc
    _ = offset r + (r : ℂ) ^ 4 * (-saddle ^ 4 + 4 * I * saddle) +
          4 * (r : ℂ) ^ 3 * (I - saddle ^ 3) * ((r⁻¹ : ℝ) : ℂ) * (t : ℂ) -
          6 * saddle ^ 2 * (t : ℂ) ^ 2 * ((r : ℂ) * ((r⁻¹ : ℝ) : ℂ)) ^ 2 -
          4 * saddle * (t : ℂ) ^ 3 * ((r : ℂ) * ((r⁻¹ : ℝ) : ℂ)) * ((r⁻¹ : ℝ) : ℂ) ^ 2 -
          (t : ℂ) ^ 4 * ((r⁻¹ : ℝ) : ℂ) ^ 4 := by simp only [Complex.ofReal_inv]; ring
    _ = _ := by
      rw [saddle_value, saddle_cube, hinv]
      simp [delta, offset, decay, angle]
      ring

private theorem delta_re (r t : ℝ) : (delta r t).re = -(t ^ 2 * (2 * s + t * (r⁻¹) ^ 2) ^ 2) := by
  have hs4 : 3 = 4 * s ^ 2 := by nlinarith [s_sq]
  have hre : saddle.re = s := by simp [saddle, s_eq]
  have hsqre : (saddle ^ 2).re = 1 / 2 := by rw [saddle_sq]; simp [Complex.mul_re]
  simp only [delta, ← Complex.ofReal_pow, Complex.sub_re, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
    Complex.im_ofNat, hre, hsqre, zero_mul, mul_zero, sub_zero, zero_add, add_zero]
  calc
    _ = -(3 : ℝ) * t ^ 2 - 4 * s * t ^ 3 * (r⁻¹) ^ 2 - t ^ 4 * (r⁻¹) ^ 4 := by ring
    _ = _ := by rw [hs4]; ring

private def leftEdge (r : ℝ) := -s * r ^ 2
private def localKernel (r : ℝ) : ℝ → ℂ := (Ioi (leftEdge r)).indicator fun t => exp (delta r t)
private def J (r : ℝ) : ℂ := ∫ t : ℝ, localKernel r t

private theorem localKernel_bound {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ‖localKernel r t‖ ≤ Real.exp (-s ^ 2 * t ^ 2) := by
  by_cases h : t ∈ Ioi (leftEdge r)
  · rw [localKernel, indicator_of_mem h, Complex.norm_exp, delta_re]
    have hc : r ^ 2 * (r⁻¹) ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hr.ne', one_pow]
    have hh := mul_le_mul_of_nonneg_right (show -s * r ^ 2 ≤ t from h.le) (sq_nonneg r⁻¹)
    have hh' : -s ≤ t * (r⁻¹) ^ 2 := by
      rwa [mul_assoc, hc, mul_one] at hh
    have hlow : s ≤ 2 * s + t * (r⁻¹) ^ 2 := by linarith
    have hsq : s ^ 2 ≤ (2 * s + t * (r⁻¹) ^ 2) ^ 2 := by gcongr; exact s_pos.le
    exact Real.exp_le_exp.mpr (by
      have := mul_le_mul_of_nonneg_left hsq (sq_nonneg t)
      linarith)
  · simp [localKernel, indicator_of_notMem h, Real.exp_nonneg]

private theorem delta_limit (t : ℝ) :
    Tendsto (fun r : ℝ => delta r t) atTop (𝓝 (-(6 * saddle ^ 2) * (t : ℂ) ^ 2)) := by
  have hzero : Tendsto (fun r : ℝ => ((r⁻¹ : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal
  have h2 := (hzero.pow 2).const_mul (4 * saddle * (t : ℂ) ^ 3)
  have h4 := (hzero.pow 4).const_mul ((t : ℂ) ^ 4)
  simpa only [delta, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_pow (by decide : (4 : ℕ) ≠ 0),
    mul_zero, sub_zero] using ((tendsto_const_nhds (x := -(6 * saddle ^ 2) * (t : ℂ) ^ 2)).sub h2).sub h4

private theorem J_limit : Tendsto J atTop (𝓝 gauss) := by
  have hb : 0 < (6 * saddle ^ 2).re := by simp [saddle_sq, Complex.mul_re]
  rw [gauss, ← integral_gaussian_complex hb]
  apply tendsto_integral_filter_of_dominated_convergence (fun t : ℝ => Real.exp (-s ^ 2 * t ^ 2))
  · exact Eventually.of_forall fun r =>
      (Continuous.stronglyMeasurable (by unfold delta; fun_prop :
        Continuous (fun t : ℝ => exp (delta r t)))).indicator measurableSet_Ioi |>.aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact ae_of_all _ (localKernel_bound hr)
  · exact integrable_exp_neg_mul_sq (sq_pos_of_pos s_pos)
  · refine ae_of_all _ fun t => ?_
    have ht : Tendsto leftEdge atTop atBot :=
      (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).const_mul_atTop_of_neg (neg_neg_of_pos s_pos)
    refine (Complex.continuous_exp.continuousAt.tendsto.comp (delta_limit t)).congr' ?_
    filter_upwards [ht.eventually (eventually_lt_atBot t)] with r hr
    change exp (delta r t) = localKernel r t
    exact (indicator_of_mem hr (fun u : ℝ => exp (delta r u))).symm

private theorem shifted_neg (r x : ℝ) : shifted r (-x) = conj (shifted r x) := by
  unfold shifted kernel
  rw [← Complex.exp_conj]
  congr 1
  push_cast
  simp [map_add, map_mul, map_pow, map_neg, map_ofNat]
  ring

private def halfIntegral (r : ℝ) : ℂ := ∫ x in Ioi (0 : ℝ), shifted r x

private theorem shift_and_split {r : ℝ} (hr : 0 < r) :
    (∫ x : ℝ, kernel (4 * r ^ 3) x) = halfIntegral r + conj (halfIntegral r) := by
  rw [horizontal_shift (4 * r ^ 3) (r / 2) (by positivity)]
  change (∫ x : ℝ, shifted r x) = _
  have hfi : Integrable (shifted r) := horizontal_integrable _ _ (by positivity)
  calc
    (∫ x : ℝ, shifted r x) = halfIntegral r + ∫ x in Iic (0 : ℝ), shifted r x := by
      simpa [halfIntegral, compl_Ioi] using (integral_add_compl measurableSet_Ioi hfi).symm
    _ = halfIntegral r + ∫ x in Ioi (0 : ℝ), shifted r (-x) := by
      rw [integral_comp_neg_Ioi, neg_zero]
    _ = _ := by simp only [shifted_neg, integral_conj, halfIntegral]

private theorem rescaled_pos_iff {r : ℝ} (hr : 0 < r) (t : ℝ) :
    0 < s * r + r⁻¹ * t ↔ t ∈ Ioi (leftEdge r) := by
  have hp : (s * r + r⁻¹ * t) * r = s * r ^ 2 + t := by
    calc
      _ = s * r ^ 2 + (r⁻¹ * r) * t := by ring
      _ = _ := by rw [inv_mul_cancel₀ hr.ne', one_mul]
  rw [← mul_pos_iff_of_pos_right hr, hp]
  change 0 < s * r ^ 2 + t ↔ -s * r ^ 2 < t
  constructor <;> intro h <;> linarith

private theorem J_exact {r : ℝ} (hr : 0 < r) :
    J r = exp (offset r) * ((r : ℂ) * halfIntegral r) := by
  let f := (Ioi (0 : ℝ)).indicator (shifted r)
  have hf (t : ℝ) : localKernel r t = exp (offset r) * f (s * r + r⁻¹ * t) := by
    by_cases h : t ∈ Ioi (leftEdge r)
    · rw [localKernel, indicator_of_mem h]
      have h' : s * r + r⁻¹ * t ∈ Ioi (0 : ℝ) := (rescaled_pos_iff hr t).mpr h
      simp only [f, indicator_of_mem h']
      exact (at_rescaled_point hr t).symm
    · have h' : s * r + r⁻¹ * t ∉ Ioi (0 : ℝ) := fun ht => h ((rescaled_pos_iff hr t).mp ht)
      simp only [localKernel, f, indicator_of_notMem h, indicator_of_notMem h', mul_zero]
  calc
    J r = exp (offset r) * ∫ t : ℝ, f (s * r + r⁻¹ * t) := by
      rw [J, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ hf)
    _ = _ := by
      congr 1
      rw [Measure.integral_comp_inv_mul_left (fun t : ℝ => f (s * r + t)) r,
        integral_add_left_eq_self, abs_of_pos hr]
      change r • (∫ t : ℝ, (Ioi (0 : ℝ)).indicator (shifted r) t) = _
      rw [integral_indicator measurableSet_Ioi]
      exact Complex.real_smul

private theorem oscillation_exact {r : ℝ} (hr : 0 < r) :
    ((r * Real.exp (decay r) : ℝ) : ℂ) * (∫ x : ℝ, kernel (4 * r ^ 3) x) =
      exp (angle r) * J r + conj (exp (angle r) * J r) := by
  have heq : exp (angle r) * J r = ((r * Real.exp (decay r) : ℝ) : ℂ) * halfIntegral r := by
    rw [J_exact hr, ← mul_assoc, ← Complex.exp_add]
    have hcancel : angle r + offset r = (decay r : ℂ) := by unfold offset; ring
    rw [hcancel, ← Complex.ofReal_exp]
    push_cast
    ring
  rw [shift_and_split hr, heq, mul_add, map_mul, Complex.conj_ofReal]

private theorem oscillation_error :
    Tendsto (fun r : ℝ => exp (angle r) * (J r - gauss) + conj (exp (angle r) * (J r - gauss)))
      atTop (𝓝 (0 : ℂ)) := by
  have hz : Tendsto (fun r : ℝ => J r - gauss) atTop (𝓝 (0 : ℂ)) := by
    simpa using J_limit.sub_const gauss
  have hnorm (r : ℝ) : ‖exp (angle r)‖ = 1 := by
    unfold angle
    rw [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
    simp
  have hnormlim : Tendsto (fun r : ℝ => ‖J r - gauss‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hz.norm
  have hs : Tendsto (fun r : ℝ => exp (angle r) * (J r - gauss)) atTop (𝓝 (0 : ℂ)) := by
    refine squeeze_zero_norm (fun r => ?_) hnormlim
    rw [norm_mul, hnorm, one_mul]
  have hc := Complex.continuous_conj.continuousAt.tendsto.comp hs
  simpa only [Function.comp_apply, map_zero, add_zero] using hs.add hc

end OMA.S_mo_366816

open OMA.S_mo_366816 Complex Filter MeasureTheory in
open scoped Topology ComplexConjugate in
theorem OMA.solution : type_of% @OMA.S_mo_366816.main := by
  apply oscillation_error.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  change _ = ((r * Real.exp (decay r) : ℝ) : ℂ) * (∫ x : ℝ, kernel (4 * r ^ 3) x) -
    ((2 * (exp (angle r) * gauss).re : ℝ) : ℂ)
  rw [oscillation_exact hr, ← Complex.add_conj]
  simp only [map_sub, mul_sub]
  ring
