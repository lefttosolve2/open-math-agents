import OMAStatements.S_mo_200790
import Mathlib

-- Problem: mo-200790
-- Upstream: https://mathoverflow.net/questions/200790
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Set MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace
noncomputable section


namespace OMA.Aux_mo_200790

open OMA.S_mo_200790

private theorem mem_disk {z : ℂ} : z ∈ disk ↔ ‖z‖ < 1 := by
  simp [disk, Metric.mem_ball, dist_zero_right]

private theorem disk_norm (z : Disk) : ‖(z : ℂ)‖ < 1 :=
  mem_disk.mp z.property

private noncomputable def center : Disk := ⟨0, mem_disk.mpr (by simp)⟩

private noncomputable def gap (z : ℂ) : ℝ := 1 - ‖z‖ ^ 2
private noncomputable def phase (z : ℂ) : ℝ := (gap z)⁻¹
private noncomputable def height (z : ℂ) : ℝ := phase z + Real.sin (phase z)
private noncomputable def speed (z : ℂ) : ℝ :=
  gap z + (1 + Real.cos (phase z)) * (2 / gap z ^ 2)

private theorem gap_pos {z : ℂ} (hz : z ∈ disk) : 0 < gap z := by
  have hn := mem_disk.mp hz
  have := norm_nonneg z
  dsimp [gap]
  nlinarith [mul_pos (sub_pos.mpr hn) (show 0 < 1 + ‖z‖ by positivity)]

private theorem gap_smooth {n : WithTop ℕ∞} : ContDiff ℝ n gap :=
  contDiff_const.sub (contDiff_norm_sq ℝ)

private theorem phase_smooth {n : WithTop ℕ∞} : ContDiffOn ℝ n phase disk :=
  gap_smooth.contDiffOn.inv (fun _ hz => (gap_pos hz).ne')

private theorem height_smooth {n : WithTop ℕ∞} : ContDiffOn ℝ n height disk :=
  phase_smooth.add (Real.contDiff_sin.comp_contDiffOn phase_smooth)

private theorem speed_smooth {n : WithTop ℕ∞} : ContDiffOn ℝ n speed disk :=
  gap_smooth.contDiffOn.add ((contDiffOn_const.add
    (Real.contDiff_cos.comp_contDiffOn phase_smooth)).mul
    (contDiffOn_const.div (gap_smooth.contDiffOn.pow 2)
      (fun _ hz => pow_ne_zero _ (gap_pos hz).ne')))

private theorem coeff_nonneg (z : ℂ) : 0 ≤ 1 + Real.cos (phase z) := by
  linarith [Real.neg_one_le_cos (phase z)]

private theorem speed_pos {z : ℂ} (hz : z ∈ disk) : 0 < speed z := by
  unfold speed
  exact add_pos_of_pos_of_nonneg (gap_pos hz)
    (mul_nonneg (coeff_nonneg z) (by positivity))

private noncomputable def straight (x y : Disk) : SmoothPath x y where
  curve t := (1 - t) • (x : ℂ) + t • (y : ℂ)
  smooth := (((contDiff_const.sub contDiff_id).smul contDiff_const).add
    (contDiff_id.smul contDiff_const)).contDiffOn
  inside := by
    intro t ht
    exact (convex_ball (0 : ℂ) (1 : ℝ)) x.property y.property
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  start := by simp
  finish := by simp

private theorem length_eq {x y : Disk} (c : SmoothPath x y) :
    pathLength speed c = ∫ t in (0 : ℝ)..1, speed (c.curve t) *
      ‖derivWithin c.curve (Icc 0 1) t‖ := by
  unfold pathLength
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  simp only [tensor, real_inner_self_eq_norm_sq, ← mul_pow]
  exact Real.sqrt_sq (mul_nonneg (speed_pos (c.inside ht)).le (norm_nonneg _))

private theorem gdist_finite (x y : Disk) : gdist speed x y < ⊤ :=
  (iInf_le _ (straight x y)).trans_lt ENNReal.ofReal_lt_top

private theorem speed_integrable {x y : Disk} (c : SmoothPath x y) :
    IntervalIntegrable (fun t => speed (c.curve t) *
      ‖derivWithin c.curve (Icc 0 1) t‖) volume 0 1 :=
  ((speed_smooth (n := 0)).continuousOn.comp c.smooth.continuousOn c.inside
    |>.mul ((c.smooth.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).norm)
    ).intervalIntegrable_of_Icc zero_le_one

private theorem height_deriv_bound {x y : Disk} (c : SmoothPath x y)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin (height ∘ c.curve) (Icc 0 1) t ≤
      speed (c.curve t) * ‖derivWithin c.curve (Icc 0 1) t‖ := by
  let z := c.curve t
  let v := derivWithin c.curve (Icc 0 1) t
  have hu := uniqueDiffOn_Icc (show (0 : ℝ) < 1 by exact zero_lt_one) t ht
  have hc : HasDerivWithinAt c.curve v (Icc 0 1) t :=
    ((c.smooth.differentiableOn one_ne_zero) t ht).hasDerivWithinAt
  have hg : HasDerivWithinAt (gap ∘ c.curve) (0 - 2 * ⟪z, v⟫_ℝ) (Icc 0 1) t :=
    (hasDerivWithinAt_const t _ (1 : ℝ)).sub hc.norm_sq
  have hp : HasDerivWithinAt (phase ∘ c.curve)
      (-(0 - 2 * ⟪z, v⟫_ℝ) / gap z ^ 2) (Icc 0 1) t :=
    hg.inv ((gap_pos (c.inside ht)).ne')
  have hh := hp.add (Real.hasDerivAt_sin (phase z) |>.comp_hasDerivWithinAt t hp)
  have hhd := hh.derivWithin hu
  change derivWithin (height ∘ c.curve) (Icc 0 1) t = _ at hhd
  rw [hhd]
  change -(0 - 2 * ⟪z, v⟫_ℝ) / gap z ^ 2 +
    Real.cos (phase z) * (-(0 - 2 * ⟪z, v⟫_ℝ) / gap z ^ 2) ≤ speed z * ‖v‖
  have hz : z ∈ disk := c.inside ht
  have hi : ⟪z, v⟫_ℝ ≤ ‖v‖ :=
    (real_inner_le_norm z v).trans (mul_le_of_le_one_left (norm_nonneg _) (mem_disk.mp hz).le)
  calc
    _ = ((1 + Real.cos (phase z)) * (2 / gap z ^ 2)) * ⟪z, v⟫_ℝ := by ring
    _ ≤ ((1 + Real.cos (phase z)) * (2 / gap z ^ 2)) * ‖v‖ :=
      mul_le_mul_of_nonneg_left hi (mul_nonneg (coeff_nonneg z) (by positivity))
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      unfold speed
      exact le_add_of_nonneg_left (gap_pos hz).le) (norm_nonneg _)

private theorem height_le_dist (x y : Disk) :
    height y - height x ≤ (gdist speed x y).toReal := by
  apply (ENNReal.ofReal_le_iff_le_toReal (gdist_finite x y).ne).mp
  apply le_iInf
  intro c
  apply ENNReal.ofReal_le_ofReal
  have hh : ContDiffOn ℝ 1 (height ∘ c.curve) (Icc 0 1) :=
    height_smooth.comp c.smooth c.inside
  rw [length_eq, ← show (height ∘ c.curve) 1 - (height ∘ c.curve) 0 =
      height y - height x by simp only [Function.comp_apply, c.start, c.finish],
    ← intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc hh zero_le_one]
  exact intervalIntegral.integral_mono_on zero_le_one
    (ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      (hh.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl))
    (speed_integrable c) (fun _ ht => height_deriv_bound c ht)

private noncomputable def turn (x y : Disk) (t : ℝ) : ℝ :=
  Complex.arg x + t * (Complex.arg y - Complex.arg x)

private noncomputable def arc {x y : Disk} {r : ℝ} (hr : 0 ≤ r)
    (hx : ‖(x : ℂ)‖ = r) (hy : ‖(y : ℂ)‖ = r) : SmoothPath x y where
  curve := circleMap 0 r ∘ turn x y
  smooth := (contDiff_circleMap 0 r |>.comp (show ContDiff ℝ 1 (turn x y) by
    unfold turn
    fun_prop)).contDiffOn
  inside := by
    intro t _
    apply mem_disk.mpr
    rw [Function.comp_apply, norm_circleMap_zero, abs_of_nonneg hr, ← hx]
    exact disk_norm x
  start := by
    simp only [Function.comp_apply, turn, zero_mul, add_zero, circleMap, zero_add]
    rw [← hx]
    exact Complex.norm_mul_exp_arg_mul_I x
  finish := by
    simp only [Function.comp_apply, turn, one_mul, circleMap, zero_add]
    rw [show (x : ℂ).arg + ((y : ℂ).arg - (x : ℂ).arg) = (y : ℂ).arg by ring, ← hy]
    exact Complex.norm_mul_exp_arg_mul_I y

private theorem turn_bound (x y : Disk) :
    |Complex.arg y - Complex.arg x| ≤ 2 * Real.pi := by
  have hx := abs_le.mp (Complex.abs_arg_le_pi x)
  have hy := abs_le.mp (Complex.abs_arg_le_pi y)
  exact abs_le.mpr ⟨by linarith [hy.1, hx.2], by linarith [hy.2, hx.1]⟩

private theorem cheap_circle {x y : Disk} {r T : ℝ} (hr : 0 ≤ r) (hT : 0 < T)
    (hx : ‖(x : ℂ)‖ = r) (hy : ‖(y : ℂ)‖ = r)
    (hgap : 1 - r ^ 2 = T⁻¹) (hcos : Real.cos T = -1) :
    (gdist speed x y).toReal ≤ T⁻¹ * (2 * Real.pi) := by
  let c := arc hr hx hy
  have hlen : pathLength speed c ≤ T⁻¹ * (2 * Real.pi) := by
    rw [length_eq]
    calc
      _ ≤ ∫ _ in (0 : ℝ)..1, T⁻¹ * (2 * Real.pi) := by
        apply intervalIntegral.integral_mono_on zero_le_one (speed_integrable c)
          intervalIntegrable_const
        intro t ht
        have hn : ‖c.curve t‖ = r := by
          change ‖circleMap 0 r (turn x y t)‖ = r
          rw [norm_circleMap_zero, abs_of_nonneg hr]
        have hw : speed (c.curve t) = T⁻¹ := by
          have hg : gap (c.curve t) = T⁻¹ := by simp only [gap, hn, hgap]
          simp [speed, phase, hg, hcos]
        have ht' : HasDerivAt (turn x y) (Complex.arg y - Complex.arg x) t := by
          have h := ((hasDerivAt_id t).mul_const (Complex.arg y - Complex.arg x)).const_add
            (Complex.arg x)
          rw [one_mul] at h
          exact h
        have hd := (hasDerivAt_circleMap 0 r (turn x y t)).scomp t ht'
        have hd' := hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
        change derivWithin c.curve (Icc 0 1) t = _ at hd'
        rw [hw, hd']
        simp only [norm_smul, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
          norm_circleMap_zero, abs_of_nonneg hr]
        have hr1 : r ≤ 1 := hx.symm.trans_le (disk_norm x).le
        exact mul_le_mul_of_nonneg_left
          ((mul_le_of_le_one_right (abs_nonneg _) hr1).trans (turn_bound x y)) (by positivity)
      _ = _ := by simp [intervalIntegral.integral_const]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((iInf_le _ c).trans (ENNReal.ofReal_le_ofReal hlen))

private theorem disk_image_bound (e : Disk ≃ₜ Disk) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr₁ : r < 1) :
    ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ z : Disk, ‖(z : ℂ)‖ ≤ r → ‖(e z : ℂ)‖ ≤ b := by
  let s : Set Disk := {z | ‖(z : ℂ)‖ ≤ r}
  have hs : IsCompact s := by
    have himage : (Subtype.val : Disk → ℂ) '' s = Metric.closedBall 0 r := by
      ext z
      simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro hz
        exact ⟨⟨z, mem_disk.mpr (hz.trans_lt hr₁)⟩, hz, rfl⟩
    exact Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (himage ▸ isCompact_closedBall _ _)
  have hne : s.Nonempty := ⟨center, by simpa [s, center]⟩
  have he : Continuous (fun z : Disk => ‖(e z : ℂ)‖) :=
    (continuous_subtype_val.comp e.continuous).norm
  obtain ⟨z, _, hz⟩ := hs.exists_isMaxOn hne he.continuousOn
  exact ⟨_, norm_nonneg _, disk_norm (e z), fun w hw => hz hw⟩

private theorem cross_ray (e : Disk ≃ₜ Disk) {a r : ℝ} (ha : |a| < 1)
    (hstart : ‖(e.symm center : ℂ)‖ ≤ r)
    (hend : r ≤ ‖(e.symm ⟨(a : ℂ), mem_disk.mpr (by simpa using ha)⟩ : ℂ)‖) :
    ∃ x : Disk, ‖(x : ℂ)‖ = r ∧ ∃ t : unitInterval, (e x : ℂ) = ((t : ℝ) * a : ℝ) := by
  let ray (t : unitInterval) : Disk :=
    ⟨((t : ℝ) * a : ℝ), mem_disk.mpr (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg t.property.1]
      exact (mul_le_of_le_one_left (abs_nonneg a) t.property.2).trans_lt ha)⟩
  have hray : Continuous ray := by
    apply Continuous.subtype_mk
    fun_prop
  have hf : Continuous (fun t => ‖(e.symm (ray t) : ℂ)‖) :=
    (continuous_subtype_val.comp (e.symm.continuous.comp hray)).norm
  have h₀ : ray 0 = center := by
    apply Subtype.ext
    simp [ray, center]
  have h₁ : ray 1 = ⟨(a : ℂ), mem_disk.mpr (by simpa using ha)⟩ := by
    apply Subtype.ext
    simp [ray]
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1 hf
    (show r ∈ Icc ‖(e.symm (ray 0) : ℂ)‖ ‖(e.symm (ray 1) : ℂ)‖ from
      ⟨h₀.symm ▸ hstart, h₁.symm ▸ hend⟩)
  exact ⟨e.symm (ray t), ht, t, by simp [ray]⟩

private theorem separated_circle (e : Disk ≃ₜ Disk) :
    ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ r : ℝ, b < r → r < 1 →
      ∃ x y : Disk, ‖(x : ℂ)‖ = r ∧ ‖(y : ℂ)‖ = r ∧ 1 ≤ dist (e x) (e y) := by
  obtain ⟨b, hb₀, hb₁, hb⟩ := disk_image_bound e.symm (r := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨b, hb₀, hb₁, fun r hbr hr => ?_⟩
  obtain ⟨d, hd₀, hd₁, hd⟩ := disk_image_bound e (hb₀.trans hbr.le) hr
  let a := (d + 1) / 2
  have ha₀ : 0 < a := by dsimp [a]; linarith
  have had : d < a := by dsimp [a]; linarith
  have ha : |a| < 1 := by rw [abs_of_pos ha₀]; dsimp [a]; linarith
  have hstart : ‖(e.symm center : ℂ)‖ ≤ r :=
    (hb center (by norm_num [center])).trans hbr.le
  have hend (j : ℝ) (hj : |j| = a) :
      r ≤ ‖(e.symm ⟨(j : ℂ), mem_disk.mpr (by
        simpa [Complex.norm_real, Real.norm_eq_abs, hj, abs_of_pos ha₀] using ha)⟩ : ℂ)‖ := by
    let jD : Disk := ⟨(j : ℂ), mem_disk.mpr (by
      simpa [Complex.norm_real, Real.norm_eq_abs, hj, abs_of_pos ha₀] using ha)⟩
    change r ≤ ‖(e.symm jD : ℂ)‖
    by_contra! h
    have hjd := hd (e.symm jD) h.le
    rw [e.apply_symm_apply] at hjd
    exact (not_le_of_gt had) (by simpa [jD, Complex.norm_real, Real.norm_eq_abs, hj] using hjd)
  obtain ⟨x, hx, t, ht⟩ := cross_ray e ha hstart (hend a (abs_of_pos ha₀))
  obtain ⟨y, hy, u, hu⟩ := cross_ray e (a := -a) (by simpa using ha) hstart
    (hend (-a) (by simp [abs_of_pos ha₀]))
  have hout (z : Disk) (hz : ‖(z : ℂ)‖ = r) : 1 / 2 < ‖(e z : ℂ)‖ := by
    by_contra! h
    have H := hb (e z) h
    rw [e.symm_apply_apply, hz] at H
    exact (not_le_of_gt hbr) H
  refine ⟨x, y, hx, hy, ?_⟩
  have ht₀ : 0 ≤ (t : ℝ) * a := mul_nonneg t.property.1 ha₀.le
  have hu₀ : (u : ℝ) * (-a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos u.property.1 (by linarith)
  have Hx := hout x hx
  have Hy := hout y hy
  rw [ht, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht₀] at Hx
  rw [hu, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hu₀] at Hy
  change 1 ≤ dist (e x : ℂ) (e y : ℂ)
  rw [dist_eq_norm, ht, hu, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (hu₀.trans ht₀))]
  linarith

private theorem odd_phase_above (M : ℝ) :
    ∃ T : ℝ, M < T ∧ Real.cos T = -1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (M / (2 * Real.pi))
  refine ⟨n * (2 * Real.pi) + Real.pi, ?_, Real.cos_nat_mul_two_pi_add_pi n⟩
  have h := (div_lt_iff₀ Real.two_pi_pos).mp hn
  linarith [Real.pi_pos]

private theorem disk_dist_le_two (x y : Disk) : dist x y ≤ 2 := by
  change dist (x : ℂ) (y : ℂ) ≤ 2
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith [disk_norm x, disk_norm y])

private theorem both_fail (e : Disk ≃ₜ Disk) (C p : ℝ) (hC : 0 < C) (hp : 0 < p) :
    (∃ x y : Disk, (gdist speed x y).toReal < C * dist (e x) (e y) ^ p) ∧
    (∃ x y : Disk, C * dist (e x) (e y) ^ p < (gdist speed x y).toReal) := by
  obtain ⟨b, hb₀, hb₁, hb⟩ := separated_circle e
  let M := max 1 (max (1 - b ^ 2)⁻¹ (max ((2 * Real.pi) / C) (C * (2 : ℝ) ^ p + 3)))
  obtain ⟨T, hMT, hcos⟩ := odd_phase_above M
  have hT1 : 1 < T := (le_max_left _ _ : 1 ≤ M).trans_lt hMT
  have hT : 0 < T := zero_lt_one.trans hT1
  have hbpos : 0 < 1 - b ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hb₁) (show 0 < 1 + b by linarith)]
  have hbT : (1 - b ^ 2)⁻¹ < T :=
    ((le_max_left _ _).trans (le_max_right _ _) : (1 - b ^ 2)⁻¹ ≤ M).trans_lt hMT
  have hcT : (2 * Real.pi) / C < T :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _) :
      (2 * Real.pi) / C ≤ M).trans_lt hMT
  have hlarge : C * (2 : ℝ) ^ p + 3 < T :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _) :
      C * (2 : ℝ) ^ p + 3 ≤ M).trans_lt hMT
  let r := Real.sqrt (1 - T⁻¹)
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  have hrsq : r ^ 2 = 1 - T⁻¹ :=
    Real.sq_sqrt (sub_nonneg.mpr (inv_le_one_of_one_le₀ hT1.le))
  have hrT : 1 - r ^ 2 = T⁻¹ := by linarith
  have hbr : b < r := by
    have hi : T⁻¹ < 1 - b ^ 2 := (inv_lt_comm₀ hT hbpos).mpr hbT
    by_contra! h
    have := pow_le_pow_left₀ hr₀ h 2
    linarith
  have hr₁ : r < 1 := by
    by_contra! h
    have hsq : 1 ≤ r ^ 2 := calc
      (1 : ℝ) = 1 ^ 2 := by norm_num
      _ ≤ r ^ 2 := pow_le_pow_left₀ zero_le_one h 2
    linarith [inv_pos.mpr hT]
  obtain ⟨x, y, hx, hy, hxy⟩ := hb r hbr hr₁
  constructor
  · refine ⟨x, y, (cheap_circle hr₀ hT hx hy hrT hcos).trans_lt ?_⟩
    have hsmall : T⁻¹ * (2 * Real.pi) < C := by
      rw [mul_comm, ← div_eq_mul_inv]
      exact (div_lt_iff₀ hT).mpr (by
        simpa [mul_comm] using (div_lt_iff₀ hC).mp hcT)
    exact hsmall.trans_le (le_mul_of_one_le_right hC.le (Real.one_le_rpow hxy hp.le))
  · refine ⟨center, x, ?_⟩
    have hphase : phase x = T := by simp [phase, gap, hx, hrT]
    have hcenter : height center = 1 + Real.sin 1 := by simp [height, phase, gap, center]
    calc
      _ ≤ C * (2 : ℝ) ^ p := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg (disk_dist_le_two _ _) hp.le) hC.le
      _ < height x - height center := by
        rw [hcenter]
        unfold height
        rw [hphase]
        linarith [Real.neg_one_le_sin T, Real.sin_le_one 1]
      _ ≤ _ := height_le_dist center x

end OMA.Aux_mo_200790

open OMA.S_mo_200790 OMA.Aux_mo_200790 in
theorem OMA.solution : type_of% @OMA.S_mo_200790.main := by
  have : ContractibleSpace Disk := Metric.contractibleSpace_ball zero_lt_one
  refine ⟨inferInstance, speed, speed_smooth, fun _ hz => speed_pos hz, ?_,
    fun _ _ c => length_eq c, gdist_finite, both_fail⟩
  refine ⟨fun z => Real.log (speed z), speed_smooth.log (fun _ hz => (speed_pos hz).ne'), ?_⟩
  intro z hz v₁ v₂
  rw [tensor, two_mul, Real.exp_add, Real.exp_log (speed_pos hz), sq]
