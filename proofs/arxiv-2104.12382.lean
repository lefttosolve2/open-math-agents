import OMAStatements.S_arxiv_2104_12382

open scoped Topology
open Set Filter OMA.S_arxiv_2104_12382

noncomputable section

private def curve (t : ℝ) : Point := ![t, t ^ 2, t ^ 2]

private def halfLength (t : ℝ) : ℝ := Real.sqrt ((1 + 8 * t ^ 2) / (1 + 4 * t ^ 2))

private def axisY (c : ℝ) : Point := ![0, c, 0]
private def axisZ (c : ℝ) : Point := ![0, 0, c]

private def ribbonY (t : ℝ) : Point := axisY (halfLength t)
private def ribbonZ (t : ℝ) : Point := axisZ (halfLength t)

private theorem halfLength_pos (t : ℝ) : 0 < halfLength t :=
  Real.sqrt_pos.2 (div_pos (by positivity) (by positivity))

private theorem halfLength_sq (t : ℝ) :
    halfLength t ^ 2 = (1 + 8 * t ^ 2) / (1 + 4 * t ^ 2) :=
  Real.sq_sqrt (by positivity)

private theorem halfLength_smooth : ContDiff ℝ ⊤ halfLength := by
  unfold halfLength
  apply ContDiff.sqrt
  · apply ContDiff.div (by fun_prop) (by fun_prop)
    intro t
    positivity
  · intro t
    positivity

private theorem curve_smooth : ContDiff ℝ ⊤ curve := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ⊤ (fun t : ℝ => t)
    fun_prop
  · change ContDiff ℝ ⊤ (fun t : ℝ => t ^ 2)
    fun_prop
  · change ContDiff ℝ ⊤ (fun t : ℝ => t ^ 2)
    fun_prop

private theorem curve_deriv (t : ℝ) : deriv curve t = ![1, 2 * t, 2 * t] := by
  apply HasDerivAt.deriv
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hasDerivAt_id t
  · change HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t
    simpa using hasDerivAt_pow 2 t
  · change HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t
    simpa using hasDerivAt_pow 2 t

private theorem ribbonY_smooth : ContDiff ℝ ⊤ ribbonY := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_const
  · exact halfLength_smooth
  · exact contDiff_const

private theorem ribbonZ_smooth : ContDiff ℝ ⊤ ribbonZ := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · exact halfLength_smooth

private theorem ribbonY_deriv (t : ℝ) : deriv ribbonY t = axisY (deriv halfLength t) := by
  apply HasDerivAt.deriv
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hasDerivAt_const t 0
  · exact (halfLength_smooth.differentiable (by simp) t).hasDerivAt
  · exact hasDerivAt_const t 0

private theorem ribbonZ_deriv (t : ℝ) : deriv ribbonZ t = axisZ (deriv halfLength t) := by
  apply HasDerivAt.deriv
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hasDerivAt_const t 0
  · exact hasDerivAt_const t 0
  · exact (halfLength_smooth.differentiable (by simp) t).hasDerivAt

private theorem curve_speed_sq (t : ℝ) : dot (deriv curve t) (deriv curve t) = 1 + 8 * t ^ 2 := by
  rw [curve_deriv]
  simp [dot, Fin.sum_univ_three]
  ring

private theorem width_Y (t : ℝ) : spanSq (deriv curve t) (ribbonY t) = 1 := by
  unfold spanSq
  rw [curve_speed_sq, curve_deriv]
  simp [dot, Fin.sum_univ_three, ribbonY, axisY]
  have hprod : halfLength t * halfLength t = (1 + 8 * t ^ 2) / (1 + 4 * t ^ 2) := by
    simpa only [pow_two] using halfLength_sq t
  simp only [mul_pow, halfLength_sq, hprod]
  have hp : 1 + 8 * t ^ 2 ≠ 0 := by positivity
  have hq : 1 + 4 * t ^ 2 ≠ 0 := by positivity
  field_simp
  ring

private theorem width_Z (t : ℝ) : spanSq (deriv curve t) (ribbonZ t) = 1 := by
  unfold spanSq
  rw [curve_speed_sq, curve_deriv]
  simp [dot, Fin.sum_univ_three, ribbonZ, axisZ]
  have hprod : halfLength t * halfLength t = (1 + 8 * t ^ 2) / (1 + 4 * t ^ 2) := by
    simpa only [pow_two] using halfLength_sq t
  simp only [mul_pow, halfLength_sq, hprod]
  have hp : 1 + 8 * t ^ 2 ≠ 0 := by positivity
  have hq : 1 + 4 * t ^ 2 ≠ 0 := by positivity
  field_simp
  ring

private theorem twice_in_open {J : Set ℝ} (hJ : IsOpen J) (hJn : J.Nonempty) :
    ∃ a ∈ J, ∃ b ∈ J, a ≠ b := by
  obtain ⟨a, ha⟩ := hJn
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hJ a ha
  refine ⟨a, ha, a + ε / 2, hb ?_, by linarith⟩
  rw [Metric.mem_ball, Real.dist_eq, show a + ε / 2 - a = ε / 2 by ring,
    abs_of_pos (by positivity)]
  linarith

private theorem quadratic_constant {J : Set ℝ} (hJ : IsOpen J)
    (hJn : J.Nonempty) (a b c : ℝ) (h : ∀ t ∈ J, a * t + b * t ^ 2 = c) :
    a = 0 ∧ b = 0 := by
  have hlinear (t : ℝ) (ht : t ∈ J) : a + b * (2 * t) = 0 := by
    have hd : HasDerivAt (fun x : ℝ => a * x + b * x ^ 2) (a + b * (2 * t)) t := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact (hasDerivAt_const_mul a).add (hp.const_mul b)
    have he : (fun x : ℝ => a * x + b * x ^ 2) =ᶠ[𝓝 t] fun _ => c :=
      Filter.Eventually.mono (hJ.mem_nhds ht) h
    exact (hd.congr_of_eventuallyEq he.symm).deriv.symm.trans (deriv_const t c)
  obtain ⟨x, hx, y, hy, hxy⟩ := twice_in_open hJ hJn
  have hprod : b * (x - y) = 0 := by linarith [hlinear x hx, hlinear y hy]
  have hb := (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hxy)
  exact ⟨by simpa [hb] using hlinear x hx, hb⟩

private theorem planar_Y {J K : Set ℝ} (hJ : IsOpen J) (hJn : J.Nonempty)
    (hK : IsOpen K) (hKn : K.Nonempty) (n : Point) (c : ℝ)
    (h : ∀ t ∈ J, ∀ s ∈ K, dot n (parametrization curve ribbonY (t, s)) = c) : n = 0 := by
  have hcoord (t s : ℝ) :
      dot n (parametrization curve ribbonY (t, s)) =
        n 0 * t + n 1 * (t ^ 2 + s * halfLength t) + n 2 * t ^ 2 := by
    simp [dot, Fin.sum_univ_three, parametrization, curve, ribbonY, axisY]
  obtain ⟨s, hs, s', hs', hss⟩ := twice_in_open hK hKn
  obtain ⟨t, ht⟩ := hJn
  have hn₁ : n 1 = 0 := by
    have hp : n 1 * ((s - s') * halfLength t) = 0 := by
      linarith only [(hcoord t s).symm.trans (h t ht s hs),
        (hcoord t s').symm.trans (h t ht s' hs')]
    exact (mul_eq_zero.mp hp).resolve_right
      (mul_ne_zero (sub_ne_zero.mpr hss) (halfLength_pos t).ne')
  have hpoly : ∀ t ∈ J, n 0 * t + n 2 * t ^ 2 = c := by
    intro x hx
    simpa [hcoord, hn₁] using h x hx s hs
  obtain ⟨hn₀, hn₂⟩ := quadratic_constant hJ ⟨t, ht⟩ _ _ c hpoly
  funext i
  fin_cases i <;> assumption

private theorem planar_Z {J K : Set ℝ} (hJ : IsOpen J) (hJn : J.Nonempty)
    (hK : IsOpen K) (hKn : K.Nonempty) (n : Point) (c : ℝ)
    (h : ∀ t ∈ J, ∀ s ∈ K, dot n (parametrization curve ribbonZ (t, s)) = c) : n = 0 := by
  have hcoord (t s : ℝ) :
      dot n (parametrization curve ribbonZ (t, s)) =
        n 0 * t + n 1 * t ^ 2 + n 2 * (t ^ 2 + s * halfLength t) := by
    simp [dot, Fin.sum_univ_three, parametrization, curve, ribbonZ, axisZ]
  obtain ⟨s, hs, s', hs', hss⟩ := twice_in_open hK hKn
  obtain ⟨t, ht⟩ := hJn
  have hn₂ : n 2 = 0 := by
    have hp : n 2 * ((s - s') * halfLength t) = 0 := by
      linarith only [(hcoord t s).symm.trans (h t ht s hs),
        (hcoord t s').symm.trans (h t ht s' hs')]
    exact (mul_eq_zero.mp hp).resolve_right
      (mul_ne_zero (sub_ne_zero.mpr hss) (halfLength_pos t).ne')
  have hpoly : ∀ t ∈ J, n 0 * t + n 1 * t ^ 2 = c := by
    intro x hx
    simpa [hcoord, hn₂] using h x hx s hs
  obtain ⟨hn₀, hn₁⟩ := quadratic_constant hJ ⟨t, ht⟩ _ _ c hpoly
  funext i
  fin_cases i <;> assumption

private theorem compact_surface (r : ℝ → Point) (h : Continuous r) :
    IsCompact (surface 1 curve r) := by
  apply (isCompact_Icc.prod isCompact_Icc).image
  unfold parametrization
  exact (curve_smooth.continuous.comp continuous_fst).add (continuous_snd.smul (h.comp continuous_fst))

private theorem valid_Y : IsRibbon 1 1 curve ribbonY where
  smooth := ribbonY_smooth
  embedded := by
    rintro ⟨t, s⟩ _ ⟨u, v⟩ _ he
    have htu : t = u := by
      simpa [parametrization, curve, ribbonY, axisY] using congrFun he 0
    subst u
    have hv : t ^ 2 + s * halfLength t = t ^ 2 + v * halfLength t := by
      simpa [parametrization, curve, ribbonY, axisY] using congrFun he 1
    have hsv : s = v := (mul_right_cancel₀ (halfLength_pos t).ne')
      (add_left_cancel hv)
    rw [hsv]
  compact := compact_surface _ ribbonY_smooth.continuous
  regular := by
    rintro t _ s _ ⟨a, ha⟩
    rw [curve_deriv, ribbonY_deriv] at ha
    simpa [ribbonY, axisY] using congrFun ha 0
  transverse := by intro t _; rw [width_Y]; norm_num
  constantWidth := by intro t _; simp [width_Y]
  flat := by
    intro t _
    rw [curve_deriv, ribbonY_deriv]
    simp [triple, ribbonY, axisY]
  nonplanar := by intro J K hJ hJn _ hK hKn _ n c h; exact planar_Y hJ hJn hK hKn n c h

private theorem valid_Z : IsRibbon 1 1 curve ribbonZ where
  smooth := ribbonZ_smooth
  embedded := by
    rintro ⟨t, s⟩ _ ⟨u, v⟩ _ he
    have htu : t = u := by
      simpa [parametrization, curve, ribbonZ, axisZ] using congrFun he 0
    subst u
    have hv : t ^ 2 + s * halfLength t = t ^ 2 + v * halfLength t := by
      simpa [parametrization, curve, ribbonZ, axisZ] using congrFun he 2
    have hsv : s = v := (mul_right_cancel₀ (halfLength_pos t).ne')
      (add_left_cancel hv)
    rw [hsv]
  compact := compact_surface _ ribbonZ_smooth.continuous
  regular := by
    rintro t _ s _ ⟨a, ha⟩
    rw [curve_deriv, ribbonZ_deriv] at ha
    simpa [ribbonZ, axisZ] using congrFun ha 0
  transverse := by intro t _; rw [width_Z]; norm_num
  constantWidth := by intro t _; simp [width_Z]
  flat := by
    intro t _
    rw [curve_deriv, ribbonZ_deriv]
    simp [triple, ribbonZ, axisZ]
  nonplanar := by intro J K hJ hJn _ hK hKn _ n c h; exact planar_Z hJ hJn hK hKn n c h

private def angle (t : ℝ) : ℝ := Real.arccos (2 * t / Real.sqrt (1 + 8 * t ^ 2))

private theorem rulingAngle_Y (t : ℝ) : rulingAngle (deriv curve t) (ribbonY t) = angle t := by
  unfold angle rulingAngle
  rw [curve_speed_sq, curve_deriv]
  simp [dot, Fin.sum_univ_three, ribbonY, axisY]
  rw [← pow_two, Real.sqrt_sq_eq_abs, abs_of_pos (halfLength_pos t)]
  have h : Real.sqrt (1 + 8 * t ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  congr 1
  field_simp [(halfLength_pos t).ne']

private theorem rulingAngle_Z (t : ℝ) : rulingAngle (deriv curve t) (ribbonZ t) = angle t := by
  rw [← rulingAngle_Y]
  unfold rulingAngle
  rw [curve_speed_sq, curve_deriv]
  simp [dot, Fin.sum_univ_three, ribbonY, axisY, ribbonZ, axisZ]

private theorem angle_range (t : ℝ) : angle t ∈ Ioo 0 Real.pi := by
  have hp : 0 < Real.sqrt (1 + 8 * t ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hsq : (Real.sqrt (1 + 8 * t ^ 2)) ^ 2 = 1 + 8 * t ^ 2 :=
    Real.sq_sqrt (by positivity)
  have h₁ : 2 * t < Real.sqrt (1 + 8 * t ^ 2) := by
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ 2 * t + Real.sqrt (1 + 8 * t ^ 2) by linarith),
      sq_nonneg t]
  have h₂ : -Real.sqrt (1 + 8 * t ^ 2) < 2 * t := by
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ -(2 * t) + Real.sqrt (1 + 8 * t ^ 2) by linarith),
      sq_nonneg t]
  refine ⟨Real.arccos_pos.mpr ((div_lt_one hp).mpr h₁), Real.arccos_lt_pi.mpr ?_⟩
  apply (lt_div_iff₀ hp).mpr
  simpa using h₂

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2104_12382.main) := by
  intro h
  have hd : Determination := h
  have hregular (t : ℝ) : deriv curve t ≠ 0 := by
    intro ht
    rw [curve_deriv] at ht
    have hk := congrFun ht 0
    norm_num at hk
  have heq := hd 1 1 (by norm_num) (by norm_num) curve angle curve_smooth
    (fun t _ => hregular t) (fun t _ => angle_range t) ribbonY ribbonZ valid_Y valid_Z
    (fun t _ => rulingAngle_Y t) (fun t _ => rulingAngle_Z t)
  have hmem : parametrization curve ribbonY (0, 1) ∈ surface 1 curve ribbonY :=
    ⟨(0, 1), by simp [strip], rfl⟩
  rw [heq] at hmem
  obtain ⟨⟨t, s⟩, _, he⟩ := hmem
  have ht : t = 0 := by
    simpa [parametrization, curve, ribbonY, axisY, ribbonZ, axisZ] using congrFun he 0
  subst t
  have hc := congrFun he 1
  norm_num [parametrization, curve, ribbonY, axisY, ribbonZ, axisZ, halfLength] at hc
