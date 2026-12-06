import OMAStatements.S_mo_208184

section

open Complex Set Filter Topology MeasureTheory intervalIntegral

namespace OMA.N

lemma log_sub_log_neg_pos {u : ℂ} (hu : 0 < u.im) : log u - log (-u) = Real.pi * I := by
  rw [Complex.log, Complex.log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos hu]
  push_cast; ring

lemma log_sub_log_neg_neg {u : ℂ} (hu : u.im < 0) : log u - log (-u) = -(Real.pi * I) := by
  rw [Complex.log, Complex.log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg hu]
  push_cast; ring

lemma rect_inv (a b c d : ℝ) (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d) :
    (∫ x in a..b, ((x : ℂ) + c * I)⁻¹) - (∫ x in a..b, ((x : ℂ) + d * I)⁻¹)
      + I • (∫ y in c..d, ((b : ℂ) + y * I)⁻¹) - I • (∫ y in c..d, ((a : ℂ) + y * I)⁻¹)
      = 2 * Real.pi * I := by
  have hor : ∀ e : ℝ, e ≠ 0 → (∫ x in a..b, ((x : ℂ) + e * I)⁻¹)
      = log (b + e * I) - log (a + e * I) := by
    intro e he
    have hmem : ∀ x : ℝ, ((x : ℂ) + e * I) ∈ slitPlane := by
      intro x; rw [mem_slitPlane_iff]; right; simpa using he
    apply integral_eq_sub_of_hasDerivAt
    · intro x _
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) + e * I) 1 x := by
        simpa using (hasDerivAt_id (x : ℝ)).ofReal_comp.add_const (e * I : ℂ)
      simpa using h1.clog_real (hmem x)
    · apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.inv₀ (by fun_prop)
      intro x _ h; have := congrArg Complex.im h; simp at this; exact he this
  have ver : ∀ e : ℝ, e ≠ 0 → I • (∫ y in c..d, ((e : ℂ) + y * I)⁻¹)
      = log (if 0 < e then (e + d * I) else -(e + d * I))
        - log (if 0 < e then (e + c * I) else -(e + c * I)) := by
    intro e he
    rw [← intervalIntegral.integral_smul]
    have hne : ∀ y : ℝ, ((e : ℂ) + y * I) ≠ 0 := by
      intro y h; have := congrArg Complex.re h; simp at this; exact he this
    apply integral_eq_sub_of_hasDerivAt
    · intro y _
      have h1 : HasDerivAt (fun y : ℝ => (e : ℂ) + y * I) I y := by
        simpa using ((hasDerivAt_id (y : ℝ)).ofReal_comp.mul_const I).const_add (e : ℂ)
      split_ifs with hpos
      · have hm : ((e : ℂ) + y * I) ∈ slitPlane := by
          rw [mem_slitPlane_iff]; left; simpa using hpos
        refine (h1.clog_real hm).congr_deriv ?_
        rw [smul_eq_mul, div_eq_mul_inv]
      · have hm : -((e : ℂ) + y * I) ∈ slitPlane := by
          rw [mem_slitPlane_iff]; left
          have : (-((e : ℂ) + y * I)).re = -e := by simp
          rw [this]; push Not at hpos; linarith [lt_of_le_of_ne hpos he]
        have h2 : HasDerivAt (fun y : ℝ => -((e : ℂ) + y * I)) (-I) y := h1.neg
        refine (h2.clog_real hm).congr_deriv ?_
        rw [smul_eq_mul, neg_div_neg_eq, div_eq_mul_inv]
    · apply Continuous.intervalIntegrable
      exact (continuous_const (y := I)).smul (Continuous.inv₀ (by fun_prop) hne)
  rw [hor c hc.ne, hor d hd.ne', ver b hb.ne', ver a ha.ne, if_pos hb, if_pos hb, if_neg (not_lt.2 ha.le),
    if_neg (not_lt.2 ha.le)]
  have e1 := log_sub_log_neg_pos (u := (a : ℂ) + d * I) (by simpa using hd)
  have e2 := log_sub_log_neg_neg (u := (a : ℂ) + c * I) (by simpa using hc)
  linear_combination e1 - e2

lemma hor_cont {g : ℂ → ℂ} {S T : Set ℝ} (hg : ContinuousOn g (S ×ℂ T)) {e : ℝ} (he : e ∈ T) :
    ContinuousOn (fun x : ℝ => g (x + e * I)) S :=
  hg.comp (by fun_prop) (fun x hx => by simp [mem_reProdIm, hx, he])

lemma ver_cont {g : ℂ → ℂ} {S T : Set ℝ} (hg : ContinuousOn g (S ×ℂ T)) {e : ℝ} (he : e ∈ S) :
    ContinuousOn (fun y : ℝ => g (e + y * I)) T :=
  hg.comp (by fun_prop) (fun y hy => by simp [mem_reProdIm, hy, he])

lemma rect_residue (a b c d : ℝ) (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d)
    (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h ((uIcc a b) ×ℂ (uIcc c d))) :
    (∫ x in a..b, h (x + c * I) / (x + c * I)) - (∫ x in a..b, h (x + d * I) / (x + d * I))
      + I • (∫ y in c..d, h (b + y * I) / (b + y * I))
      - I • (∫ y in c..d, h (a + y * I) / (a + y * I)) = 2 * Real.pi * I * h 0 := by
  set g := dslope h 0 with hg_def
  have hnhds : (uIcc a b) ×ℂ (uIcc c d) ∈ 𝓝 (0 : ℂ) := by
    have h0 : (0:ℂ) ∈ Ioo a b ×ℂ Ioo c d := by
      simp only [mem_reProdIm, zero_re, zero_im, mem_Ioo]; exact ⟨⟨ha, hb⟩, hc, hd⟩
    apply mem_of_superset ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds h0)
    intro z hz
    simp only [mem_reProdIm, mem_Ioo] at hz
    simp only [mem_reProdIm, uIcc_of_le (ha.trans hb).le, uIcc_of_le (hc.trans hd).le, mem_Icc]
    exact ⟨⟨hz.1.1.le, hz.1.2.le⟩, hz.2.1.le, hz.2.2.le⟩
  have hgd : DifferentiableOn ℂ g ((uIcc a b) ×ℂ (uIcc c d)) :=
    (Complex.differentiableOn_dslope hnhds).2 hh
  have hgc := hgd.continuousOn
  have hC := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
    (a + c * I) (b + d * I) (by simpa using hgd)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add] at hC
  have key : ∀ z : ℂ, z ≠ 0 → h z / z = g z + h 0 * z⁻¹ := by
    intro z hz
    rw [hg_def, dslope_of_ne _ hz, slope_def_module]
    simp only [sub_zero, smul_eq_mul]
    field_simp
    ring
  have hne1 : ∀ x e : ℝ, e ≠ 0 → ((x : ℂ) + e * I) ≠ 0 := by
    intro x e he h; have := congrArg Complex.im h; simp at this; exact he this
  have hne2 : ∀ x e : ℝ, e ≠ 0 → ((e : ℂ) + x * I) ≠ 0 := by
    intro x e he h; have := congrArg Complex.re h; simp at this; exact he this
  have hcm : c ∈ (uIcc c d) := left_mem_uIcc
  have hdm : d ∈ (uIcc c d) := right_mem_uIcc
  have ham : a ∈ (uIcc a b) := left_mem_uIcc
  have hbm : b ∈ (uIcc a b) := right_mem_uIcc
  have Hh : ∀ e : ℝ, e ≠ 0 → e ∈ (uIcc c d) → (∫ x in a..b, h (x + e * I) / (x + e * I))
      = (∫ x in a..b, g (x + e * I)) + h 0 * ∫ x in a..b, ((x : ℂ) + e * I)⁻¹ := by
    intro e he hem
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
    · exact intervalIntegral.integral_congr (fun x _ => key _ (hne1 x e he))
    · exact (hor_cont hgc hem).intervalIntegrable
    · apply Continuous.intervalIntegrable
      exact continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun x => hne1 x e he))
  have Hv : ∀ e : ℝ, e ≠ 0 → e ∈ (uIcc a b) → (∫ y in c..d, h (e + y * I) / (e + y * I))
      = (∫ y in c..d, g (e + y * I)) + h 0 * ∫ y in c..d, ((e : ℂ) + y * I)⁻¹ := by
    intro e he hem
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
    · exact intervalIntegral.integral_congr (fun x _ => key _ (hne2 x e he))
    · exact (ver_cont hgc hem).intervalIntegrable
    · apply Continuous.intervalIntegrable
      exact continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun x => hne2 x e he))
  rw [Hh c hc.ne hcm, Hh d hd.ne' hdm, Hv b hb.ne' hbm, Hv a ha.ne ham]
  have hR := rect_inv a b c d ha hb hc hd
  simp only [smul_eq_mul] at hR hC ⊢
  linear_combination hC + h 0 * hR

/-- Newman kernel -/
noncomputable def K (R : ℝ) (z : ℂ) : ℂ := z⁻¹ + z / (R : ℂ) ^ 2

lemma K_hor {R x e : ℝ} (hR : 0 < R) (he : |e| = R) (hx : |x| ≤ R) :
    ‖K R (x + e * I)‖ ≤ 3 * |x| / R ^ 2 := by
  have hz : ‖(x : ℂ) + e * I‖ ≥ R := by
    rw [Complex.norm_add_mul_I, ← he]; exact Real.abs_le_sqrt (by nlinarith [sq_abs e, sq_nonneg x])
  have hz0 : (x : ℂ) + e * I ≠ 0 := by
    intro h; rw [h, norm_zero] at hz; linarith
  have hR2 : (R : ℂ) ^ 2 = (e : ℂ) ^ 2 := by
    have : R ^ 2 = e ^ 2 := by rw [← he, sq_abs]
    exact_mod_cast this
  have hK : K R (x + e * I) = (x : ℂ) * (x + 2 * e * I) / (((x : ℂ) + e * I) * (R : ℂ) ^ 2) := by
    have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    unfold K
    field_simp
    rw [hR2]
    ring_nf
    rw [I_sq]
    ring
  rw [hK, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hR]
  have h2 : ‖(x : ℂ) + 2 * e * I‖ ≤ 3 * R := by
    calc ‖(x : ℂ) + 2 * e * I‖ ≤ ‖(x : ℂ)‖ + ‖2 * (e : ℂ) * I‖ := norm_add_le _ _
      _ = |x| + 2 * |e| := by simp [Complex.norm_real]
      _ ≤ 3 * R := by rw [he]; linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hx0 := abs_nonneg x
  calc |x| * ‖(x : ℂ) + 2 * e * I‖ * R ^ 2 ≤ |x| * (3 * R) * R ^ 2 := by gcongr
    _ = 3 * |x| * (R * R ^ 2) := by ring
    _ ≤ 3 * |x| * (‖(x : ℂ) + e * I‖ * R ^ 2) := by gcongr

lemma K_ver {R y e : ℝ} (hR : 0 < R) (he : |e| = R) (hy : |y| ≤ R) :
    ‖K R (e + y * I)‖ ≤ 3 / R := by
  have hz : ‖(e : ℂ) + y * I‖ ≥ R := by
    rw [Complex.norm_add_mul_I, ← he]; exact Real.abs_le_sqrt (by nlinarith [sq_abs e, sq_nonneg y])
  have hz2 : ‖(e : ℂ) + y * I‖ ≤ 2 * R := by
    calc ‖(e : ℂ) + y * I‖ ≤ ‖(e : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
      _ = |e| + |y| := by simp [Complex.norm_real]
      _ ≤ 2 * R := by rw [he]; linarith
  unfold K
  calc ‖((e : ℂ) + y * I)⁻¹ + ((e : ℂ) + y * I) / (R : ℂ) ^ 2‖
      ≤ ‖((e : ℂ) + y * I)⁻¹‖ + ‖((e : ℂ) + y * I) / (R : ℂ) ^ 2‖ := norm_add_le _ _
    _ = ‖(e : ℂ) + y * I‖⁻¹ + ‖(e : ℂ) + y * I‖ / R ^ 2 := by
        rw [norm_inv, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    _ ≤ R⁻¹ + 2 * R / R ^ 2 := by
        gcongr
    _ = 3 / R := by field_simp; ring

section Newman
variable (f : ℝ → ℂ) (B : ℝ)

noncomputable def gT (T : ℝ) (z : ℂ) : ℂ := ∫ t in (0:ℝ)..T, f t * cexp (-z * t)

variable {f B}

lemma norm_fexp (hB : ∀ t, ‖f t‖ ≤ B) (z : ℂ) (t : ℝ) :
    ‖f t * cexp (-z * t)‖ ≤ B * Real.exp (-z.re * t) := by
  rw [norm_mul, Complex.norm_exp]
  have : (-z * (t : ℂ)).re = -z.re * t := by simp
  rw [this]
  exact mul_le_mul_of_nonneg_right (hB t) (Real.exp_pos _).le

lemma fexp_intervalIntegrable (hf : AEStronglyMeasurable f) (hB : ∀ t, ‖f t‖ ≤ B) (z : ℂ) (a b : ℝ) :
    IntervalIntegrable (fun t => f t * cexp (-z * t)) volume a b := by
  have hfi : IntervalIntegrable f volume a b :=
    (intervalIntegrable_const (c := B)).mono_fun' hf.restrict (Eventually.of_forall hB)
  exact hfi.mul_continuousOn (by fun_prop)

lemma fexp_integrableOn_Ioi (hf : AEStronglyMeasurable f) (hB : ∀ t, ‖f t‖ ≤ B) {z : ℂ}
    (hz : 0 < z.re) (T : ℝ) : IntegrableOn (fun t => f t * cexp (-z * t)) (Ioi T) := by
  have hb : IntegrableOn (fun t => B * Real.exp (-z.re * t)) (Ioi T) :=
    (exp_neg_integrableOn_Ioi T hz).const_mul B
  refine hb.mono' ?_ (Eventually.of_forall (fun t => norm_fexp hB z t))
  exact (hf.mul (by fun_prop : Continuous fun t : ℝ => cexp (-z * t)).aestronglyMeasurable).restrict

lemma tail_bound (hB : ∀ t, ‖f t‖ ≤ B) {z : ℂ}
    (hz : 0 < z.re) (T : ℝ) :
    ‖∫ t in Ioi T, f t * cexp (-z * t)‖ ≤ B * Real.exp (-z.re * T) / z.re := by
  have hb : IntegrableOn (fun t => B * Real.exp (-z.re * t)) (Ioi T) :=
    (exp_neg_integrableOn_Ioi T hz).const_mul B
  calc ‖∫ t in Ioi T, f t * cexp (-z * t)‖ ≤ ∫ t in Ioi T, B * Real.exp (-z.re * t) :=
        norm_integral_le_of_norm_le hb (Eventually.of_forall (fun t => norm_fexp hB z t))
    _ = B * Real.exp (-z.re * T) / z.re := by
        rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith) T]
        field_simp

lemma head_bound (hf : AEStronglyMeasurable f) (hB : ∀ t, ‖f t‖ ≤ B) {z : ℂ}
    (hz : z.re < 0) {T : ℝ} (hT : 0 ≤ T) :
    ‖gT f T z‖ ≤ B * Real.exp (-z.re * T) / (-z.re) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hk : 0 < -z.re := by linarith
  unfold gT
  calc ‖∫ t in (0:ℝ)..T, f t * cexp (-z * t)‖ ≤ ∫ t in (0:ℝ)..T, B * Real.exp (-z.re * t) :=
        intervalIntegral.norm_integral_le_of_norm_le hT
          (Eventually.of_forall (fun t _ => norm_fexp hB z t)) (by
            apply Continuous.intervalIntegrable; fun_prop)
    _ = B * Real.exp (-z.re * T) / (-z.re) - B / (-z.re) := by
        rw [integral_eq_sub_of_hasDerivAt (f := fun t => B * Real.exp (-z.re * t) / (-z.re))]
        · simp
        · intro t _
          have h1 : HasDerivAt (fun t : ℝ => -z.re * t) (-z.re) t := by
            simpa using (hasDerivAt_id t).const_mul (-z.re)
          have h2 := ((h1.exp).const_mul B).div_const (-z.re)
          refine h2.congr_deriv ?_
          rw [div_eq_iff hk.ne']; ring
        · apply Continuous.intervalIntegrable; fun_prop
    _ ≤ B * Real.exp (-z.re * T) / (-z.re) := by
        have : 0 ≤ B / (-z.re) := div_nonneg hB0 hk.le
        linarith

lemma gT_differentiable (hf : AEStronglyMeasurable f) (hB : ∀ t, ‖f t‖ ≤ B) (T : ℝ) :
    Differentiable ℂ (gT f T) := by
  intro z₀
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set M : ℝ := ‖z₀‖ + 1
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := T) (x₀ := z₀)
    (F := fun z t => f t * cexp (-z * t))
    (F' := fun z t => f t * (-(t : ℂ) * cexp (-z * t)))
    (bound := fun t => B * |t| * Real.exp (M * |t|)) (s := Metric.ball z₀ 1)
    (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall (fun z =>
      (hf.mul (by fun_prop : Continuous fun t : ℝ => cexp (-z * t)).aestronglyMeasurable).restrict))
    (fexp_intervalIntegrable hf hB z₀ 0 T)
    ((hf.mul (by fun_prop : Continuous fun t : ℝ => -(t : ℂ) * cexp (-z₀ * t)).aestronglyMeasurable).restrict)
    (Eventually.of_forall (fun t _ z hz => by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
      have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
      rw [hre]
      have hzM : |z.re| ≤ M := by
        have h1 := Complex.abs_re_le_norm z
        have h2 : ‖z‖ ≤ ‖z₀‖ + 1 := by
          have := norm_le_norm_add_norm_sub' z z₀
          rw [Metric.mem_ball, dist_eq_norm] at hz; linarith
        linarith
      have he : Real.exp (-z.re * t) ≤ Real.exp (M * |t|) := by
        apply Real.exp_le_exp.2
        calc -z.re * t ≤ |-z.re * t| := le_abs_self _
          _ = |z.re| * |t| := by rw [abs_mul, abs_neg]
          _ ≤ M * |t| := by gcongr
      calc ‖f t‖ * (|t| * Real.exp (-z.re * t)) ≤ B * (|t| * Real.exp (M * |t|)) := by
            gcongr; exact hB t
        _ = B * |t| * Real.exp (M * |t|) := by ring))
    (by apply Continuous.intervalIntegrable; fun_prop)
    (Eventually.of_forall (fun t _ z _ => by
      have h1 : HasDerivAt (fun z : ℂ => -z * t) (-(t : ℂ)) z := by
        simpa using ((hasDerivAt_id z).neg.mul_const (t : ℂ))
      have := (h1.cexp).const_mul (f t)
      refine this.congr_deriv ?_
      ring))
  exact key.2.differentiableAt

lemma tendsto_edge (φ : ℝ → ℂ) (a b : ℝ) (hφ : ContinuousOn φ (uIcc a b)) (γ : ℝ → ℂ)
    (hγ : Continuous γ) (hre : ∀ x ∈ uIcc a b, (γ x).re ≤ 0)
    (hlim : ∀ x ∈ uIcc a b, (γ x).re < 0 ∨ φ x = 0) :
    Tendsto (fun T : ℝ => ∫ x in a..b, φ x * cexp (γ x * T)) atTop (𝓝 0) := by
  have h0 : (0 : ℂ) = ∫ x in a..b, (0 : ℂ) := by simp
  rw [h0]
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun x => ‖φ x‖)
  · refine Eventually.of_forall (fun T => ?_)
    have h1 : AEStronglyMeasurable φ (volume.restrict (uIoc a b)) :=
      (hφ.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    exact h1.mul ((by fun_prop : Continuous fun x => cexp (γ x * T)).aestronglyMeasurable)
  · filter_upwards [eventually_ge_atTop 0] with T hT
    refine Eventually.of_forall (fun x hx => ?_)
    rw [norm_mul, Complex.norm_exp]
    have : (γ x * T).re = (γ x).re * T := by simp
    rw [this]
    have hx' : x ∈ uIcc a b := uIoc_subset_uIcc hx
    have : Real.exp ((γ x).re * T) ≤ 1 := Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (hre x hx') hT)
    calc ‖φ x‖ * Real.exp ((γ x).re * T) ≤ ‖φ x‖ * 1 := by gcongr
      _ = ‖φ x‖ := mul_one _
  · exact (hφ.intervalIntegrable).norm
  · refine Eventually.of_forall (fun x hx => ?_)
    have hx' : x ∈ uIcc a b := uIoc_subset_uIcc hx
    rcases hlim x hx' with h | h
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      have : (fun T : ℝ => ‖φ x * cexp (γ x * T)‖) = fun T => ‖φ x‖ * Real.exp ((γ x).re * T) := by
        ext T; rw [norm_mul, Complex.norm_exp]; simp
      rw [this]
      have h2 : Tendsto (fun T : ℝ => Real.exp ((γ x).re * T)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg h)
      simpa using h2.const_mul ‖φ x‖
    · simp [h]

noncomputable def rect (F : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x in a..b, F (x + c * I)) - (∫ x in a..b, F (x + d * I))
    + I • (∫ y in c..d, F (b + y * I)) - I • (∫ y in c..d, F (a + y * I))

noncomputable def rightP (F : ℂ → ℂ) (b c d : ℝ) : ℂ :=
  (∫ x in (0:ℝ)..b, F (x + c * I)) - (∫ x in (0:ℝ)..b, F (x + d * I))
    + I • (∫ y in c..d, F (b + y * I))

noncomputable def leftP (F : ℂ → ℂ) (a c d : ℝ) : ℂ :=
  (∫ x in a..0, F (x + c * I)) - (∫ x in a..0, F (x + d * I)) - I • (∫ y in c..d, F (a + y * I))

lemma rect_split (F : ℂ → ℂ) (a b c d : ℝ)
    (h1 : IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume a 0)
    (h2 : IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume 0 b)
    (h3 : IntervalIntegrable (fun x : ℝ => F (x + d * I)) volume a 0)
    (h4 : IntervalIntegrable (fun x : ℝ => F (x + d * I)) volume 0 b) :
    rect F a b c d = rightP F b c d + leftP F a c d := by
  unfold rect rightP leftP
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    ← intervalIntegral.integral_add_adjacent_intervals h3 h4]
  ring

lemma K_zero_eq (R : ℝ) (h : ℂ → ℂ) : (fun z => h z * K R z) = fun z => (h z * (1 + z ^ 2 / (R : ℂ) ^ 2)) / z := by
  funext z
  by_cases hz : z = 0
  · simp [hz, K]
  · unfold K; field_simp

lemma rect_residue_K (a b c d : ℝ) (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d) (R : ℝ)
    (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h (uIcc a b ×ℂ uIcc c d)) :
    rect (fun z => h z * K R z) a b c d = 2 * Real.pi * I * h 0 := by
  rw [K_zero_eq]
  have := rect_residue a b c d ha hb hc hd (fun z => h z * (1 + z ^ 2 / (R : ℂ) ^ 2))
    (hh.mul (by fun_prop))
  simpa [rect] using this

lemma right_bound (F1 F2 : ℂ → ℂ) {R C : ℝ} (hR : 0 < R)
    (i1 : IntervalIntegrable (fun x : ℝ => F1 (x + ((-R : ℝ) : ℂ) * I)) volume 0 R)
    (i2 : IntervalIntegrable (fun x : ℝ => F2 (x + ((-R : ℝ) : ℂ) * I)) volume 0 R)
    (i3 : IntervalIntegrable (fun x : ℝ => F1 (x + R * I)) volume 0 R)
    (i4 : IntervalIntegrable (fun x : ℝ => F2 (x + R * I)) volume 0 R)
    (i5 : IntervalIntegrable (fun y : ℝ => F1 (R + y * I)) volume (-R) R)
    (i6 : IntervalIntegrable (fun y : ℝ => F2 (R + y * I)) volume (-R) R)
    (hh : ∀ x : ℝ, 0 < x → x ≤ R → ∀ e : ℝ, |e| = R → ‖F1 (x + e * I) - F2 (x + e * I)‖ ≤ C)
    (hv : ∀ y : ℝ, |y| ≤ R → ‖F1 (R + y * I) - F2 (R + y * I)‖ ≤ C) :
    ‖rightP F1 R (-R) R - rightP F2 R (-R) R‖ ≤ 4 * R * C := by
  unfold rightP
  push_cast at i1 i2 ⊢
  have e1 : ‖∫ x in (0:ℝ)..R, (F1 (x + (-R) * I) - F2 (x + (-R) * I))‖ ≤ C * |R - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx; rw [uIoc_of_le hR.le] at hx
    have := hh x hx.1 hx.2 (-R) (by rw [abs_neg, abs_of_pos hR])
    push_cast at this; exact this
  have e2 : ‖∫ x in (0:ℝ)..R, (F1 (x + R * I) - F2 (x + R * I))‖ ≤ C * |R - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx; rw [uIoc_of_le hR.le] at hx
    exact hh x hx.1 hx.2 R (abs_of_pos hR)
  have e3 : ‖∫ y in (-R)..R, (F1 (R + y * I) - F2 (R + y * I))‖ ≤ C * |R - (-R)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy; rw [uIoc_of_le (by linarith)] at hy
    exact hv y (abs_le.2 ⟨hy.1.le, hy.2⟩)
  rw [intervalIntegral.integral_sub i1 i2] at e1
  rw [intervalIntegral.integral_sub i3 i4] at e2
  rw [intervalIntegral.integral_sub i5 i6] at e3
  have hC : 0 ≤ C := by
    have := hv 0 (by simp [hR.le]); exact (norm_nonneg _).trans this
  rw [sub_zero, abs_of_pos hR] at e1 e2
  rw [sub_neg_eq_add, abs_of_pos (by linarith)] at e3
  have : (∫ x in (0:ℝ)..R, F1 (x + (-R) * I)) - (∫ x in (0:ℝ)..R, F1 (x + R * I))
      + I • (∫ y in (-R)..R, F1 (R + y * I)) -
      ((∫ x in (0:ℝ)..R, F2 (x + (-R) * I)) - (∫ x in (0:ℝ)..R, F2 (x + R * I))
      + I • (∫ y in (-R)..R, F2 (R + y * I)))
      = ((∫ x in (0:ℝ)..R, F1 (x + (-R) * I)) - ∫ x in (0:ℝ)..R, F2 (x + (-R) * I))
        - ((∫ x in (0:ℝ)..R, F1 (x + R * I)) - ∫ x in (0:ℝ)..R, F2 (x + R * I))
        + I • ((∫ y in (-R)..R, F1 (R + y * I)) - ∫ y in (-R)..R, F2 (R + y * I)) := by
    rw [smul_sub]; ring
  rw [this]
  calc _ ≤ ‖((∫ x in (0:ℝ)..R, F1 (x + (-R) * I)) - ∫ x in (0:ℝ)..R, F2 (x + (-R) * I))
        - ((∫ x in (0:ℝ)..R, F1 (x + R * I)) - ∫ x in (0:ℝ)..R, F2 (x + R * I))‖
        + ‖I • ((∫ y in (-R)..R, F1 (R + y * I)) - ∫ y in (-R)..R, F2 (R + y * I))‖ :=
          norm_add_le _ _
    _ ≤ (C * R + C * R) + C * (R + R) := by
        gcongr
        · exact (norm_sub_le _ _).trans (add_le_add e1 e2)
        · rw [norm_smul, Complex.norm_I, one_mul]; exact e3
    _ = 4 * R * C := by ring

lemma left_bound (F : ℂ → ℂ) {R C : ℝ} (hR : 0 < R)
    (hh : ∀ x : ℝ, -R < x → x ≤ 0 → ∀ e : ℝ, |e| = R → ‖F (x + e * I)‖ ≤ C)
    (hv : ∀ y : ℝ, |y| ≤ R → ‖F (-R + y * I)‖ ≤ C) :
    ‖leftP F (-R) (-R) R‖ ≤ 4 * R * C := by
  unfold leftP
  push_cast
  have e1 : ‖∫ x in (-R)..0, F (x + (-R) * I)‖ ≤ C * |0 - (-R)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx; rw [uIoc_of_le (by linarith)] at hx
    have := hh x hx.1 hx.2 (-R) (by rw [abs_neg, abs_of_pos hR])
    push_cast at this; exact this
  have e2 : ‖∫ x in (-R)..0, F (x + R * I)‖ ≤ C * |0 - (-R)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx; rw [uIoc_of_le (by linarith)] at hx
    exact hh x hx.1 hx.2 R (abs_of_pos hR)
  have e3 : ‖∫ y in (-R)..R, F (-R + y * I)‖ ≤ C * |R - (-R)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy; rw [uIoc_of_le (by linarith)] at hy
    exact hv y (abs_le.2 ⟨hy.1.le, hy.2⟩)
  rw [zero_sub, neg_neg, abs_of_pos hR] at e1 e2
  rw [sub_neg_eq_add, abs_of_pos (by linarith)] at e3
  calc _ ≤ ‖(∫ x in (-R)..0, F (x + (-R) * I)) - (∫ x in (-R)..0, F (x + R * I))‖
        + ‖I • ∫ y in (-R)..R, F (-(R:ℂ) + y * I)‖ := norm_sub_le _ _
    _ ≤ (C * R + C * R) + C * (R + R) := by
        gcongr
        · exact (norm_sub_le _ _).trans (add_le_add e1 e2)
        · rw [norm_smul, Complex.norm_I, one_mul]; exact e3
    _ = 4 * R * C := by ring

lemma ii_hor {Φ : ℂ → ℂ} {S : Set ℂ} (hΦ : ContinuousOn Φ S) {a b e : ℝ}
    (hmem : ∀ x ∈ uIcc a b, (x : ℂ) + e * I ∈ S) :
    IntervalIntegrable (fun x : ℝ => Φ (x + e * I)) volume a b :=
  (hΦ.comp (by fun_prop) hmem).intervalIntegrable

lemma ii_ver {Φ : ℂ → ℂ} {S : Set ℂ} (hΦ : ContinuousOn Φ S) {a b e : ℝ}
    (hmem : ∀ y ∈ uIcc a b, (e : ℂ) + y * I ∈ S) :
    IntervalIntegrable (fun y : ℝ => Φ (e + y * I)) volume a b :=
  (hΦ.comp (by fun_prop) hmem).intervalIntegrable

lemma K_cont (R : ℝ) : ContinuousOn (K R) {0}ᶜ := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  unfold K
  exact (continuousAt_inv₀ hz).add (by fun_prop)

lemma pt1 (hf : AEStronglyMeasurable f) (hB : ∀ t, ‖f t‖ ≤ B) {G : ℂ → ℂ}
    (hGf : ∀ z : ℂ, 0 < z.re → G z = ∫ t in Ioi 0, f t * cexp (-z * t)) {T : ℝ}
    {z : ℂ} (hz : 0 < z.re) : ‖(G z - gT f T z) * cexp (z * T)‖ ≤ B / z.re := by
  have hsplit := intervalIntegral.integral_interval_add_Ioi'
    (fexp_intervalIntegrable hf hB z 0 T) (fexp_integrableOn_Ioi hf hB hz T)
  have : G z - gT f T z = ∫ t in Ioi T, f t * cexp (-z * t) := by
    rw [hGf z hz, ← hsplit, gT]; ring
  rw [this, norm_mul, Complex.norm_exp]
  have hre : (z * (T : ℂ)).re = z.re * T := by simp
  rw [hre]
  calc ‖∫ t in Ioi T, f t * cexp (-z * t)‖ * Real.exp (z.re * T)
      ≤ B * Real.exp (-z.re * T) / z.re * Real.exp (z.re * T) := by
        gcongr; exact tail_bound hB hz T
    _ = B / z.re := by
        rw [div_mul_eq_mul_div, mul_assoc, ← Real.exp_add]; simp

lemma pt2 (hf : AEStronglyMeasurable f) (hB : ∀ t, ‖f t‖ ≤ B) {T : ℝ} (hT : 0 ≤ T)
    {z : ℂ} (hz : z.re < 0) : ‖gT f T z * cexp (z * T)‖ ≤ B / (-z.re) := by
  rw [norm_mul, Complex.norm_exp]
  have hre : (z * (T : ℂ)).re = z.re * T := by simp
  rw [hre]
  calc ‖gT f T z‖ * Real.exp (z.re * T)
      ≤ B * Real.exp (-z.re * T) / (-z.re) * Real.exp (z.re * T) := by
        gcongr; exact head_bound hf hB hz hT
    _ = B / (-z.re) := by
        rw [div_mul_eq_mul_div, mul_assoc, ← Real.exp_add]; simp


noncomputable def Φ (G : ℂ → ℂ) (T R : ℝ) (z : ℂ) : ℂ := G z * cexp (z * T) * K R z

lemma nzH (x e : ℝ) (he : e ≠ 0) : (x : ℂ) + e * I ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this; exact he this

lemma nzV (y e : ℝ) (he : e ≠ 0) : (e : ℂ) + y * I ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this; exact he this

lemma Φ_cont {G : ℂ → ℂ} {S : Set ℂ} (hG : ContinuousOn G S) (T R : ℝ) :
    ContinuousOn (Φ G T R) (S \ {0}) := by
  refine ContinuousOn.mul ((hG.mono sdiff_subset).mul (by fun_prop)) ?_
  exact (K_cont R).mono (fun z hz => hz.2)

lemma memH {d R a b : ℝ} (hR : 0 < R) (ha : -d ≤ a) (hb : b ≤ R) (hab : a ≤ b) {e : ℝ}
    (he : |e| = R) : ∀ x ∈ uIcc a b, (x : ℂ) + e * I ∈ (uIcc (-d) R ×ℂ uIcc (-R) R) \ {0} := by
  intro x hx
  rw [uIcc_of_le hab] at hx
  refine ⟨?_, nzH x e (by intro h; rw [h, abs_zero] at he; linarith)⟩
  rw [mem_reProdIm]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
    mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
  rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
  have := abs_le.1 he.le
  exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith, by linarith⟩

lemma memV {d R e : ℝ} (hd : 0 < d) (hR : 0 < R) (he : e = -d ∨ e = R) :
    ∀ y ∈ uIcc (-R) R, (e : ℂ) + y * I ∈ (uIcc (-d) R ×ℂ uIcc (-R) R) \ {0} := by
  intro y hy
  refine ⟨?_, nzV y e (by rcases he with he | he <;> rw [he] <;> intro h <;> linarith)⟩
  rw [mem_reProdIm]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
    mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
  refine ⟨?_, hy⟩
  rcases he with he | he <;> rw [he]
  · exact left_mem_uIcc
  · exact right_mem_uIcc

lemma est_right (hf : AEStronglyMeasurable f) (hB : ∀ t, ‖f t‖ ≤ B) {G : ℂ → ℂ} {R d : ℝ}
    (hGc : ContinuousOn G (uIcc (-d) R ×ℂ uIcc (-R) R))
    (hGf : ∀ z : ℂ, 0 < z.re → G z = ∫ t in Ioi 0, f t * cexp (-z * t))
    (hR : 0 < R) (hd : 0 < d) (T : ℝ) :
    ‖rightP (Φ G T R) R (-R) R - rightP (Φ (gT f T) T R) R (-R) R‖ ≤ 4 * R * (3 * B / R ^ 2) := by
  have hc1 := Φ_cont hGc T R
  have hc2 : ContinuousOn (Φ (gT f T) T R) (univ \ {0}) :=
    Φ_cont (gT_differentiable hf hB T).continuous.continuousOn T R
  have hRabs : |R| = R := abs_of_pos hR
  have hmRabs : |-R| = R := by rw [abs_neg, hRabs]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  apply right_bound _ _ hR
    (ii_hor hc1 (memH hR (by linarith) le_rfl hR.le hmRabs))
    (ii_hor hc2 (fun x _ => ⟨trivial, nzH x _ (by linarith)⟩))
    (ii_hor hc1 (memH hR (by linarith) le_rfl hR.le hRabs))
    (ii_hor hc2 (fun x _ => ⟨trivial, nzH x _ hR.ne'⟩))
    (ii_ver hc1 (memV hd hR (Or.inr rfl)))
    (ii_ver hc2 (fun y _ => ⟨trivial, nzV y _ hR.ne'⟩))
  · intro x hx hxR e he
    have h1 := pt1 hf hB hGf (T := T) (z := (x : ℂ) + e * I) (by simpa using hx)
    have h2 := K_hor hR he (abs_le.2 ⟨by linarith, hxR⟩)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero] at h1
    rw [abs_of_pos hx] at h2
    have : Φ G T R (x + e * I) - Φ (gT f T) T R (x + e * I) = (G (x + e * I) - gT f T (x + e * I))
        * cexp ((x + e * I) * T) * K R (x + e * I) := by simp only [Φ]; ring
    rw [this, norm_mul]
    have : 0 ≤ B / x := div_nonneg hB0 hx.le
    calc _ ≤ B / x * (3 * x / R ^ 2) := by gcongr
      _ = 3 * B / R ^ 2 := by field_simp
  · intro y hy
    have h1 := pt1 hf hB hGf (T := T) (z := (R : ℂ) + y * I) (by simpa using hR)
    have h2 := K_ver hR hRabs hy
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero] at h1
    have : Φ G T R (R + y * I) - Φ (gT f T) T R (R + y * I) = (G (R + y * I) - gT f T (R + y * I))
        * cexp ((R + y * I) * T) * K R (R + y * I) := by simp only [Φ]; ring
    rw [this, norm_mul]
    have : 0 ≤ B / R := div_nonneg hB0 hR.le
    calc _ ≤ B / R * (3 / R) := by gcongr
      _ = 3 * B / R ^ 2 := by field_simp

lemma est_leftR (hf : AEStronglyMeasurable f) (hB : ∀ t, ‖f t‖ ≤ B) {R : ℝ} (hR : 0 < R)
    {T : ℝ} (hT : 0 ≤ T) :
    ‖leftP (Φ (gT f T) T R) (-R) (-R) R‖ ≤ 4 * R * (3 * B / R ^ 2) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hRabs : |R| = R := abs_of_pos hR
  have hmRabs : |-R| = R := by rw [abs_neg, hRabs]
  apply left_bound _ hR
  · intro x hx hx0 e he
    have h2 := K_hor hR he (abs_le.2 ⟨hx.le, by linarith⟩)
    simp only [Φ]
    rw [norm_mul]
    rcases hx0.lt_or_eq with hlt | heq
    · have h1 := pt2 hf hB hT (z := (x : ℂ) + e * I) (by simpa using hlt)
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero] at h1
      rw [abs_of_neg hlt] at h2
      have : 0 ≤ B / (-x) := div_nonneg hB0 (by linarith)
      calc _ ≤ B / (-x) * (3 * -x / R ^ 2) := by gcongr
        _ = 3 * B / R ^ 2 := by field_simp [hlt.ne]
    · rw [heq, abs_zero, mul_zero, zero_div] at h2
      have : ‖K R (((0:ℝ):ℂ) + e * I)‖ = 0 := le_antisymm h2 (norm_nonneg _)
      rw [heq, this, mul_zero]; positivity
  · intro y hy
    have h1 := pt2 hf hB hT (z := -(R : ℂ) + y * I) (by simpa using hR)
    have h2 := K_ver hR hmRabs hy
    simp only [add_re, neg_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero] at h1
    push_cast at h2
    simp only [Φ]
    rw [norm_mul]
    have : 0 ≤ B / R := div_nonneg hB0 hR.le
    calc _ ≤ B / R * (3 / R) := by
          gcongr
          simpa using h1
      _ = 3 * B / R ^ 2 := by field_simp

lemma newman_identity (hf : AEStronglyMeasurable f) (hB : ∀ t, ‖f t‖ ≤ B) {G : ℂ → ℂ}
    {R d : ℝ} (hR : 0 < R) (hd : 0 < d)
    (hG : DifferentiableOn ℂ G (uIcc (-d) R ×ℂ uIcc (-R) R)) (T : ℝ) :
    2 * Real.pi * I * (G 0 - gT f T 0) =
      (rightP (Φ G T R) R (-R) R - rightP (Φ (gT f T) T R) R (-R) R)
      - leftP (Φ (gT f T) T R) (-R) (-R) R + leftP (Φ G T R) (-d) (-R) R := by
  have hgd := gT_differentiable hf hB T
  have hA : rect (Φ G T R) (-d) R (-R) R = 2 * Real.pi * I * G 0 := by
    have := rect_residue_K (-d) R (-R) R (by linarith) hR (by linarith) hR R
      (fun z => G z * cexp (z * T)) (hG.mul (by fun_prop))
    show rect (fun z => G z * cexp (z * T) * K R z) (-d) R (-R) R = _
    simpa using this
  have hB2 : rect (Φ (gT f T) T R) (-R) R (-R) R = 2 * Real.pi * I * gT f T 0 := by
    have := rect_residue_K (-R) R (-R) R (by linarith) hR (by linarith) hR R
      (fun z => gT f T z * cexp (z * T)) ((hgd.differentiableOn).mul (by fun_prop))
    show rect (fun z => gT f T z * cexp (z * T) * K R z) (-R) R (-R) R = _
    simpa using this
  have hc1 := Φ_cont hG.continuousOn T R
  have hc2 : ContinuousOn (Φ (gT f T) T R) (univ \ {0}) :=
    Φ_cont hgd.continuous.continuousOn T R
  have hRabs : |R| = R := abs_of_pos hR
  have hmRabs : |-R| = R := by rw [abs_neg, hRabs]
  have s1 := rect_split (Φ G T R) (-d) R (-R) R
    (ii_hor hc1 (memH hR le_rfl hR.le (by linarith) hmRabs))
    (ii_hor hc1 (memH hR (by linarith) le_rfl hR.le hmRabs))
    (ii_hor hc1 (memH hR le_rfl hR.le (by linarith) hRabs))
    (ii_hor hc1 (memH hR (by linarith) le_rfl hR.le hRabs))
  have s2 := rect_split (Φ (gT f T) T R) (-R) R (-R) R
    (ii_hor hc2 (fun x _ => ⟨trivial, nzH x _ (by linarith)⟩))
    (ii_hor hc2 (fun x _ => ⟨trivial, nzH x _ (by linarith)⟩))
    (ii_hor hc2 (fun x _ => ⟨trivial, nzH x _ hR.ne'⟩))
    (ii_hor hc2 (fun x _ => ⟨trivial, nzH x _ hR.ne'⟩))
  rw [mul_sub, ← hA, ← hB2, s1, s2]; ring

lemma left_tendsto {G : ℂ → ℂ} {R d : ℝ} (hR : 0 < R) (hd : 0 < d)
    (hG : ContinuousOn G (uIcc (-d) R ×ℂ uIcc (-R) R)) :
    Tendsto (fun T : ℝ => leftP (Φ G T R) (-d) (-R) R) atTop (𝓝 0) := by
  have hc : ContinuousOn (fun z => G z * K R z) ((uIcc (-d) R ×ℂ uIcc (-R) R) \ {0}) :=
    (hG.mono sdiff_subset).mul ((K_cont R).mono (fun z hz => hz.2))
  have hRabs : |R| = R := abs_of_pos hR
  have hmRabs : |-R| = R := by rw [abs_neg, hRabs]
  have hK0 : ∀ e : ℝ, |e| = R → K R (((0:ℝ):ℂ) + e * I) = 0 := by
    intro e he
    have := K_hor (x := 0) hR he (by simp [hR.le])
    simpa using this
  have edgeH : ∀ e : ℝ, |e| = R → Tendsto (fun T : ℝ => ∫ x in (-d)..0, Φ G T R (x + e * I))
      atTop (𝓝 0) := by
    intro e he
    have := tendsto_edge (fun x : ℝ => G (x + e * I) * K R (x + e * I)) (-d) 0
      (hc.comp (by fun_prop) (memH hR le_rfl hR.le (by linarith) he))
      (fun x : ℝ => (x : ℂ) + e * I) (by fun_prop)
      (fun x hx => by rw [uIcc_of_le (by linarith)] at hx; simpa using hx.2)
      (fun x hx => by
        rw [uIcc_of_le (by linarith)] at hx
        rcases hx.2.lt_or_eq with h | h
        · left; simpa using h
        · right; rw [h, hK0 e he, mul_zero])
    refine this.congr (fun T => ?_)
    apply intervalIntegral.integral_congr
    intro x _; simp only [Φ]; ring
  have edgeV : Tendsto (fun T : ℝ => ∫ y in (-R)..R, Φ G T R (((-d : ℝ) : ℂ) + y * I))
      atTop (𝓝 0) := by
    have := tendsto_edge (fun y : ℝ => G (((-d : ℝ) : ℂ) + y * I) * K R (((-d : ℝ) : ℂ) + y * I))
      (-R) R (hc.comp (by fun_prop) (memV hd hR (Or.inl rfl)))
      (fun y : ℝ => ((-d : ℝ) : ℂ) + y * I) (by fun_prop)
      (fun y _ => by simp; linarith)
      (fun y _ => by left; simp; linarith)
    refine this.congr (fun T => ?_)
    apply intervalIntegral.integral_congr
    intro x _; simp only [Φ]; ring
  have := ((edgeH (-R) hmRabs).sub (edgeH R hRabs)).sub (edgeV.const_smul I)
  simpa [leftP] using this

end Newman


theorem newman {f : ℝ → ℂ} {B : ℝ} (hf : AEStronglyMeasurable f) (hB : ∀ t, ‖f t‖ ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hUc : {z : ℂ | 0 ≤ z.re} ⊆ U)
    (hG : DifferentiableOn ℂ G U)
    (hGf : ∀ z : ℂ, 0 < z.re → G z = ∫ t in Ioi 0, f t * cexp (-z * t)) :
    Tendsto (fun T : ℝ => ∫ t in (0:ℝ)..T, f t) atTop (𝓝 (G 0)) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set R : ℝ := 48 * (B + 1) / ε with hRdef
  have hR : 0 < R := by positivity
  have hK : IsCompact (uIcc 0 R ×ℂ uIcc (-R) R) := isCompact_uIcc.reProdIm isCompact_uIcc
  have hKU : (uIcc 0 R ×ℂ uIcc (-R) R) ⊆ U := by
    intro z hz
    apply hUc
    rw [mem_reProdIm, uIcc_of_le hR.le] at hz
    exact hz.1.1
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_thickening_subset_open hU hKU
  set d := δ / 2 with hddef
  have hd : 0 < d := by positivity
  have hrect : (uIcc (-d) R ×ℂ uIcc (-R) R) ⊆ U := by
    intro z hz
    rw [mem_reProdIm] at hz
    by_cases h0 : 0 ≤ z.re
    · exact hUc h0
    · apply hδU
      rw [Metric.mem_thickening_iff]
      refine ⟨(z.im : ℂ) * I, ?_, ?_⟩
      · rw [mem_reProdIm]; simpa [hR.le] using hz.2
      · rw [Complex.dist_eq]
        have : z - z.im * I = (z.re : ℂ) := by apply Complex.ext <;> simp
        rw [this, Complex.norm_real, Real.norm_eq_abs]
        have h1 := hz.1
        rw [uIcc_of_le (by linarith)] at h1
        rw [abs_of_neg (by linarith)]; linarith [h1.1]
  have hGd : DifferentiableOn ℂ G (uIcc (-d) R ×ℂ uIcc (-R) R) := hG.mono hrect
  have hlt := left_tendsto hR hd hGd.continuousOn
  rw [Metric.tendsto_atTop] at hlt
  obtain ⟨T0, hT0⟩ := hlt (ε / 2) (by positivity)
  refine ⟨max T0 0, fun T hT => ?_⟩
  have hTT0 : T0 ≤ T := le_trans (le_max_left _ _) hT
  have hT0' : 0 ≤ T := le_trans (le_max_right _ _) hT
  have hid := newman_identity hf hB hR hd hGd T
  have e1 := est_right hf hB hGd.continuousOn hGf hR hd T
  have e2 := est_leftR hf hB hR hT0'
  have e3 := hT0 T hTT0
  rw [dist_zero_right] at e3
  have hg0 : gT f T 0 = ∫ t in (0:ℝ)..T, f t := by simp [gT]
  rw [dist_comm, dist_eq_norm, ← hg0]
  have hnorm : ‖2 * Real.pi * I * (G 0 - gT f T 0)‖ = 2 * Real.pi * ‖G 0 - gT f T 0‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I]
    simp [abs_of_pos Real.pi_pos]
  have hbound : ‖2 * Real.pi * I * (G 0 - gT f T 0)‖ ≤
      4 * R * (3 * B / R ^ 2) + 4 * R * (3 * B / R ^ 2) + ε / 2 := by
    rw [hid]
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ((norm_sub_le _ _).trans (add_le_add e1 e2)) e3.le
  have h24 : 4 * R * (3 * B / R ^ 2) + 4 * R * (3 * B / R ^ 2) = 24 * B / R := by
    field_simp; ring
  have h24' : 24 * B / R < ε / 2 := by
    rw [hRdef, div_div_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  rw [h24, hnorm] at hbound
  have hpi : 1 < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hn := norm_nonneg (G 0 - gT f T 0)
  nlinarith

end OMA.N
end

open Complex Set Filter Topology MeasureTheory

namespace OMA.P

noncomputable def psiR {q : ℕ} (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass a n

def primesR {q : ℕ} (a : ZMod q) (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun p => p.Prime ∧ (p : ZMod q) = a)


theorem newman {f : ℝ → ℂ} {B : ℝ} (hf : AEStronglyMeasurable f) (hB : ∀ t, ‖f t‖ ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hUc : {z : ℂ | 0 ≤ z.re} ⊆ U)
    (hG : DifferentiableOn ℂ G U)
    (hGf : ∀ z : ℂ, 0 < z.re → G z = ∫ t in Ioi 0, f t * cexp (-z * t)) :
    Tendsto (fun T : ℝ => ∫ t in (0:ℝ)..T, f t) atTop (𝓝 (G 0)) :=
  OMA.N.newman hf hB hU hUc hG hGf


lemma psiR_nonneg {q : ℕ} (a : ZMod q) (x : ℝ) : 0 ≤ psiR a x :=
  Finset.sum_nonneg fun n _ => ArithmeticFunction.vonMangoldt.residueClass_nonneg a n

lemma psiR_le_psi {q : ℕ} (a : ZMod q) (x : ℝ) : psiR a x ≤ Chebyshev.psi x := by
  rw [Chebyshev.psi_eq_sum_Icc, psiR]
  calc _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n :=
        Finset.sum_le_sum fun n _ => ArithmeticFunction.vonMangoldt.residueClass_le a n
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc (Nat.zero_le _) le_rfl)
        (fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg)

lemma psiR_mono {q : ℕ} (a : ZMod q) : Monotone (psiR a) := by
  intro x y hxy
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_mono hxy))
    (fun n _ _ => ArithmeticFunction.vonMangoldt.residueClass_nonneg a n)

lemma psiR_le {q : ℕ} (a : ZMod q) {x : ℝ} (hx : 0 ≤ x) :
    psiR a x ≤ (Real.log 4 + 4) * x :=
  (psiR_le_psi a x).trans (Chebyshev.psi_le_const_mul_self hx)

lemma trivChar₁_ne_zero (q : ℕ) [NeZero q] {s : ℂ} (hs : 1 ≤ s.re) :
    DirichletCharacter.LFunctionTrivChar₁ q s ≠ 0 := by
  by_cases h1 : s = 1
  · subst h1
    simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_self]
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    intro h
    have : (p : ℂ)⁻¹ = 1 := by linear_combination -h
    have : (p : ℂ) = 1 := by simpa using congrArg (·⁻¹) this
    have : (p : ℝ) = 1 := by exact_mod_cast this
    linarith
  · simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1)
      (DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (Or.inr h1) hs)
open DirichletCharacter in
def auxV (q : ℕ) [NeZero q] : Set ℂ :=
  {s | LFunctionTrivChar₁ q s ≠ 0} ∩ ⋂ χ : DirichletCharacter ℂ q, {s | χ ≠ 1 → LFunction χ s ≠ 0}

open DirichletCharacter in
lemma auxV_open (q : ℕ) [NeZero q] : IsOpen (auxV q) := by
  apply IsOpen.inter
  · exact isOpen_ne_fun (differentiable_LFunctionTrivChar₁ q).continuous continuous_const
  · apply isOpen_iInter_of_finite
    intro χ
    by_cases hχ : χ = 1
    · simp [hχ]
    · simp only [hχ, ne_eq, not_false_eq_true, forall_const]
      exact isOpen_ne_fun (differentiable_LFunction hχ).continuous continuous_const

open DirichletCharacter in
lemma auxV_sub (q : ℕ) [NeZero q] : {s : ℂ | 1 ≤ s.re} ⊆ auxV q := by
  intro s hs
  refine ⟨trivChar₁_ne_zero q hs, ?_⟩
  simp only [mem_iInter, mem_ofPred_eq]
  intro χ hχ
  exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs

open DirichletCharacter in
lemma aux_diff {q : ℕ} [NeZero q] (a : ZMod q) {s : ℂ} (hs : s ∈ auxV q) :
    DifferentiableAt ℂ (ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux a) s := by
  obtain ⟨h1, h2⟩ := hs
  simp only [mem_iInter, mem_ofPred_eq] at h2
  unfold ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.sub
  · apply DifferentiableAt.div _ ((differentiable_LFunctionTrivChar₁ q) s) h1
    exact (((differentiable_LFunctionTrivChar₁ q).analyticAt s).deriv.differentiableAt).neg
  · apply DifferentiableAt.fun_sum
    intro χ hχ
    have hχ' : χ ≠ 1 := by simpa using hχ
    apply DifferentiableAt.div _ ((differentiable_LFunction hχ') s) (h2 χ hχ')
    exact (((differentiable_LFunction hχ').analyticAt s).deriv.differentiableAt).const_mul _
lemma bigO_res {q : ℕ} (a : ZMod q) :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt.residueClass a k)
      =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := by
  apply Asymptotics.IsBigO.of_bound (Real.log 4 + 4)
  filter_upwards with n
  have h := psiR_le a (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  simp only [psiR, Nat.floor_natCast] at h
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ =>
    ArithmeticFunction.vonMangoldt.residueClass_nonneg a k), Real.rpow_one,
    Real.norm_of_nonneg (Nat.cast_nonneg n)]
  exact h

lemma laplace_main {q : ℕ} [NeZero q] (a : ZMod q) {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Ioi (0:ℝ), ((psiR a (Real.exp t) : ℂ) * (Real.exp (-t) : ℂ)) * cexp (-z * t)
      = LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt.residueClass a n : ℂ)) (z + 1) / (z + 1) := by
  have hs : (1:ℝ) < (z + 1).re := by simp; linarith
  have hz1 : z + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  rw [LSeries_eq_mul_integral_of_nonneg _ zero_le_one hs (bigO_res a)
    (ArithmeticFunction.vonMangoldt.residueClass_nonneg a), mul_div_cancel_left₀ _ hz1,
    ← Real.exp_zero, ← integral_comp_exp_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have hc : ((Real.exp t : ℝ) : ℂ) ^ (-(z + 1 + 1)) = cexp (-z * t) * cexp (-t) * cexp (-t) := by
    rw [cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos t).ne'), ← ofReal_log (Real.exp_pos t).le,
      Real.log_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  simp only [real_smul, hc, psiR]
  push_cast
  have : cexp (t:ℂ) * cexp (-t) = 1 := by rw [← Complex.exp_add]; simp
  linear_combination -(∑ x ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, (ArithmeticFunction.vonMangoldt.residueClass a x : ℂ)) * cexp (-z * t) * cexp (-t) * this
lemma integrable_main {q : ℕ} (a : ZMod q) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ ((psiR a (Real.exp t) : ℂ) * (Real.exp (-t) : ℂ)) * cexp (-z * t))
      (Ioi 0) := by
  have hm : Measurable fun t => psiR a (Real.exp t) :=
    (psiR_mono a).measurable.comp Real.measurable_exp
  have hg : IntegrableOn (fun t : ℝ ↦ (Real.log 4 + 4) * Real.exp (-z.re * t)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hz).const_mul _
  refine Integrable.mono' hg ?_ ?_
  · refine (((Complex.measurable_ofReal.comp hm).mul ?_).mul ?_).aestronglyMeasurable
    · exact Complex.measurable_ofReal.comp (Real.measurable_exp.comp measurable_neg)
    · exact Complex.measurable_exp.comp (measurable_const.mul Complex.measurable_ofReal)
  · filter_upwards with t
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (psiR_nonneg a _), Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 := psiR_le a (Real.exp_pos t).le
    have h2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    have hre : (-z * (t:ℂ)).re = -z.re * t := by simp
    rw [hre]
    have h3 : psiR a (Real.exp t) * Real.exp (-t) ≤ Real.log 4 + 4 := by
      calc _ ≤ (Real.log 4 + 4) * Real.exp t * Real.exp (-t) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = _ := by rw [mul_assoc, h2, mul_one]
    exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le

/-- TARGET -/
theorem psiR_laplace (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    ∃ G : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ {z : ℂ | 0 ≤ z.re} ⊆ U ∧ DifferentiableOn ℂ G U ∧
      ∀ z : ℂ, 0 < z.re → G z = ∫ t in Ioi 0,
        (((psiR a (Real.exp t) * Real.exp (-t) - (q.totient : ℝ)⁻¹ : ℝ)) : ℂ) * cexp (-z * t) := by
  refine ⟨fun z ↦ (ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux a (z + 1)
      - (q.totient : ℂ)⁻¹) / (z + 1), {z | z + 1 ∈ auxV q} ∩ {z | z + 1 ≠ 0}, ?_, ?_, ?_, ?_⟩
  · exact ((auxV_open q).preimage (continuous_id.add continuous_const)).inter
      (isOpen_ne_fun (continuous_id.add continuous_const) continuous_const)
  · intro z hz
    have hz0 : 0 ≤ z.re := hz
    have hz' : 1 ≤ (z + 1).re := by simp; linarith
    refine ⟨auxV_sub q hz', ?_⟩
    intro h; have := congrArg Complex.re h; simp at this; linarith
  · intro z hz
    apply DifferentiableAt.differentiableWithinAt
    exact (((aux_diff a hz.1).comp z (differentiableAt_id.add_const 1)).sub_const _).div
      (differentiableAt_id.add_const 1) hz.2
  · intro z hz
    have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
    have hz1 : z + 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hs : (1:ℝ) < (z + 1).re := by simp; linarith
    have heq := ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux ha hs
    simp only at heq
    have hint : ∀ t : ℝ, (((psiR a (Real.exp t) * Real.exp (-t) - (q.totient : ℝ)⁻¹ : ℝ)) : ℂ)
        * cexp (-z * t) = ((psiR a (Real.exp t) : ℂ) * (Real.exp (-t) : ℂ)) * cexp (-z * t)
          - (q.totient : ℂ)⁻¹ * cexp (-z * t) := by
      intro t; push_cast; ring
    simp_rw [hint]
    rw [integral_sub (integrable_main a hz)
      ((integrableOn_exp_mul_complex_Ioi (a := -z) (by simp; linarith) 0).const_mul _),
      laplace_main a hz, integral_const_mul, integral_exp_mul_complex_Ioi (by simp; linarith),
      heq]
    simp only [ofReal_zero, mul_zero, Complex.exp_zero, add_sub_cancel_right]
    field_simp
    ring


lemma h_intInt {P : ℝ → ℝ} (hP : Monotone P) (c a b : ℝ) :
    IntervalIntegrable (fun t => P (Real.exp t) * Real.exp (-t) - c) volume a b := by
  apply IntervalIntegrable.sub _ intervalIntegrable_const
  exact ((hP.comp Real.exp_monotone).intervalIntegrable).mul_continuousOn
    (by fun_prop)

lemma tauber {P : ℝ → ℝ} (hP : Monotone P) {c : ℝ} (hc : 0 < c) {L : ℝ}
    (hI : Tendsto (fun T => ∫ t in (0:ℝ)..T, (P (Real.exp t) * Real.exp (-t) - c)) atTop (𝓝 L)) :
    Tendsto (fun t => P (Real.exp t) * Real.exp (-t)) atTop (𝓝 c) := by
  set h : ℝ → ℝ := fun t => P (Real.exp t) * Real.exp (-t) - c with hh
  have hint : ∀ a b, IntervalIntegrable h volume a b := fun a b => h_intInt hP c a b
  have cauchy : ∀ ε > 0, ∃ T0, ∀ T1 T2, T0 ≤ T1 → T1 ≤ T2 → |∫ t in T1..T2, h t| < ε := by
    intro ε hε
    have := (Metric.tendsto_atTop.1 hI) (ε/2) (by linarith)
    obtain ⟨T0, hT0⟩ := this
    refine ⟨T0, fun T1 T2 h1 h12 => ?_⟩
    have e1 := hT0 T1 h1
    have e2 := hT0 T2 (le_trans h1 h12)
    rw [Real.dist_eq] at e1 e2
    have : ∫ t in T1..T2, h t = (∫ t in (0:ℝ)..T2, h t) - ∫ t in (0:ℝ)..T1, h t := by
      rw [intervalIntegral.integral_interval_sub_left (hint 0 T2) (hint 0 T1)]
    rw [abs_lt] at e1 e2
    rw [this, abs_lt]
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  -- upper
  have upper : ∀ l > 0, ∀ᶠ t in atTop, P (Real.exp t) * Real.exp (-t) < (1 + l) * c := by
    intro l hl
    set δ := Real.log ((1 + l) / (1 + l/2)) with hδ
    have hδpos : 0 < δ := Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)
    have heδ : Real.exp (-δ) = (1 + l/2) / (1 + l) := by
      rw [Real.exp_neg, hδ, Real.exp_log (by positivity), inv_div]
    obtain ⟨T0, hT0⟩ := cauchy (δ * (c * l / 2)) (by positivity)
    rw [eventually_atTop]
    refine ⟨T0, fun t0 ht0 => ?_⟩
    by_contra hcon
    push Not at hcon
    have hP0 : (1 + l) * c * Real.exp t0 ≤ P (Real.exp t0) := by
      have := mul_le_mul_of_nonneg_right hcon (Real.exp_pos t0).le
      have e : P (Real.exp t0) * Real.exp (-t0) * Real.exp t0 = P (Real.exp t0) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      linarith
    have key : ∀ t ∈ Icc t0 (t0 + δ), c * l / 2 ≤ h t := by
      intro t ht
      simp only [hh]
      have h1 : P (Real.exp t0) ≤ P (Real.exp t) := hP (Real.exp_le_exp.2 ht.1)
      have h2 : (1 + l/2) / (1 + l) ≤ Real.exp (t0 - t) := by
        rw [← heδ]; exact Real.exp_le_exp.2 (by linarith [ht.2])
      have h3 : (1 + l) * c * Real.exp (t0 - t) ≤ P (Real.exp t) * Real.exp (-t) := by
        have e : Real.exp (t0 - t) = Real.exp t0 * Real.exp (-t) := by
          rw [← Real.exp_add]; ring_nf
        rw [e, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_trans hP0 h1) (Real.exp_pos _).le
      have h4 : (1 + l) * c * ((1 + l/2) / (1 + l)) ≤ (1 + l) * c * Real.exp (t0 - t) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h5 : (1 + l) * c * ((1 + l/2) / (1 + l)) = c * (1 + l/2) := by
        field_simp
      nlinarith
    have hge : δ * (c * l / 2) ≤ ∫ t in t0..(t0 + δ), h t := by
      have := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hint t0 (t0 + δ)) key
      simp at this; linarith
    have := hT0 t0 (t0 + δ) ht0 (by linarith)
    rw [abs_lt] at this
    linarith [this.2]
  have lower : ∀ l > 0, l < 1 → ∀ᶠ t in atTop, (1 - l) * c < P (Real.exp t) * Real.exp (-t) := by
    intro l hl hl1
    set δ := Real.log ((1 - l/2) / (1 - l)) with hδ
    have hδpos : 0 < δ := Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)
    have heδ : Real.exp δ = (1 - l/2) / (1 - l) := by
      rw [hδ, Real.exp_log (div_pos (by linarith) (by linarith))]
    obtain ⟨T0, hT0⟩ := cauchy (δ * (c * l / 2)) (by positivity)
    rw [eventually_atTop]
    refine ⟨T0 + δ, fun t0 ht0 => ?_⟩
    by_contra hcon
    push Not at hcon
    have hP0 : P (Real.exp t0) ≤ (1 - l) * c * Real.exp t0 := by
      have := mul_le_mul_of_nonneg_right hcon (Real.exp_pos t0).le
      have e : P (Real.exp t0) * Real.exp (-t0) * Real.exp t0 = P (Real.exp t0) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      linarith
    have key : ∀ t ∈ Icc (t0 - δ) t0, h t ≤ - (c * l / 2) := by
      intro t ht
      simp only [hh]
      have h1 : P (Real.exp t) ≤ P (Real.exp t0) := hP (Real.exp_le_exp.2 ht.2)
      have h2 : Real.exp (t0 - t) ≤ (1 - l/2) / (1 - l) := by
        rw [← heδ]; exact Real.exp_le_exp.2 (by linarith [ht.1])
      have h3 : P (Real.exp t) * Real.exp (-t) ≤ (1 - l) * c * Real.exp (t0 - t) := by
        have e : Real.exp (t0 - t) = Real.exp t0 * Real.exp (-t) := by
          rw [← Real.exp_add]; ring_nf
        rw [e, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_trans h1 hP0) (Real.exp_pos _).le
      have h4 : (1 - l) * c * Real.exp (t0 - t) ≤ (1 - l) * c * ((1 - l/2) / (1 - l)) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (by linarith) hc.le)
      have h5 : (1 - l) * c * ((1 - l/2) / (1 - l)) = c * (1 - l/2) := by
        have : (1 - l) ≠ 0 := by linarith
        field_simp
      nlinarith
    have hle : ∫ t in (t0 - δ)..t0, h t ≤ δ * (- (c * l / 2)) := by
      have := intervalIntegral.integral_mono_on (by linarith) (hint (t0 - δ) t0)
        intervalIntegrable_const key
      simp at this; linarith
    have := hT0 (t0 - δ) t0 (by linarith) (by linarith)
    rw [abs_lt] at this
    linarith [this.1]
  rw [tendsto_order]
  constructor
  · intro a ha
    set l := min ((c - a) / c) (1/2) with hl
    have hlpos : 0 < l := lt_min (div_pos (by linarith) hc) (by norm_num)
    have hl1 : l < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hla : a ≤ (1 - l) * c := by
      have : l * c ≤ c - a := by
        have := mul_le_mul_of_nonneg_right (min_le_left ((c - a) / c) (1/2)) hc.le
        rwa [div_mul_cancel₀ _ hc.ne'] at this
      nlinarith
    filter_upwards [lower l hlpos hl1] with t ht
    linarith
  · intro b hb
    have hlpos : 0 < (b - c) / c := div_pos (by linarith) hc
    filter_upwards [upper _ hlpos] with t ht
    have : (1 + (b - c) / c) * c = b := by field_simp; ring
    linarith

/-- TARGET -/
theorem psiR_tendsto (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    Tendsto (fun x : ℝ => psiR a x / x) atTop (𝓝 ((q.totient : ℝ)⁻¹)) := by
  obtain ⟨G, U, hU, hUc, hG, hGf⟩ := psiR_laplace q a ha
  set c : ℝ := (q.totient : ℝ)⁻¹ with hcdef
  have hc : 0 < c := by
    rw [hcdef]; exact inv_pos.2 (by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q)))
  set h : ℝ → ℝ := fun t => psiR a (Real.exp t) * Real.exp (-t) - c with hh
  have hmeas : Measurable h := by
    have : Measurable (fun t => psiR a (Real.exp t)) :=
      ((psiR_mono a).comp Real.exp_monotone).measurable
    exact (this.mul (by fun_prop)).sub measurable_const
  have hbd : ∀ t, ‖((h t : ℝ) : ℂ)‖ ≤ (Real.log 4 + 4) + c := by
    intro t
    rw [Complex.norm_real, Real.norm_eq_abs, hh]
    have e1 := psiR_le a (Real.exp_pos t).le
    have e0 := psiR_nonneg a (Real.exp t)
    have hm : (Real.log 4 + 4) * Real.exp t * Real.exp (-t) = Real.log 4 + 4 := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hpos := Real.exp_pos (-t)
    have u1 : psiR a (Real.exp t) * Real.exp (-t) ≤ Real.log 4 + 4 := by
      rw [← hm]; exact mul_le_mul_of_nonneg_right e1 hpos.le
    have u0 : 0 ≤ psiR a (Real.exp t) * Real.exp (-t) := mul_nonneg e0 hpos.le
    rw [abs_le]; constructor <;> linarith
  have hN := newman (f := fun t => ((h t : ℝ) : ℂ))
    (Complex.measurable_ofReal.comp hmeas).aestronglyMeasurable hbd hU hUc hG hGf
  have hR : Tendsto (fun T => ∫ t in (0:ℝ)..T, h t) atTop (𝓝 (G 0).re) := by
    have := (Complex.continuous_re.tendsto _).comp hN
    refine this.congr (fun T => ?_)
    simp only [Function.comp_apply]
    rw [intervalIntegral.integral_ofReal, Complex.ofReal_re]
  have hT := tauber (psiR_mono a) hc hR
  have := hT.comp Real.tendsto_log_atTop
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp_apply]
  rw [Real.exp_neg, Real.exp_log hx, div_eq_mul_inv]


lemma primesR_eq {q : ℕ} (a : ZMod q) (n : ℕ) :
    primesR a n = (Finset.Icc 1 n).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a) := by
  ext p
  simp only [primesR, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2.one_lt.le, by omega⟩, h2, h3⟩
  · rintro ⟨⟨h1, h1'⟩, h2, h3⟩; exact ⟨by omega, h2, h3⟩

lemma psiR_nat {q : ℕ} (a : ZMod q) (n : ℕ) :
    psiR a n = ∑ m ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt.residueClass a m := by
  simp [psiR]

lemma thetaR_psiR {q : ℕ} (a : ZMod q) (n : ℕ) :
    ∑ p ∈ primesR a n, Real.log p ≤ psiR a n ∧
    psiR a n ≤ ∑ p ∈ primesR a n, Real.log p + (Chebyshev.psi n - Chebyshev.theta n) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) Nat.Prime
    (fun m => ArithmeticFunction.vonMangoldt.residueClass a m)
  have hff : (Finset.Icc 1 n).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a)
      = ((Finset.Icc 1 n).filter Nat.Prime).filter (fun p : ℕ => (p : ZMod q) = a) := by
    rw [Finset.filter_filter]
  have hprime : ∑ m ∈ (Finset.Icc 1 n).filter Nat.Prime,
      ArithmeticFunction.vonMangoldt.residueClass a m = ∑ p ∈ primesR a n, Real.log p := by
    rw [primesR_eq, hff]
    conv_rhs => rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mem_filter] at hm
    simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply,
      Set.mem_ofPred_eq]
    split_ifs with h
    · exact ArithmeticFunction.vonMangoldt_apply_prime hm.2
    · rfl
  have hnp0 : 0 ≤ ∑ m ∈ (Finset.Icc 1 n).filter (fun m => ¬ m.Prime),
      ArithmeticFunction.vonMangoldt.residueClass a m :=
    Finset.sum_nonneg (fun m _ => ArithmeticFunction.vonMangoldt.residueClass_nonneg a m)
  have hnp : ∑ m ∈ (Finset.Icc 1 n).filter (fun m => ¬ m.Prime),
      ArithmeticFunction.vonMangoldt.residueClass a m
        ≤ Chebyshev.psi n - Chebyshev.theta n := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    have : Finset.Icc 1 n = Finset.Ioc 0 n := by ext; simp; omega
    rw [this]
    exact Finset.sum_le_sum (fun m _ => ArithmeticFunction.vonMangoldt.residueClass_le a m)
  rw [psiR_nat, ← hsplit, hprime]
  constructor <;> linarith

lemma card_large {S : Finset ℕ} (hS : ∀ p ∈ S, 1 ≤ p) {y : ℝ} (hy : 1 ≤ y) :
    Real.log y * ((S.card : ℝ) - y - 1) ≤ ∑ p ∈ S, Real.log p := by
  have hly : 0 ≤ Real.log y := Real.log_nonneg hy
  set T := S.filter (fun p : ℕ => y < (p : ℝ)) with hTdef
  have hsmall : ((S.filter (fun p : ℕ => ¬ y < (p : ℝ))).card : ℝ) ≤ y + 1 := by
    have hsub : S.filter (fun p : ℕ => ¬ y < (p : ℝ)) ⊆ Finset.range (⌊y⌋₊ + 1) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Nat.le_floor (not_lt.mp hp.2)
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    have h2 : ((⌊y⌋₊ + 1 : ℕ) : ℝ) ≤ y + 1 := by
      push_cast; linarith [Nat.floor_le (by linarith : (0:ℝ) ≤ y)]
    calc _ ≤ ((⌊y⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast this
      _ ≤ _ := h2
  have hcard : (S.card : ℝ) = T.card + (S.filter (fun p : ℕ => ¬ y < (p : ℝ))).card := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := S) (fun p : ℕ => y < (p:ℝ))).symm
  have hT : (T.card : ℝ) * Real.log y ≤ ∑ p ∈ T, Real.log p := by
    have := Finset.card_nsmul_le_sum T (fun p : ℕ => Real.log (p:ℝ)) (Real.log y) (fun p hp => by
      rw [hTdef, Finset.mem_filter] at hp
      exact Real.log_le_log (by linarith) hp.2.le)
    simpa [nsmul_eq_mul] using this
  have hTS : ∑ p ∈ T, Real.log p ≤ ∑ p ∈ S, Real.log p := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro p hp _
    exact Real.log_nonneg (by exact_mod_cast hS p hp)
  have := mul_nonneg hly (by linarith : (0:ℝ) ≤ y + 1 - (S.filter (fun p : ℕ => ¬ y < (p : ℝ))).card)
  rw [hcard]
  nlinarith

lemma thetaR_le {q : ℕ} (a : ZMod q) (n : ℕ) :
    ∑ p ∈ primesR a n, Real.log p ≤ (primesR a n).card * Real.log n := by
  have := Finset.sum_le_card_nsmul (primesR a n) (fun p => Real.log (p:ℝ)) (Real.log n)
    (fun p hp => by
      simp only [primesR, Finset.mem_filter, Finset.mem_range] at hp
      exact Real.log_le_log (by exact_mod_cast hp.2.1.pos) (by exact_mod_cast (by omega : p ≤ n)))
  simpa [nsmul_eq_mul] using this

/-- TARGET -/
theorem primesR_tendsto (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    Tendsto (fun n : ℕ => ((primesR a n).card : ℝ) * Real.log n / n) atTop
      (𝓝 ((q.totient : ℝ)⁻¹)) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hpsi : Tendsto (fun n : ℕ => psiR a n / n) atTop (𝓝 ((q.totient : ℝ)⁻¹)) :=
    (psiR_tendsto q a ha).comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsq : Tendsto (fun n : ℕ => C / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hLn : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using this
  have hL2n : Tendsto (fun n : ℕ => Real.log n ^ 2 / n) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using this
  have hllL : Tendsto (fun n : ℕ => Real.log (Real.log n) / Real.log n) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hlog
    simpa [Function.comp_def] using this
  have hinvL : Tendsto (fun n : ℕ => (Real.log n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog
  have hlow : Tendsto (fun n : ℕ => psiR a n / n - C / Real.sqrt n) atTop
      (𝓝 ((q.totient : ℝ)⁻¹)) := by
    simpa using hpsi.sub hsq
  have hup : Tendsto (fun n : ℕ => psiR a n / n / (1 - 2 * (Real.log (Real.log n) / Real.log n))
      + (Real.log n)⁻¹ + Real.log n / n) atTop (𝓝 ((q.totient : ℝ)⁻¹)) := by
    have h1 : Tendsto (fun n : ℕ => 1 - 2 * (Real.log (Real.log n) / Real.log n)) atTop
        (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (hllL.const_mul 2)
    have := ((hpsi.div h1 one_ne_zero).add hinvL).add hLn
    simpa using this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
    have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
    obtain ⟨h1, h2⟩ := thetaR_psiR a n
    have h3 := thetaR_le a n
    have h4 := hC n
    have he : psiR a n / n - C / Real.sqrt n = (psiR a n - C * Real.sqrt n) / n := by
      rw [sub_div]
      congr 1
      rw [eq_div_iff hn0.ne']
      field_simp
      rw [Real.sq_sqrt hn0.le]
    rw [he]
    apply div_le_div_of_nonneg_right _ hn0.le
    linarith
  · filter_upwards [eventually_ge_atTop 3, hL2n.eventually (gt_mem_nhds one_pos)] with n hn hn2
    have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hL2 : Real.log n ^ 2 < n := by rwa [div_lt_one hn0] at hn2
    set L := Real.log n with hLdef
    set y : ℝ := n / L ^ 2 with hydef
    have hy1 : 1 < y := by rw [hydef, lt_div_iff₀ (by positivity)]; linarith
    have hly : Real.log y = L - 2 * Real.log L := by
      rw [hydef, Real.log_div hn0.ne' (by positivity), Real.log_pow]; push_cast; ring
    have hlypos : 0 < Real.log y := Real.log_pos hy1
    have hS : ∀ p ∈ primesR a n, 1 ≤ p := by
      intro p hp
      simp only [primesR, Finset.mem_filter] at hp
      exact hp.2.1.one_lt.le
    have hc := card_large hS hy1.le
    obtain ⟨h1, h2⟩ := thetaR_psiR a n
    have hE : ((primesR a n).card : ℝ) ≤ psiR a n / Real.log y + y + 1 := by
      have : ((primesR a n).card : ℝ) - y - 1 ≤ psiR a n / Real.log y := by
        rw [le_div_iff₀ hlypos]; linarith
      linarith
    have hrw : 1 - 2 * (Real.log L / L) = Real.log y / L := by
      rw [hly]; field_simp
    rw [hrw]
    calc ((primesR a n).card : ℝ) * L / n ≤ (psiR a n / Real.log y + y + 1) * L / n := by
          gcongr
      _ = _ := by
          rw [hydef]
          field_simp

/-- TARGET -/
theorem primesR_ratio (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    Tendsto (fun n : ℕ => ((primesR a n).card : ℝ) / ((OMA.S_mo_208184.primesThrough n).card : ℝ))
      atTop (𝓝 ((q.totient : ℝ)⁻¹)) := by
  have h1 := primesR_tendsto 1 (0 : ZMod 1) (isUnit_of_subsingleton _)
  have hP : ∀ n, primesR (0 : ZMod 1) n = OMA.S_mo_208184.primesThrough n := by
    intro n; ext p
    simp [primesR, OMA.S_mo_208184.primesThrough, Subsingleton.elim ((p : ZMod 1)) 0]
  simp only [hP, Nat.totient_one, Nat.cast_one, inv_one] at h1
  have := (primesR_tendsto q a ha).div h1 one_ne_zero
  rw [div_one] at this
  apply this.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  simp only [Pi.div_apply]
  have hc : Real.log n / n ≠ 0 := by positivity
  rw [← mul_div_mul_right ((primesR a n).card : ℝ) _ hc]
  ring


lemma jsz_odd_val (m : ℕ) (hm : 0 < m) (hsq : ¬ IsSquare m) :
    ∃ p : ℕ, p.Prime ∧ Odd (m.factorization p) := by
  obtain ⟨t, s, ht, hs, rfl, hsf⟩ := Nat.sq_mul_squarefree_of_pos hm
  have ht1 : t ≠ 1 := by
    rintro rfl; exact hsq ⟨s, by ring⟩
  obtain ⟨p, hp, hpt⟩ := Nat.exists_prime_and_dvd ht1
  refine ⟨p, hp, ?_⟩
  rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_pow]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [Nat.factorization_eq_one_of_squarefree hsf hp hpt]
  exact ⟨s.factorization p, by ring⟩

lemma jsz_nonres_odd (m : ℕ) (hm : 0 < m) (hodd : Odd m) (hsq : ¬ IsSquare m) :
    ∃ c : ℕ, jacobiSym (c : ℤ) m = -1 := by
  obtain ⟨p, hp, hv⟩ := jsz_odd_val m hm hsq
  have hm0 : m ≠ 0 := hm.ne'
  have hpm : p ∣ m := Nat.dvd_of_factorization_pos (by intro h; rw [h] at hv; simp at hv)
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpm)
  haveI : Fact p.Prime := ⟨hp⟩
  set v := m.factorization p
  set u := m / p ^ v with hu
  have hmu : p ^ v * u = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hcop : Nat.Coprime (p ^ v) u := Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hp hm0)
  have hu0 : u ≠ 0 := by rintro h; rw [h] at hmu; simp at hmu; omega
  have hpv0 : p ^ v ≠ 0 := pow_ne_zero _ hp.ne_zero
  obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hp2)
  obtain ⟨c, hc1, hc2⟩ := Nat.chineseRemainder hcop x.val 1
  refine ⟨c, ?_⟩
  rw [← hmu, jacobiSym.mul_right' _ hpv0 hu0, jacobiSym.pow_right]
  have hcp : c ≡ x.val [MOD p] := Nat.ModEq.of_dvd (dvd_pow_self p (by rintro h; rw [h] at hv; simp at hv)) hc1
  have e1 : jacobiSym (c : ℤ) p = -1 := by
    rw [jacobiSym.mod_left' (a₂ := ((x.val : ℕ) : ℤ))]
    · rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
      simpa using hx
    · rw [← Int.natCast_mod, ← Int.natCast_mod, hcp]
  have e2 : jacobiSym (c : ℤ) u = 1 := by
    rw [jacobiSym.mod_left' (a₂ := ((1 : ℕ) : ℤ))]
    · simp [jacobiSym.one_left]
    · rw [← Int.natCast_mod, ← Int.natCast_mod, hc2]
  rw [e1, e2, hv.neg_one_pow]; norm_num

lemma jsz_exists (a : ℕ) (ha : 0 < a) (hsq : ¬ IsSquare a) :
    ∃ b : ℕ, Odd b ∧ jacobiSym (a : ℤ) b = -1 := by
  obtain ⟨e, m, hmodd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd ha.ne'
  have hm0 : 0 < m := hmodd.pos
  have hco : Nat.Coprime 8 m := by
    have : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hmodd
    simpa using Nat.Coprime.pow_left 3 this
  have split : ∀ b : ℕ, Odd b → b % 4 = 1 →
      jacobiSym ((2 ^ e * m : ℕ) : ℤ) b = jacobiSym 2 b ^ e * jacobiSym (b : ℤ) m := by
    intro b hb hb4
    push_cast
    rw [jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym.quadratic_reciprocity_one_mod_four hb4 hmodd]
  by_cases hm : IsSquare m
  · have he : Odd e := by
      by_contra h
      rw [Nat.not_odd_iff_even] at h
      obtain ⟨k, rfl⟩ := h
      obtain ⟨r, rfl⟩ := hm
      exact hsq ⟨2 ^ k * r, by ring⟩
    obtain ⟨b, hb1, hb2⟩ := Nat.chineseRemainder hco 5 1
    have hb8 : b % 8 = 5 := hb1
    have hbodd : Odd b := by rw [Nat.odd_iff]; omega
    refine ⟨b, hbodd, ?_⟩
    rw [split b hbodd (by omega), jacobiSym.at_two hbodd]
    have h1 : ((b : ℕ) : ZMod 8) = ((5 : ℕ) : ZMod 8) := by
      rw [ZMod.natCast_eq_natCast_iff']; exact hb8
    have e2 : jacobiSym (b : ℤ) m = 1 := by
      rw [jacobiSym.mod_left' (a₂ := ((1 : ℕ) : ℤ))]
      · simp [jacobiSym.one_left]
      · rw [← Int.natCast_mod, ← Int.natCast_mod, hb2]
    rw [h1, e2, show ZMod.χ₈ ((5 : ℕ) : ZMod 8) = -1 by decide, he.neg_one_pow]; norm_num
  · obtain ⟨c, hc⟩ := jsz_nonres_odd m hm0 hmodd hm
    obtain ⟨b, hb1, hb2⟩ := Nat.chineseRemainder hco 1 c
    have hb8 : b % 8 = 1 := hb1
    have hbodd : Odd b := by rw [Nat.odd_iff]; omega
    refine ⟨b, hbodd, ?_⟩
    rw [split b hbodd (by omega), jacobiSym.at_two hbodd]
    have h1 : ((b : ℕ) : ZMod 8) = 1 := by
      rw [show (1 : ZMod 8) = ((1 : ℕ) : ZMod 8) by simp, ZMod.natCast_eq_natCast_iff']; exact hb8
    have e2 : jacobiSym (b : ℤ) m = -1 := by
      rw [jacobiSym.mod_left' (a₂ := ((c : ℕ) : ℤ))]
      · exact hc
      · rw [← Int.natCast_mod, ← Int.natCast_mod, hb2]
    rw [h1, e2, map_one, one_pow]; norm_num

theorem jacobi_sum_zero (a : ℕ) (ha : 0 < a) (hsq : ¬ IsSquare a) :
    ∑ r ∈ (Finset.range (4 * a)).filter Odd, jacobiSym (a : ℤ) r = 0 := by
  obtain ⟨b, hbodd, hb⟩ := jsz_exists a ha hsq
  have hb0 : b ≠ 0 := by rintro rfl; simp at hbodd
  have hcop : Nat.Coprime b a := by
    have : NeZero b := ⟨hb0⟩
    by_contra h
    have : jacobiSym (a : ℤ) b = 0 := by
      rw [jacobiSym.eq_zero_iff_not_coprime]
      rw [Int.gcd_natCast_natCast]; rw [Nat.gcd_comm]; exact h
    rw [this] at hb; norm_num at hb
  set N := 4 * a with hN
  have hcopN : Nat.Coprime b N := by
    apply Nat.Coprime.mul_right _ hcop
    have : Nat.Coprime b 2 := Nat.coprime_two_right.mpr hbodd
    have := Nat.Coprime.pow_right 2 this
    simpa using this
  obtain ⟨b', -, hbb'⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcopN (by omega)
  have oddmod : ∀ x, Odd x → Odd (x % N) := by
    intro x hx
    have h1 := Nat.mod_add_div x N
    have h2 : N * (x / N) = 4 * (a * (x / N)) := by rw [hN]; ring
    rw [Nat.odd_iff] at hx ⊢
    omega
  set S := ∑ r ∈ (Finset.range N).filter Odd, jacobiSym (a : ℤ) r
  have key : S = jacobiSym (a : ℤ) b * S := by
    rw [Finset.mul_sum]
    symm
    apply Finset.sum_nbij' (fun r => (b * r) % N) (fun r => (b' * r) % N)
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
      exact ⟨Nat.mod_lt _ (by omega), oddmod _ (hbodd.mul hr.2)⟩
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
      have hb'odd : Odd b' := by
        by_contra h
        rw [Nat.not_odd_iff_even] at h
        have : Even (b * b' % N) := by
          have h1 := Nat.mod_add_div (b * b') N
          obtain ⟨k, hk⟩ := h
          rw [Nat.even_iff]
          have h2 : N * (b * b' / N) = 4 * (a * (b * b' / N)) := by rw [hN]; ring
          have h3 : b * b' = 2 * (b * k) := by rw [hk]; ring
          omega
        rw [hbb'] at this; simp at this
      exact ⟨Nat.mod_lt _ (by omega), oddmod _ (hb'odd.mul hr.2)⟩
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      show b' * (b * r % N) % N = r
      rw [Nat.mul_mod_mod, ← mul_assoc, mul_comm b' b, Nat.mul_mod, hbb', one_mul,
        Nat.mod_mod, Nat.mod_eq_of_lt hr.1]
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      show b * (b' * r % N) % N = r
      rw [Nat.mul_mod_mod, ← mul_assoc, Nat.mul_mod, hbb', one_mul,
        Nat.mod_mod, Nat.mod_eq_of_lt hr.1]
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      rw [← jacobiSym.mod_right' a (hbodd.mul hr.2)]
      rw [jacobiSym.mul_right' _ hb0 (by rintro rfl; simp at hr)]
  rw [hb] at key
  linarith



lemma isSquare_iff_even_fact (n : ℕ) (hn : n ≠ 0) :
    IsSquare n ↔ ∀ p, Even (n.factorization p) := by
  constructor
  · rintro ⟨r, rfl⟩ p
    have hr : r ≠ 0 := by rintro rfl; simp at hn
    rw [Nat.factorization_mul hr hr]
    simp
  · intro h
    refine ⟨n.factorization.prod (fun p k => p ^ (k / 2)), ?_⟩
    rw [← Finsupp.prod_mul]
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    apply Finsupp.prod_congr
    intro p _
    rw [← pow_add]
    congr 1
    obtain ⟨m, hm⟩ := h p
    omega

lemma alt_sum (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), ((-1 : ℝ) ^ j) = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hk : Even k
    · have : ¬ Even (k+1) := by simpa [Nat.even_add_one] using hk
      rw [if_pos hk, if_neg this]
      rw [pow_succ, hk.neg_one_pow]; ring
    · have : Even (k+1) := by simpa [Nat.even_add_one] using hk
      rw [if_neg hk, if_pos this, this.neg_one_pow]; ring

lemma liouville_sum_aux (a : ℕ) (ha : a ≠ 0) :
    ∑ d ∈ a.divisors, (ArithmeticFunction.liouville d : ℝ)
      = a.factorization.prod (fun _ k => if Even k then (1:ℝ) else 0) := by
  set G : ArithmeticFunction ℝ :=
    (ArithmeticFunction.liouville : ArithmeticFunction ℝ) * ArithmeticFunction.zeta with hG
  have hGm : G.IsMultiplicative :=
    (ArithmeticFunction.isMultiplicative_liouville.intCast).mul
      ArithmeticFunction.isMultiplicative_zeta.natCast
  have hGa : ∀ n, G n = ∑ d ∈ n.divisors, (ArithmeticFunction.liouville d : ℝ) := by
    intro n
    rw [hG, ArithmeticFunction.coe_mul_zeta_apply]
    simp [ArithmeticFunction.intCoe_apply]
  rw [← hGa, hGm.multiplicative_factorization G ha]
  apply Finsupp.prod_congr
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
  rw [hGa, Nat.sum_divisors_prime_pow hpp, ← alt_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [ArithmeticFunction.liouville_apply (pow_ne_zero _ hpp.ne_zero),
    ArithmeticFunction.cardFactors_apply_prime_pow hpp]
  simp

/-- TARGET -/
theorem liouville_sum (a : ℕ) (ha : 0 < a) :
    ∑ d ∈ a.divisors, (ArithmeticFunction.liouville d : ℝ) = if IsSquare a then 1 else 0 := by
  have ha' : a ≠ 0 := ha.ne'
  rw [liouville_sum_aux a ha', Finsupp.prod, Finset.prod_boole]
  congr 1
  apply propext
  rw [isSquare_iff_even_fact a ha']
  constructor
  · intro h p
    by_cases hp : p ∈ a.factorization.support
    · exact h p hp
    · rw [Finsupp.notMem_support_iff.mp hp]; exact Even.zero
  · intro h p _; exact h p

/-- TARGET -/
theorem moebius_square (a : ℕ) (ha : 0 < a) :
    ∑ d ∈ a.divisors, (ArithmeticFunction.moebius (a / d) : ℝ) * (if IsSquare d then 1 else 0)
      = (ArithmeticFunction.liouville a : ℝ) := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ)
    (f := fun n => (ArithmeticFunction.liouville n : ℝ))
    (g := fun n => if IsSquare n then 1 else 0)).mp (fun n hn => liouville_sum n hn) a ha
  rw [← h, Nat.sum_divisorsAntidiagonal' (fun i j =>
    (ArithmeticFunction.moebius i : ℝ) * (if IsSquare j then 1 else 0))]


lemma card_tendsto :
    Tendsto (fun n => ((OMA.S_mo_208184.primesThrough n).card : ℝ)) atTop atTop := by
  have h : ∀ n, (OMA.S_mo_208184.primesThrough n).card = Nat.primeCounting n := by
    intro n
    have : OMA.S_mo_208184.primesThrough n = Nat.primesBelow (n + 1) := by
      ext p; simp [OMA.S_mo_208184.primesThrough, Nat.mem_primesBelow]
    rw [this, Nat.primesBelow_card_eq_primeCounting', Nat.primeCounting_eq_primeCounting'_succ]
  simp_rw [h]
  exact tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting

lemma decomp (a : ℕ) (ha : 0 < a) (n : ℕ) :
    (∑ p ∈ (OMA.S_mo_208184.primesThrough n).filter (fun p => 2 < p), (jacobiSym (a : ℤ) p : ℝ))
      = ∑ r ∈ (Finset.range (4 * a)).filter Odd,
          (jacobiSym (a : ℤ) r : ℝ) * ((primesR (r : ZMod (4 * a)) n).card : ℝ) := by
  have hmap : ∀ p ∈ (OMA.S_mo_208184.primesThrough n).filter (fun p => 2 < p),
      p % (4 * a) ∈ (Finset.range (4 * a)).filter Odd := by
    intro p hp
    simp only [OMA.S_mo_208184.primesThrough, Finset.mem_filter, Finset.mem_range] at hp
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    have hodd : Odd p := hp.1.2.odd_of_ne_two (by omega)
    rw [Nat.odd_iff, Nat.mod_mod_of_dvd _ ⟨2 * a, by ring⟩]; exact Nat.odd_iff.mp hodd
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro r hr
  simp only [Finset.mem_filter, Finset.mem_range] at hr
  have hfib : ((OMA.S_mo_208184.primesThrough n).filter (fun p => 2 < p)).filter
      (fun p => p % (4 * a) = r) = primesR (r : ZMod (4 * a)) n := by
    ext p
    simp only [OMA.S_mo_208184.primesThrough, primesR, Finset.mem_filter, Finset.mem_range,
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr.1]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, _⟩, h4⟩; exact ⟨h1, h2, h4⟩
    · rintro ⟨h1, h2, h4⟩
      refine ⟨⟨⟨h1, h2⟩, ?_⟩, h4⟩
      rcases h2.eq_two_or_odd' with h | h
      · subst h
        rw [Nat.mod_eq_of_lt (by omega)] at h4
        subst h4; exact absurd hr.2 (by decide)
      · rcases h with ⟨k, hk⟩
        have := h2.two_le
        omega
  rw [hfib, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [primesR, Finset.mem_filter, Finset.mem_range] at hp
  have hpr := hp.2.2
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr.1] at hpr
  have hodd : Odd p := by
    rcases hp.2.1.eq_two_or_odd' with h | h
    · subst h
      rw [Nat.mod_eq_of_lt (by omega)] at hpr
      subst hpr; exact absurd hr.2 (by decide)
    · exact h
  rw [jacobiSym.mod_right' a hodd, hpr]
  simp

lemma la_eq (a : ℕ) (ha : 0 < a) (n : ℕ) :
    OMA.S_mo_208184.legendreAverage a n = ∑ r ∈ (Finset.range (4 * a)).filter Odd,
      (jacobiSym (a : ℤ) r : ℝ) * (((primesR (r : ZMod (4 * a)) n).card : ℝ) /
        ((OMA.S_mo_208184.primesThrough n).card : ℝ)) := by
  rw [OMA.S_mo_208184.legendreAverage, decomp a ha n, Finset.sum_div]
  simp_rw [mul_div_assoc]

/-- TARGET -/
theorem limit_square (a : ℕ) (ha : 0 < a) (hsq : IsSquare a) :
    Tendsto (OMA.S_mo_208184.legendreAverage a) atTop (𝓝 1) := by
  obtain ⟨m, hm⟩ := hsq
  set PT := OMA.S_mo_208184.primesThrough
  let f : ℕ → ℝ := fun p => (if 2 < p then (jacobiSym (a : ℤ) p : ℝ) else 0) - 1
  have hf0 : ∀ p, p.Prime → a + 2 < p → f p = 0 := by
    intro p hp hlt
    have hJ : jacobiSym (a : ℤ) p = 1 := by
      have : (a : ℤ) = (m : ℤ) ^ 2 := by rw [hm]; push_cast; ring
      rw [this]
      apply jacobiSym.sq_one'
      rw [Int.gcd_natCast_natCast]
      have hcop : Nat.Coprime p a :=
        (Nat.Prime.coprime_iff_not_dvd hp).mpr
          (fun h => absurd (Nat.le_of_dvd ha h) (by omega))
      have : Nat.Coprime (m * m) p := hm ▸ hcop.symm
      exact Nat.Coprime.coprime_dvd_left (dvd_mul_right m m) this
    simp [f, hJ, show 2 < p by omega]
  have hfb : ∀ p, |f p| ≤ 2 := by
    intro p
    simp only [f]
    have h1 := jacobiSym.trichotomy (a : ℤ) p
    split_ifs
    · rcases h1 with h | h | h <;> rw [h] <;> norm_num [abs_le]
    · norm_num
  have hD : ∀ n, |∑ p ∈ PT n, f p| ≤ 2 * (a + 3) := by
    intro n
    have hsub : ∑ p ∈ PT n, f p = ∑ p ∈ (PT n).filter (fun p => p ≤ a + 2), f p := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p hp
      simp only [PT, OMA.S_mo_208184.primesThrough, Finset.mem_filter] at hp
      split_ifs with h
      · rfl
      · exact hf0 p hp.2 (by omega)
    rw [hsub]
    calc |∑ p ∈ (PT n).filter (fun p => p ≤ a + 2), f p|
        ≤ ∑ p ∈ (PT n).filter (fun p => p ≤ a + 2), |f p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ Finset.range (a + 3), 2 := by
          apply le_trans (Finset.sum_le_sum (fun p _ => hfb p))
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            simp only [Finset.mem_filter] at hp
            simp only [Finset.mem_range]; omega
          · intros; norm_num
      _ = 2 * (a + 3) := by simp; ring
  have hnum : ∀ n, (∑ p ∈ (PT n).filter (fun p => 2 < p), (jacobiSym (a : ℤ) p : ℝ))
      = ((PT n).card : ℝ) + ∑ p ∈ PT n, f p := by
    intro n
    simp only [f, Finset.sum_sub_distrib, Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_one]
    ring
  have heq : ∀ n, OMA.S_mo_208184.legendreAverage a n =
      1 + (if (PT n).card = 0 then -1 else 0) + (∑ p ∈ PT n, f p) / ((PT n).card : ℝ) := by
    intro n
    rw [OMA.S_mo_208184.legendreAverage, hnum, add_div]
    split_ifs with h
    · have h0 : ((PT n).card : ℝ) = 0 := by exact_mod_cast h
      simp only [PT] at h0
      simp only [PT, h0, div_zero, if_pos h]; ring
    · rw [div_self (by exact_mod_cast h)]; ring
  have hct := card_tendsto
  have hev : ∀ᶠ n in atTop, (PT n).card ≠ 0 := by
    have := hct.eventually_gt_atTop 0
    filter_upwards [this] with n hn
    exact_mod_cast hn.ne'
  have h2 : Tendsto (fun n => (∑ p ∈ PT n, f p) / ((PT n).card : ℝ)) atTop (𝓝 0) := by
    have hc : Tendsto (fun n => (2 * ((a : ℝ) + 3)) / ((PT n).card : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hct
    apply squeeze_zero_norm _ hc
    intro n
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast hD n
  have h1 : Tendsto (fun n => (1 : ℝ) + (if (PT n).card = 0 then -1 else 0)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hev] with n hn
    simp [hn]
  have := h1.add h2
  rw [add_zero] at this
  exact this.congr (fun n => (heq n).symm)

/-- TARGET -/
theorem limit_nonsquare (a : ℕ) (ha : 0 < a) (hsq : ¬ IsSquare a) :
    Tendsto (OMA.S_mo_208184.legendreAverage a) atTop (𝓝 0) := by
  have : NeZero (4 * a) := ⟨by omega⟩
  have hlim : (0 : ℝ) = ∑ r ∈ (Finset.range (4 * a)).filter Odd,
      (jacobiSym (a : ℤ) r : ℝ) * (((4 * a).totient : ℝ)⁻¹) := by
    rw [← Finset.sum_mul]
    have := congrArg (fun z : ℤ => (z : ℝ)) (jacobi_sum_zero a ha hsq)
    push_cast at this
    rw [this, zero_mul]
  rw [hlim]
  have heq : OMA.S_mo_208184.legendreAverage a = fun n => ∑ r ∈ (Finset.range (4 * a)).filter Odd,
      (jacobiSym (a : ℤ) r : ℝ) * (((primesR (r : ZMod (4 * a)) n).card : ℝ) /
        ((OMA.S_mo_208184.primesThrough n).card : ℝ)) := funext (la_eq a ha)
  rw [heq]
  apply tendsto_finsetSum
  intro r hr
  simp only [Finset.mem_filter, Finset.mem_range] at hr
  by_cases hJ : jacobiSym (a : ℤ) r = 0
  · simp [hJ]
  · apply Tendsto.const_mul
    apply primesR_ratio
    rw [ZMod.isUnit_iff_coprime]
    have hr0 : r ≠ 0 := by rintro rfl; exact absurd hr.2 (by decide)
    have : NeZero r := ⟨hr0⟩
    rw [jacobiSym.eq_zero_iff_not_coprime, not_not] at hJ
    have hca : Nat.Coprime r a := by
      rw [Nat.coprime_comm]
      have := hJ
      rw [Int.gcd_natCast_natCast] at this
      exact this
    have hc4 : Nat.Coprime r 4 := by
      have : Nat.Coprime r (2 ^ 2) :=
        Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hr.2)
      simpa using this
    exact Nat.Coprime.mul_right hc4 hca


end OMA.P


theorem OMA.solution : type_of% @OMA.S_mo_208184.main := by
  intro a ha
  refine ⟨?_, ?_⟩
  · rw [OMA.P.liouville_sum a ha]
    by_cases h : IsSquare a
    · simpa [h] using OMA.P.limit_square a ha h
    · simpa [h] using OMA.P.limit_nonsquare a ha h
  · rw [← OMA.P.moebius_square a ha]
    apply tendsto_finset_sum
    intro d hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have : Tendsto (OMA.S_mo_208184.legendreAverage d) atTop (𝓝 (if IsSquare d then 1 else 0)) := by
      by_cases h : IsSquare d
      · simpa [h] using OMA.P.limit_square d hd0 h
      · simpa [h] using OMA.P.limit_nonsquare d hd0 h
    exact this.const_mul _
