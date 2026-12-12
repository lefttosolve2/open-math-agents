import OMAStatements.S_mo_384371
open Real Set MeasureTheory
namespace OMA.S_mo_384371
noncomputable section

private lemma moments {v : ℝ} (hv : 0 < v) :
    Integrable (gibbs v) area ∧ (∫ z, gibbs v z ∂area) = 1 ∧
    Integrable (fun z => z.1 * gibbs v z) area ∧
    (∫ z, z.1 * gibbs v z ∂area) = v := by
  have h := one_div_pos.mpr hv
  have h0 := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr h) 0
  have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow
    (s := 1) (by norm_num) (p := 1) (by norm_num) h
  simp only [rpow_one] at h1
  have hc : IntegrableOn (fun _ : ℝ => 1 / (2 * π * v)) (Ioc 0 (2 * π)) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have e0 : gibbs v = fun z : Polar => exp (-(1 / v) * z.1) * (1 / (2 * π * v)) :=
    funext fun z => mul_comm _ _
  have e1 : (fun z : Polar => z.1 * gibbs v z) =
      fun z : Polar => z.1 * exp (-(1 / v) * z.1) * (1 / (2 * π * v)) := by
    rw [e0]; funext z; ring
  have ht := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) h
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Gamma_two] at ht
  simp only [rpow_one, mul_one] at ht
  have hp := Real.pi_pos
  rw [e1, e0, area]
  refine ⟨h0.mul_prod hc, ?_, h1.mul_prod hc, ?_⟩
  · rw [integral_prod_mul (fun x : ℝ => exp (-(1 / v) * x)) (fun _ : ℝ => 1 / (2 * π * v)), integral_exp_mul_Ioi (neg_lt_zero.mpr h), setIntegral_const,
      Real.volume_real_Ioc_of_le (by positivity), smul_eq_mul]
    simp only [mul_zero, exp_zero, sub_zero]
    field_simp
  · rw [integral_prod_mul (fun x : ℝ => x * exp (-(1 / v) * x)) (fun _ : ℝ => 1 / (2 * π * v)), setIntegral_const, Real.volume_real_Ioc_of_le (by positivity),
      smul_eq_mul]
    simp only [neg_mul, sub_zero]
    rw [ht, Real.rpow_two]
    field_simp

private lemma center {v : ℝ} (hv : 0 < v) (s : ℝ) (hs : 0 < s) (a : ℝ) :
    Integrable (fun z => loss s a z * gibbs v z) area ∧
    v < ∫ z, loss s a z * gibbs v z ∂area := by
  obtain ⟨hf,hm,ht,he⟩ := moments hv
  let R := fun t : ℝ => side s * side t * (1 / (2 * π * v)) * exp (-(1 / v) * t)
  let A := fun θ : ℝ => cos (θ - a)
  have h := one_div_pos.mpr hv
  have h0 := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr h) 0
  have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow
    (s := 1) (by norm_num) (p := 1) (by norm_num) h
  simp only [rpow_one] at h1
  have hr : IntegrableOn R (Ioi 0) := by
    apply ((h0.add h1).const_mul (side s * (1 / (2 * π * v)))).mono'
    · unfold R side; fun_prop
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with t ht'
    change 0 < t at ht'
    have hst : side t ≤ 1 + t := Real.sqrt_le_iff.mpr ⟨by linarith, by linarith⟩
    have hss : 0 ≤ side s := sqrt_nonneg _
    have hsp : 0 ≤ side t := sqrt_nonneg _
    simp only [R, Real.norm_eq_abs, Pi.add_apply, abs_of_nonneg (show 0 ≤ R t by unfold R; positivity)]
    calc
      _ ≤ side s * (1 + t) * (1 / (2 * π * v)) * exp (-(1 / v) * t) := by gcongr
      _ = _ := by ring
  have ha : IntegrableOn A (Ioc 0 (2 * π)) :=
    (show Continuous A by unfold A; fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hz : (∫ θ in Ioc 0 (2 * π), A θ) = 0 := by
    unfold A
    simp_rw [cos_sub]
    rw [← intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_add
      (by exact (by fun_prop : Continuous (fun x => cos x * cos a)).intervalIntegrable _ _)
      (by exact (by fun_prop : Continuous (fun x => sin x * sin a)).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, integral_cos, integral_sin]
    simp
  have eq : (fun z => loss s a z * gibbs v z) = fun z : Polar =>
      (s * gibbs v z + (1 + s) * (z.1 * gibbs v z)) - R z.1 * A z.2 := by
    funext z; unfold loss gibbs R A; ring
  rw [eq]
  have hi : Integrable (fun z => s * gibbs v z + (1 + s) * (z.1 * gibbs v z)) area :=
    (hf.const_mul s).add (ht.const_mul (1 + s))
  refine ⟨hi.sub (hr.mul_prod ha), ?_⟩
  rw [integral_sub hi (hr.mul_prod ha), integral_add (hf.const_mul s) (ht.const_mul (1 + s)),
    integral_const_mul, integral_const_mul, hm, he, area, integral_prod_mul R A, hz]
  nlinarith

private lemma gp {v : ℝ} (hv : 0 < v) (z : Polar) : 0 < gibbs v z := by
  unfold gibbs; positivity

private def major (v : ℝ) (f : Polar → ℝ) (z : Polar) :=
  log (2 * π * v) * f z + (1 / v) * (z.1 * f z) + gibbs v z - f z

private lemma tangent {v : ℝ} (hv : 0 < v) (f : Polar → ℝ) (z : Polar) (hx : 0 ≤ f z) :
    info f z ≤ major v f z ∧ (info f z = major v f z ↔ f z = gibbs v z) := by
  have hy := gp hv z
  have hl : log (gibbs v z) = -log (2 * π * v) + -(1 / v) * z.1 := by
    unfold gibbs
    rw [log_mul (by positivity) (by positivity), log_exp, one_div, log_inv, one_div]
  have eq : major v f z = -(f z * log (gibbs v z)) + gibbs v z - f z := by
    rw [hl]; unfold major; ring
  rw [eq]; unfold info
  by_cases he : f z = gibbs v z
  · rw [he]; simp
  suffices hh : -(f z * log (f z)) < -(f z * log (gibbs v z)) + gibbs v z - f z from
    ⟨hh.le, iff_of_false hh.ne he⟩
  rcases hx.eq_or_lt with hz | hp
  · rw [← hz]; simpa using hy
  have ht := log_lt_sub_one_of_pos (div_pos hy hp)
    (show gibbs v z / f z ≠ 1 from fun e => he ((div_eq_one_iff_eq hp.ne').mp e).symm)
  rw [log_div hy.ne' hp.ne'] at ht
  have hb := mul_lt_mul_of_pos_right ht hp
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hp.ne'] at hb
  nlinarith

private lemma value {v : ℝ} (hv : 0 < v) {f : Polar → ℝ} (hf : admissible v f) :
    Integrable (major v f) area ∧ (∫ z, major v f z ∂area) = 1 + log (2 * π * v) := by
  obtain ⟨_,hi,hm,ht,he,_⟩ := hf
  obtain ⟨hg,hu,_⟩ := moments hv
  have ha : Integrable (fun z => log (2 * π * v) * f z + (1 / v) * (z.1 * f z)) area :=
    (hi.const_mul _).add (ht.const_mul _)
  have hb : Integrable (fun z => log (2 * π * v) * f z + (1 / v) * (z.1 * f z) + gibbs v z) area :=
    ha.add hg
  refine ⟨hb.sub hi, ?_⟩
  unfold major
  rw [integral_sub hb hi, integral_add ha hg, integral_add (hi.const_mul _) (ht.const_mul _),
    integral_const_mul, integral_const_mul, hm, hu, he, div_mul_cancel₀ _ hv.ne']
  ring

private lemma radius (r : ℝ) (hr : 0 ≤ r) : side (cosh r - 1) = sinh r := by
  unfold side
  rw [show 1 + (cosh r - 1) = cosh r by ring,
      show cosh r ^ 2 - 1 = sinh r ^ 2 by linarith [cosh_sq_sub_sinh_sq r],
      Real.sqrt_sq (sinh_nonneg_iff.mpr hr)]

end
end OMA.S_mo_384371
open OMA.S_mo_384371

theorem OMA.solution : type_of% @OMA.S_mo_384371.main := by
  have bij : Set.BijOn (fun r : ℝ => cosh r - 1) (Ioi 0) (Ioi 0) := by
    refine ⟨fun r hr => sub_pos.mpr (one_lt_cosh.mpr (ne_of_gt hr)), ?_, ?_⟩
    · intro r hr u hu h
      have he : cosh r = cosh u := sub_left_inj.mp h
      rw [← arcosh_cosh (le_of_lt hr), he, arcosh_cosh (le_of_lt hu)]
    · intro t ht
      change 0 < t at ht
      have h : 1 ≤ t + 1 := by linarith
      have e := cosh_arcosh h
      refine ⟨arcosh (t + 1), lt_of_le_of_ne (arcosh_nonneg h) ?_, by simp [e]⟩
      intro hz
      rw [← hz, cosh_zero] at e
      linarith
  refine ⟨fun r hr => ⟨radius r hr, (hasDerivAt_cosh r).sub_const 1⟩, bij, ?_, ?_, ?_, ?_⟩
  · intro g
    have h := integral_image_eq_integral_abs_deriv_smul (f' := Real.sinh) measurableSet_Ioi
      (fun x _ => ((hasDerivAt_cosh x).sub_const 1).hasDerivWithinAt) bij.injOn g
    rw [bij.image_eq] at h
    refine h.trans (setIntegral_congr_fun measurableSet_Ioi ?_)
    intro x hx
    simp only [abs_of_nonneg (sinh_nonneg_iff.mpr (le_of_lt hx)), smul_eq_mul]
  · intro r u hr hu θ a
    simp only [loss, radius r hr, radius u hu]
    ring
  · intro a z
    simp [loss, side]
  intro v hv
  obtain ⟨hi,hm,ht,he⟩ := moments hv
  have hg : admissible v (gibbs v) :=
    ⟨Filter.Eventually.of_forall fun z => (gp hv z).le, hi, hm, ht, he,
      fun s hs a => ⟨(center hv s hs a).1, (center hv s hs a).2.le⟩⟩
  have eq : info (gibbs v) = major v (gibbs v) :=
    funext fun z => (tangent hv _ z (gp hv z).le).2.mpr rfl
  have gi : Integrable (info (gibbs v)) area := eq.symm ▸ (value hv hg).1
  have ge : (∫ z, info (gibbs v) z ∂area) = 1 + log (2 * π * v) := by
    rw [eq]; exact (value hv hg).2
  refine ⟨hg, fun s hs a => (center hv s hs a).2, gi, ge, ?_⟩
  intro f hf
  obtain ⟨hmi,hme⟩ := value hv hf
  have hle : info f ≤ᵐ[area] major v f := hf.1.mono fun z hz => (tangent hv f z hz).1
  constructor
  · have ha := hf.2.1.aemeasurable
    apply hmi.abs.mono' (((ha.mul ha.log).neg.max aemeasurable_const).aestronglyMeasurable)
    filter_upwards [hle] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (hz.trans (le_abs_self _)) (abs_nonneg _)
  intro hfi
  refine ⟨(integral_mono_ae hfi hmi hle).trans_eq hme, ?_, ?_⟩
  · intro h
    have hz : (∫ z, (major v f - info f) z ∂area) = 0 := by
      simp only [Pi.sub_apply]
      rw [integral_sub hmi hfi, hme, h, sub_self]
    have hnn : 0 ≤ᵐ[area] major v f - info f := hle.mono fun z hz => sub_nonneg.mpr hz
    have haz := (integral_eq_zero_iff_of_nonneg_ae hnn (hmi.sub hfi)).mp hz
    filter_upwards [haz, hf.1] with z hz hp
    exact (tangent hv f z hp).2.mp (sub_eq_zero.mp hz).symm
  · intro h
    apply Eq.trans _ ge
    apply integral_congr_ae
    filter_upwards [h] with z hz
    simp only [info, hz]
