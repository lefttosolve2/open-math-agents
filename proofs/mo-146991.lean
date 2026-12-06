import OMAStatements.S_mo_146991

open Set MeasureTheory
open OMA.S_mo_146991

namespace OMA_Helpers

private theorem strip_open : IsOpen strip :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_Ioo.preimage Complex.continuous_im)

private theorem strip_convex : Convex ℝ strip := by
  have h : {z : ℂ | z.im ∈ Ioo (-1 : ℝ) 1} =
      {z : ℂ | -1 < z.im} ∩ {z : ℂ | z.im < 1} := rfl
  rw [strip, h]
  exact (convex_halfSpace_re_gt 1).inter
    ((convex_halfSpace_im_gt (-1)).inter (convex_halfSpace_im_lt 1))

private theorem ofReal_mem_strip {x : ℝ} (hx : 1 < x) : (x : ℂ) ∈ strip := by
  constructor
  · simpa using hx
  · norm_num [Complex.ofReal_im, Set.mem_Ioo]

private theorem two_mem_strip : (2 : ℂ) ∈ strip := by
  exact_mod_cast ofReal_mem_strip (x := 2) (by norm_num)

private theorem zero_mem_disk : (0 : ℂ) ∈ disk :=
  Metric.mem_ball_self zero_lt_one

private theorem re_gt_one {w : ℂ} (hw : w ∈ strip) : 1 < w.re := hw.1

private theorem strip_slitPlane {w : ℂ} (hw : w ∈ strip) : w ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (zero_lt_one.trans (re_gt_one hw)))

private theorem strip_ne_zero {w : ℂ} (hw : w ∈ strip) : w ≠ 0 := by
  intro h
  have h' := re_gt_one hw
  norm_num [h] at h'

private theorem rhs_integrable : IntegrableOn (fun z => ‖rhs z‖ ^ 2) domain := by
  have hreal : IntegrableOn (fun x : ℝ => x⁻¹ ^ 2) (Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := -2) (c := 1) (by norm_num) zero_lt_one).congr_fun
      (fun x hx => ?_) measurableSet_Ioi
    change x ^ (-(2 : ℝ)) = x⁻¹ ^ 2
    rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_ofNat]
  have him : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-1) 1) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hprod : IntegrableOn (fun p : ℝ × ℝ => p.1⁻¹ ^ 2) (Ioi 1 ×ˢ Ioo (-1) 1) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa only [mul_one] using hreal.mul_prod him
  have hre : IntegrableOn (fun w : ℂ => w.re⁻¹ ^ 2) strip :=
    (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
      Complex.measurableEquivRealProd.measurableEmbedding).mpr hprod
  have hstrip : IntegrableOn (fun w : ℂ => ‖w⁻¹‖ ^ 2) strip := by
    refine hre.mono' (by fun_prop) ((ae_restrict_iff' strip_open.measurableSet).mpr ?_)
    filter_upwards with w hw
    rw [norm_inv, Real.norm_of_nonneg (sq_nonneg _)]
    have hpos : 0 < w.re := zero_lt_one.trans (re_gt_one hw)
    exact pow_le_pow_left₀ (by positivity)
      (inv_anti₀ hpos (Complex.re_le_norm w)) 2
  have hdisk : IntegrableOn (fun _ : ℂ => (1 : ℝ)) disk :=
    integrableOn_const measure_ball_lt_top.ne
  rw [domain, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  simpa only [rhs, mul_one] using hstrip.mul_prod hdisk

private theorem slice_growth {u : ℂ × ℂ → ℂ} (hu : Solves u)
    {y : ℂ} (hy : y ∈ disk) (M : ℝ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ w ∈ strip, R < w.re → M < ‖u (w, y)‖ := by
  have hdu (w : ℂ) (hw : w ∈ strip) :
      HasDerivAt (fun z : ℂ => u (z, y)) w⁻¹ w :=
    hu.2 (w, y) ⟨hw, hy⟩
  have hdl (w : ℂ) (hw : w ∈ strip) :
      HasDerivAt Complex.log w⁻¹ w :=
    Complex.hasDerivAt_log (strip_slitPlane hw)
  obtain ⟨c, hc⟩ := strip_open.exists_eq_add_of_deriv_eq strip_convex.isPreconnected
    (fun w hw => (hdu w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hdl w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hdu w hw).deriv.trans (hdl w hw).deriv.symm)
  refine ⟨max 1 (Real.exp (M - c.re)), le_max_left _ _, ?_⟩
  intro w hw hr
  have hlog := Real.log_lt_log (Real.exp_pos (M - c.re))
    ((le_max_right 1 _).trans_lt (hr.trans_le (Complex.re_le_norm w)))
  rw [Real.log_exp] at hlog
  calc
    M < (u (w, y)).re := by
      have heq : u (w, y) = Complex.log w + c := hc hw
      rw [heq, Complex.add_re, Complex.log_re]
      linarith
    _ ≤ ‖u (w, y)‖ := Complex.re_le_norm _

private theorem tail_volume (R : ℝ) :
    volume (Complex.measurableEquivRealProd ⁻¹' (Ioi R ×ˢ Ioo (-1) 1)) = ⊤ := by
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioi, Real.volume_Ioo]
  norm_num

private theorem no_integrable_solution {u : ℂ × ℂ → ℂ} (hu : Solves u) :
    ¬ IntegrableOn (fun z => ‖u z‖ ^ 2) domain := by
  intro hi
  rw [domain, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  have hdisk : (volume : Measure ℂ) disk ≠ 0 :=
    (Metric.measure_ball_pos volume (0 : ℂ) zero_lt_one).ne'
  obtain ⟨y, hy, hiy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hdisk hi.prod_left_ae
  obtain ⟨R, hR, hgrow⟩ := slice_growth hu hy 1
  let tail : Set ℂ := Complex.measurableEquivRealProd ⁻¹' (Ioi R ×ˢ Ioo (-1) 1)
  have htail : MeasurableSet tail :=
    Complex.measurableEquivRealProd.measurable (measurableSet_Ioi.prod measurableSet_Ioo)
  have hsubset : tail ⊆ strip := by
    intro w hw
    change R < w.re ∧ w.im ∈ Ioo (-1) 1 at hw
    exact ⟨hR.trans_lt hw.1, hw.2⟩
  have hiy' : IntegrableOn (fun w : ℂ => ‖u (w, y)‖ ^ 2) tail :=
    IntegrableOn.mono_set hiy hsubset
  have hone : IntegrableOn (fun _ : ℂ => (1 : ℝ)) tail := by
    refine hiy'.mono' aestronglyMeasurable_const ((ae_restrict_iff' htail).mpr ?_)
    filter_upwards with w hw
    have hr : R < w.re := hw.1
    have h := hgrow w (hsubset hw) hr
    rw [Real.norm_of_nonneg zero_le_one]
    nlinarith
  have hfinite := (integrableOn_const_iff (C := (1 : ℝ))).mp hone
  simp [tail, tail_volume] at hfinite

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_146991.main := by
  have ho : IsOpen domain := strip_open.prod Metric.isOpen_ball
  have hc : Convex ℝ domain := strip_convex.prod (convex_ball _ _)
  have hn : domain.Nonempty := ⟨(2, 0), two_mem_strip, zero_mem_disk⟩
  refine ⟨ho, hc, hn, ?_, ?_, rhs_integrable, ?_, ?_, ?_⟩
  · intro z hz
    exact (differentiableAt_fst.inv (strip_ne_zero hz.1)).differentiableWithinAt
  · intro z hz
    rw [rhs, norm_inv]
    exact inv_le_one_of_one_le₀
      ((re_gt_one hz.1).le.trans (Complex.re_le_norm z.1))
  · refine ⟨fun z => Complex.log z.1, ⟨?_, ?_⟩, ?_⟩
    · intro z hz
      exact ((Complex.hasDerivAt_log (strip_slitPlane hz.1)).differentiableAt.comp z
        differentiableAt_fst).differentiableWithinAt
    · intro z hz
      exact Complex.hasDerivAt_log (strip_slitPlane hz.1)
    · intro z hz
      exact ⟨Complex.log_re _, abs_le.mpr
        ⟨(Complex.neg_pi_lt_log_im _).le, Complex.log_im_le_pi _⟩⟩
  · intro u hu
    exact no_integrable_solution hu
  · intro u hu M
    obtain ⟨R, hR, hgrow⟩ := slice_growth hu zero_mem_disk M
    have hlt : R < R + 1 := by linarith
    have hw : ((R + 1 : ℝ) : ℂ) ∈ strip := ofReal_mem_strip (hR.trans_lt hlt)
    exact ⟨(((R + 1 : ℝ) : ℂ), 0), ⟨hw, zero_mem_disk⟩,
      hgrow _ hw (by simpa only [Complex.ofReal_re] using hlt)⟩
