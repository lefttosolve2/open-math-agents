import OMAStatements.S_mo_340080
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Order.Interval.Set.Union

open Complex Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace OMA.S_mo_340080

private noncomputable def mirror (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  conj (F (conj z))

private theorem mirror_holomorphic {F : ℂ → ℂ} (hF : HolomorphicOnRight F) :
    HolomorphicOnRight (mirror F) := by
  intro z hz
  have he := hF (conj z) (by simpa using hz)
  filter_upwards [continuous_conj.continuousAt.tendsto.eventually he] with w hw
  change DifferentiableAt ℂ (conj ∘ F ∘ conj) w
  simpa using hw.conj_conj

private theorem correctionIntegrand_mirror (F : ℂ → ℂ) :
    correctionIntegrand (mirror F) = fun t ↦ conj (correctionIntegrand F t) := by
  funext t
  simp only [correctionIntegrand, mirror, div_eq_mul_inv, sub_eq_add_neg, map_inv₀,
    map_mul, map_add, map_neg, conj_I, conj_ofReal, mul_neg, neg_mul, neg_neg]
  ring

/-- Averaging with the reflected function preserves its real-axis values. -/
private theorem realSymmetrization {F : ℂ → ℂ} (hF : Admissible F) :
    ∃ H, Admissible H ∧ samples H = samples F ∧
      correction H = ((correction F).re : ℂ) := by
  let H : ℂ → ℂ := fun z ↦ (F z + mirror F z) / 2
  have haxis {x : ℝ} (hx : 0 ≤ x) : H (x : ℂ) = F x := by
    have h := conj_eq_iff_im.mpr (hF.2.1 x hx)
    rw [show H (x : ℂ) = (F x + conj (F x)) / 2 by simp [H, mirror], h]
    ring
  have hk : correctionIntegrand H =
      fun t ↦ (correctionIntegrand F t + correctionIntegrand (mirror F) t) / 2 := by
    funext t
    unfold correctionIntegrand H
    ring
  have hm : IntegrableOn (correctionIntegrand (mirror F)) (Ioi (0 : ℝ)) := by
    rw [correctionIntegrand_mirror]
    exact (RCLike.conjLIE : ℂ ≃ₗᵢ[ℝ] ℂ).integrable_comp_iff.mpr hF.2.2.2
  refine ⟨H, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro z hz
    filter_upwards [hF.1 z hz, mirror_holomorphic hF.1 z hz] with w hw hm
    exact (hw.add hm).div_const 2
  · intro x hx
    rw [haxis hx, hF.2.1 x hx]
  · simpa using (haxis (x := 0) le_rfl).trans hF.2.2.1
  · rw [hk]
    exact (hF.2.2.2.add hm).div_const 2
  · funext n
    unfold samples
    rw [← ofReal_natCast, haxis (Nat.cast_nonneg n)]
  · unfold correction
    rw [hk, integral_div, integral_add hF.2.2.2 hm, correctionIntegrand_mirror,
      integral_conj]
    exact (Complex.re_eq_add_conj _).symm

/-- An entire perturbation that vanishes at all integer samples. -/
private noncomputable def q (z : ℂ) : ℂ :=
  -(Real.pi : ℂ) * Complex.sin ((Real.pi : ℂ) * z)

private theorem q_differentiable : Differentiable ℂ q := by
  unfold q
  fun_prop

private theorem q_real (x : ℝ) : (q (x : ℂ)).im = 0 := by
  have h : q (x : ℂ) = (-Real.pi * Real.sin (Real.pi * x) : ℝ) := by
    unfold q
    push_cast
    rfl
  rw [h, ofReal_im]

private theorem q_nat (n : ℕ) : q (n : ℂ) = 0 := by
  simp [q, mul_comm (Real.pi : ℂ), Complex.sin_nat_mul_pi]

private theorem q_trace {t : ℝ} (ht : 0 < t) :
    correctionIntegrand q t = (Real.pi * Real.exp (-Real.pi * t) : ℝ) := by
  let w : ℂ := (Real.pi : ℂ) * (t : ℂ)
  have hd : (↑(Real.exp (2 * Real.pi * t) - 1) : ℂ) =
      (Complex.exp w - Complex.exp (-w)) * Complex.exp w := by
    push_cast
    have h : 2 * (Real.pi : ℂ) * (t : ℂ) = w + w := by unfold w; ring
    rw [h, Complex.exp_add w w, sub_mul, ← Complex.exp_add (-w) w,
      neg_add_cancel, Complex.exp_zero]
  have hn : (↑(Real.exp (2 * Real.pi * t) - 1) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (sub_pos.mpr (by
      simpa using Real.exp_lt_exp.mpr (show 0 < 2 * Real.pi * t by positivity))).ne'
  have hdiff : Complex.exp w - Complex.exp (-w) ≠ 0 := by
    intro h
    apply hn
    rw [hd, h, zero_mul]
  have h₁ : (Real.pi : ℂ) * ((t : ℂ) * I) = w * I := by simp [w, mul_assoc]
  have h₂ : (Real.pi : ℂ) * (-(t : ℂ) * I) = -(w * I) := by rw [neg_mul, mul_neg, h₁]
  have hnum : I * (q ((t : ℂ) * I) - q (-(t : ℂ) * I)) =
      (Real.pi : ℂ) * (Complex.exp w - Complex.exp (-w)) := by
    simp only [q, h₁, h₂, Complex.sin_neg, Complex.sin_mul_I, Complex.sinh]
    calc
      _ = (Real.pi : ℂ) * (Complex.exp w - Complex.exp (-w)) * -(I * I) := by ring
      _ = _ := by simp [Complex.I_mul_I]
  rw [correctionIntegrand, hnum, hd]
  push_cast
  rw [div_mul_eq_div_div, mul_div_cancel_right₀ _ hdiff,
    show -(Real.pi : ℂ) * (t : ℂ) = -w by simp [w, neg_mul], Complex.exp_neg,
    div_eq_mul_inv]

private theorem real_exp_integrable {r : ℝ} (hr : r < 0) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (r * t)) (Ioi 0) := by
  let band (n : ℕ) := Ioc (n : ℝ) ((n : ℝ) + 1)
  have hcover : (Ioi (0 : ℝ)) = ⋃ n, band n := by
    ext x
    constructor
    · intro hx
      obtain ⟨N, hN⟩ := exists_nat_ge x
      have hx' : x ∈ Ioc ((0 : ℕ) : ℝ) (N : ℝ) := ⟨by simpa using hx, hN⟩
      have h := Ioc_subset_biUnion_Ioc N (fun n : ℕ ↦ (n : ℝ)) hx'
      simp only [mem_iUnion] at h ⊢
      obtain ⟨n, _, hn⟩ := h
      exact ⟨n, by simpa [band] using hn⟩
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact (Nat.cast_nonneg n).trans_lt hn.1
  have hint (n : ℕ) : IntegrableOn (fun t : ℝ ↦ Real.exp (r * t)) (band n) := by
    have hc : Continuous (fun t : ℝ ↦ Real.exp (r * t)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [hcover]
  apply integrableOn_iUnion_of_summable_integral_norm hint
  have hs : Summable (fun n : ℕ ↦ Real.exp (r * n)) := by
    simpa only [mul_comm] using Real.summable_exp_nat_mul_iff.mpr hr
  refine hs.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
  have hvol : volume (band n) = 1 := by simp [band, Real.volume_Ioc]
  calc
    (∫ t in band n, ‖Real.exp (r * t)‖) ≤ ∫ _ in band n, Real.exp (r * n) := by
      refine setIntegral_mono_on (hint n).norm (integrableOn_const (by rw [hvol]; simp))
        measurableSet_Ioc (fun t ht ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      exact mul_le_mul_of_nonpos_left ht.1.le hr.le
    _ = Real.exp (r * n) := by
      rw [setIntegral_const, measureReal_def, hvol, ENNReal.toReal_one, one_smul]

private theorem q_integrable : IntegrableOn (correctionIntegrand q) (Ioi (0 : ℝ)) := by
  have h := (real_exp_integrable (neg_neg_of_pos Real.pi_pos)).const_mul Real.pi
  apply (integrable_congr ?_).mpr h.ofReal
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
  exact q_trace (mem_Ioi.mp ht)

private theorem correction_q_positive : ∃ r : ℝ, 0 < r ∧ correction q = (r : ℂ) := by
  let f : ℝ → ℝ := fun t ↦ Real.pi * Real.exp (-Real.pi * t)
  have hp (t : ℝ) : 0 < f t := mul_pos Real.pi_pos (Real.exp_pos _)
  have hfi : IntegrableOn f (Ioi (0 : ℝ)) :=
    (real_exp_integrable (neg_neg_of_pos Real.pi_pos)).const_mul Real.pi
  refine ⟨∫ t in Ioi (0 : ℝ), f t, ?_, ?_⟩
  · rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun t ↦ (hp t).le) hfi]
    have hs : Function.support f = univ := eq_univ_of_forall fun t ↦ (hp t).ne'
    simp [hs, Real.volume_Ioi]
  · rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    exact q_trace (mem_Ioi.mp ht)

private theorem prescribe {F : ℂ → ℂ} (hF : Admissible F) (c : ℝ) :
    ∃ G, Admissible G ∧ samples G = samples F ∧ correction G = (c : ℂ) := by
  obtain ⟨H, hH, hs, hc⟩ := realSymmetrization hF
  obtain ⟨r, hr, hqval⟩ := correction_q_positive
  let d : ℝ := (c - (correction F).re) / r
  let G : ℂ → ℂ := fun z ↦ H z + (d : ℂ) * q z
  have hk : correctionIntegrand G =
      fun t ↦ correctionIntegrand H t + (d : ℂ) * correctionIntegrand q t := by
    funext t
    simp [correctionIntegrand, G, div_eq_mul_inv]
    ring
  have hq := q_integrable.const_mul (d : ℂ)
  refine ⟨G, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro z hz
    filter_upwards [hH.1 z hz] with w hw
    exact hw.add ((q_differentiable w).const_mul (d : ℂ))
  · intro x hx
    simp [G, hH.2.1 x hx, q_real, mul_im]
  · simpa [G, q] using hH.2.2.1
  · rw [hk]
    exact hH.2.2.2.add hq
  · rw [← hs]
    funext n
    simp [samples, G, q_nat]
  · unfold correction
    rw [hk, integral_add hH.2.2.2 hq, integral_const_mul, ← correction, ← correction,
      hqval, hc, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    change (↑((correction F).re + (c - (correction F).re) / r * r) : ℂ) = ↑c
    rw [div_mul_cancel₀ _ hr.ne', add_sub_cancel]

/-- A concrete interpolant whose exponential grows like `x log x`. -/
private noncomputable def base (z : ℂ) : ℂ :=
  Complex.log (1 + z) + Complex.log (1 + Complex.log (1 + z))

private theorem one_le_first_norm {z : ℂ} (hz : 0 ≤ z.re) : 1 ≤ ‖1 + z‖ := by
  calc
    1 ≤ (1 + z).re := by simpa
    _ ≤ ‖1 + z‖ := Complex.re_le_norm _

private theorem one_le_second_re {z : ℂ} (hz : 0 ≤ z.re) :
    1 ≤ (1 + Complex.log (1 + z)).re := by
  simp only [add_re, one_re, Complex.log_re, le_add_iff_nonneg_right]
  exact Real.log_nonneg (one_le_first_norm hz)

private theorem base_hasDerivAt {z : ℂ} (hz : 0 ≤ z.re) :
    HasDerivAt base (1 / (1 + z) + (1 / (1 + z)) / (1 + Complex.log (1 + z))) z := by
  have h₁ : (1 + z) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  have h₂ : (1 + Complex.log (1 + z)) ∈ slitPlane :=
    mem_slitPlane_iff.mpr (Or.inl (lt_of_lt_of_le zero_lt_one (one_le_second_re hz)))
  have hlog := ((hasDerivAt_id z).const_add 1).clog h₁
  exact hlog.add ((hlog.const_add 1).clog h₂)

private theorem base_holomorphic : HolomorphicOnRight base := by
  intro z hz
  have h₁ : (1 + z) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  have h₂ : (1 + Complex.log (1 + z)) ∈ slitPlane :=
    mem_slitPlane_iff.mpr (Or.inl (lt_of_lt_of_le zero_lt_one (one_le_second_re hz)))
  have hcont : ContinuousAt (fun w : ℂ ↦ 1 + w) z := by fun_prop
  have hlogcont : ContinuousAt (fun w : ℂ ↦ 1 + Complex.log (1 + w)) z :=
    continuousAt_const.add (hcont.clog h₁)
  filter_upwards [hcont.tendsto.eventually (isOpen_slitPlane.mem_nhds h₁),
    hlogcont.tendsto.eventually (isOpen_slitPlane.mem_nhds h₂)] with w hw₁ hw₂
  have hlog := ((hasDerivAt_id w).const_add 1).clog hw₁
  exact (hlog.add ((hlog.const_add 1).clog hw₂)).differentiableAt

private theorem base_continuousOn : ContinuousOn base {z | 0 ≤ z.re} :=
  fun _ hz ↦ (base_hasDerivAt hz).continuousAt.continuousWithinAt

private theorem base_axis {x : ℝ} (hx : 0 ≤ x) :
    base (x : ℂ) = (Real.log (1 + x) + Real.log (1 + Real.log (1 + x)) : ℝ) := by
  have hx₁ : 0 ≤ 1 + x := by linarith
  have hlog : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
  have hc₁ : (Real.log (1 + x) : ℂ) = Complex.log (1 + (x : ℂ)) := by
    rw [Complex.ofReal_log hx₁, ofReal_add, ofReal_one]
  have hc₂ : (Real.log (1 + Real.log (1 + x)) : ℂ) =
      Complex.log (1 + Complex.log (1 + (x : ℂ))) := by
    rw [Complex.ofReal_log (show 0 ≤ 1 + Real.log (1 + x) by linarith), ofReal_add,
      ofReal_one, hc₁]
  rw [base, ofReal_add, hc₁, hc₂]

private theorem base_deriv_bound {z : ℂ} (hz : 0 ≤ z.re) : ‖deriv base z‖ ≤ 2 := by
  have hn₁ := one_le_first_norm hz
  have hn₂ := (one_le_second_re hz).trans (Complex.re_le_norm _)
  have h₁ : ‖1 / (1 + z)‖ ≤ 1 := by
    rw [norm_div, norm_one, div_le_one (by linarith : 0 < ‖1 + z‖)]
    exact hn₁
  have h₂ : ‖(1 / (1 + z)) / (1 + Complex.log (1 + z))‖ ≤ 1 := by
    rw [norm_div, div_le_one (by linarith : 0 < ‖1 + Complex.log (1 + z)‖)]
    exact h₁.trans hn₂
  rw [(base_hasDerivAt hz).deriv]
  exact (norm_add_le _ _).trans (by simpa only [one_add_one_eq_two] using add_le_add h₁ h₂)

private theorem denom_bound {t : ℝ} (ht : 0 < t) :
    (Real.pi * t) * Real.exp (Real.pi * t) ≤ Real.exp (2 * Real.pi * t) - 1 := by
  let u := Real.pi * t
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have he : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  calc
    u * Real.exp u ≤ (Real.exp u - Real.exp (-u)) * Real.exp u :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp u]) (Real.exp_pos _).le
    _ = Real.exp (2 * Real.pi * t) - 1 := by
      rw [sub_mul, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      congr 2
      dsimp [u]
      ring

private theorem base_integrable : IntegrableOn (correctionIntegrand base) (Ioi (0 : ℝ)) := by
  have hmaj := (real_exp_integrable (neg_neg_of_pos Real.pi_pos)).const_mul (4 / Real.pi)
  apply hmaj.mono'
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    have hp : ContinuousOn (fun t : ℝ ↦ base ((t : ℂ) * I)) (Ioi 0) :=
      base_continuousOn.comp (by fun_prop) (fun t _ ↦ by simp [mul_re])
    have hm : ContinuousOn (fun t : ℝ ↦ base (-(t : ℂ) * I)) (Ioi 0) :=
      base_continuousOn.comp (by fun_prop) (fun t _ ↦ by simp [mul_re])
    unfold correctionIntegrand
    apply ((continuous_const.continuousOn).mul (hp.sub hm)).div (by fun_prop)
    intro t ht
    exact ofReal_ne_zero.mpr (sub_pos.mpr (by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (mul_pos (mul_pos two_pos Real.pi_pos) ht))).ne'
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    have ht' : 0 < t := ht
    have hπt : 0 < Real.pi * t := mul_pos Real.pi_pos ht'
    have hd := (mul_pos hπt (Real.exp_pos _)).trans_le (denom_bound ht')
    have hconv : Convex ℝ {z : ℂ | 0 ≤ z.re} :=
      convex_halfSpace_ge (.mk Complex.add_re Complex.smul_re) 0
    have hb := hconv.norm_image_sub_le_of_norm_deriv_le
      (f := base) (C := 2) (fun _ hz ↦ (base_hasDerivAt hz).differentiableAt)
      (fun _ hz ↦ base_deriv_bound hz)
      (show -(t : ℂ) * I ∈ {z : ℂ | 0 ≤ z.re} by simp [mul_re])
      (show (t : ℂ) * I ∈ {z : ℂ | 0 ≤ z.re} by simp [mul_re])
    have hdiff : ‖base ((t : ℂ) * I) - base (-(t : ℂ) * I)‖ ≤ 4 * t := by
      have he : (t : ℂ) * I - (-(t : ℂ) * I) = ((2 * t : ℝ) : ℂ) * I := by
        push_cast
        ring
      rw [he, norm_mul, norm_I, mul_one, Complex.norm_of_nonneg (by positivity : 0 ≤ 2 * t)] at hb
      linarith
    simp only [correctionIntegrand, norm_div, norm_mul, norm_I, one_mul, Complex.norm_of_nonneg hd.le]
    rw [div_le_iff₀ hd]
    calc
      _ ≤ 4 * t := hdiff
      _ = (4 / Real.pi * Real.exp (-Real.pi * t)) * ((Real.pi * t) * Real.exp (Real.pi * t)) := by
        rw [neg_mul, Real.exp_neg]
        field_simp [Real.pi_ne_zero, (Real.exp_pos _).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (denom_bound ht') (by positivity)

private theorem base_admissible : Admissible base :=
  ⟨base_holomorphic, fun x hx ↦ by rw [base_axis hx, ofReal_im],
    by simp [base], base_integrable⟩

private theorem base_sample (n : ℕ) :
    samples base n = (1 + (n : ℝ)) * (1 + Real.log (1 + n)) := by
  unfold samples
  rw [← ofReal_natCast, base_axis (Nat.cast_nonneg n), ofReal_re, Real.exp_add,
    Real.exp_log (by positivity : 0 < 1 + (n : ℝ)),
    Real.exp_log (by
      have := Real.log_nonneg (show 1 ≤ 1 + (n : ℝ) from
        le_add_of_nonneg_right (Nat.cast_nonneg n))
      linarith : 0 < 1 + Real.log (1 + (n : ℝ)))]

private theorem base_growth :
    Tendsto (fun n : ℕ ↦ samples base n / ((n : ℝ) * Real.log n)) atTop (𝓝 1) := by
  have h₁ : Tendsto (fun n : ℕ ↦ 1 + 1 / (n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (1 : ℝ)
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun n : ℕ ↦ 1 + (Real.log ((n : ℝ) + 1) - Real.log n))
      atTop (𝓝 1) := by
    simpa using Real.tendsto_log_nat_add_one_sub_log.const_add (1 : ℝ)
  have h₂ : Tendsto (fun n : ℕ ↦
      1 + (1 + (Real.log ((n : ℝ) + 1) - Real.log n)) / Real.log n) atTop (𝓝 1) := by
    simpa using (hsmall.div_atTop hlog).const_add (1 : ℝ)
  rw [← mul_one (1 : ℝ)]
  apply (h₁.mul h₂).congr'
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  rw [base_sample, add_comm 1 (n : ℝ)]
  field_simp [(show (n : ℝ) ≠ 0 by linarith), (Real.log_pos hn').ne']
  ring

private theorem base_false_prime : samples base 1 ≠ 2 := by
  rw [base_sample]
  norm_num

end OMA.S_mo_340080

open OMA.S_mo_340080 in
theorem OMA.solution : type_of% @OMA.S_mo_340080.main := by
  constructor
  · intro s c
    constructor
    · rintro ⟨F, hF, rfl⟩
      exact prescribe hF c
    · rintro ⟨F, hF, hs, _⟩
      exact ⟨F, hF, hs⟩
  · obtain ⟨F, hF, hs, hc⟩ := prescribe base_admissible (Real.log (4 * Real.pi ^ 2))
    refine ⟨F, hF, hc, ?_, ?_⟩
    · rw [hs]
      exact base_growth
    · rw [hs]
      exact base_false_prime
