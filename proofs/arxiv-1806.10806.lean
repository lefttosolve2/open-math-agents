import OMAStatements.S_arxiv_1806_10806

-- Problem: Alzer Inequality for Hilbert Spaces Operators
-- Upstream: formal-conjectures statements/arxiv-1806.10806.lean:0 (declaration OMA.S_arxiv_1806_10806.main)
-- Credit: @QXXXZZZZ (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Complex MeasureTheory Filter Set
open scoped Topology NNReal Real InnerProductSpace

namespace OMA.P_arxiv_1806_10806

open OMA.S_arxiv_1806_10806

/-! ### Part 1: Beta-Gamma integral identities on (0, ∞) -/

private lemma integral_Ioi_rpow_div_one_add_rpow {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∫ s in Ioi (0 : ℝ), s ^ (u - 1) / (1 + s) ^ (u + v) =
      Real.Gamma u * Real.Gamma v / Real.Gamma (u + v) := by
  have hphi_deriv : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun s : ℝ => s / (1 + s)) (1 / (1 + s) ^ 2) (Ioi 0) s := by
    intro s hs
    have h1 : (1 + s : ℝ) ≠ 0 := by linarith [mem_Ioi.mp hs]
    have hd : HasDerivAt (fun s : ℝ => s / (1 + s)) ((1 * (1 + s) - s * 1) / (1 + s) ^ 2) s := by
      exact (hasDerivAt_id s).div ((hasDerivAt_id s).const_add (1 : ℝ)) h1
    have hsimp : (1 * (1 + s) - s * 1) / (1 + s) ^ 2 = 1 / (1 + s) ^ 2 := by ring
    rw [hsimp] at hd
    exact hd.hasDerivWithinAt
  have hphi_inj : InjOn (fun s : ℝ => s / (1 + s)) (Ioi 0) := by
    intro s₁ hs₁ s₂ hs₂ h
    have h1 : (0 : ℝ) < 1 + s₁ := by linarith [mem_Ioi.mp hs₁]
    have h2 : (0 : ℝ) < 1 + s₂ := by linarith [mem_Ioi.mp hs₂]
    have hmul : s₁ * (1 + s₂) = s₂ * (1 + s₁) := by
      rwa [div_eq_div_iff h1.ne' h2.ne'] at h
    linarith
  have hphi_image : (fun s : ℝ => s / (1 + s)) '' Ioi (0 : ℝ) = Ioo 0 1 := by
    ext t
    simp only [mem_image, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have h1 : (0 : ℝ) < 1 + s := by linarith
      exact ⟨div_pos hs h1, (div_lt_one h1).mpr (by linarith)⟩
    · rintro ⟨ht0, ht1⟩
      refine ⟨t / (1 - t), div_pos ht0 (by linarith), ?_⟩
      have h1 : (1 - t : ℝ) ≠ 0 := by linarith
      field_simp [h1]
      ring
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hphi_deriv hphi_inj (fun t : ℝ => t ^ (u - 1) * (1 - t) ^ (v - 1))
  rw [hphi_image] at hsub
  have heq : ∫ s in Ioi (0 : ℝ), s ^ (u - 1) / (1 + s) ^ (u + v) =
      ∫ t in Ioo (0 : ℝ) 1, t ^ (u - 1) * (1 - t) ^ (v - 1) := by
    rw [hsub]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : (0 : ℝ) < s := mem_Ioi.mp hs
    have h1 : (0 : ℝ) < 1 + s := by linarith
    have habs : |1 / (1 + s) ^ 2| = 1 / (1 + s) ^ 2 := abs_of_pos (by positivity)
    rw [smul_eq_mul, habs]
    have hsub1 : (1 : ℝ) - s / (1 + s) = 1 / (1 + s) := by
      field_simp [h1.ne']
      ring
    rw [hsub1, Real.div_rpow hs0.le h1.le, Real.div_rpow zero_le_one h1.le, Real.one_rpow]
    have hrpow : (1 + s) ^ (u + v) = (1 + s) ^ (u - 1) * (1 + s) ^ (v - 1) * (1 + s) ^ (2 : ℝ) := by
      rw [← Real.rpow_add h1, ← Real.rpow_add h1]
      congr 1; ring
    have hsq : (1 + s) ^ (2 : ℝ) = (1 + s) ^ 2 := by norm_cast
    rw [hrpow, hsq]
    field_simp [h1.ne']
  rw [heq]
  have hbeta := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (u : ℂ)) (t := (v : ℂ))
    (by simp [hu]) (by simp [hv])
  have hgamma_ne : Complex.Gamma ((u : ℂ) + (v : ℂ)) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    simp; linarith
  have hbeta_eq : Complex.betaIntegral (u : ℂ) (v : ℂ) =
      Complex.Gamma (u : ℂ) * Complex.Gamma (v : ℂ) / Complex.Gamma ((u : ℂ) + (v : ℂ)) := by
    rw [hbeta, mul_div_cancel_left₀ _ hgamma_ne]
  have hbeta_re : (Complex.betaIntegral (u : ℂ) (v : ℂ)).re =
      Real.Gamma u * Real.Gamma v / Real.Gamma (u + v) := by
    rw [hbeta_eq, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [← hbeta_re, Complex.betaIntegral]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hcast : ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ ((u : ℂ) - 1) * (1 - (t : ℂ)) ^ ((v : ℂ) - 1) =
      ∫ t in Ioo (0 : ℝ) 1, ((t ^ (u - 1) * (1 - t) ^ (v - 1) : ℝ) : ℂ) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      ← Complex.ofReal_sub, ← Complex.ofReal_cpow ht0, ← Complex.ofReal_cpow ht1,
      ← Complex.ofReal_mul]
  rw [hcast]
  have hofR : ∫ t in Ioo (0 : ℝ) 1, ((t ^ (u - 1) * (1 - t) ^ (v - 1) : ℝ) : ℂ) =
      ((∫ t in Ioo (0 : ℝ) 1, t ^ (u - 1) * (1 - t) ^ (v - 1) : ℝ) : ℂ) :=
    integral_ofReal
  rw [hofR, Complex.ofReal_re]

private lemma integral_Ioi_rpow_div_one_add {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ s in Ioi (0 : ℝ), s ^ (p - 1) / (1 + s) = Real.pi / Real.sin (Real.pi * p) := by
  have h := integral_Ioi_rpow_div_one_add_rpow hp0 (sub_pos.mpr hp1)
  have hpv : p + (1 - p) = 1 := by ring
  rw [hpv, Real.Gamma_one, div_one, Real.Gamma_mul_Gamma_one_sub] at h
  simpa [Real.rpow_one] using h

private lemma integral_Ioi_rpow_div_one_add_sq_left {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ s in Ioi (0 : ℝ), s ^ p / (1 + s) ^ 2 = p * (Real.pi / Real.sin (Real.pi * p)) := by
  have h := integral_Ioi_rpow_div_one_add_rpow (u := p + 1) (v := 1 - p) (by linarith) (by linarith)
  have hsum : (p + 1) + (1 - p) = (2 : ℝ) := by ring
  rw [hsum] at h
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  rw [hG2, div_one, Real.Gamma_add_one hp0.ne', mul_assoc, Real.Gamma_mul_Gamma_one_sub] at h
  have hsimp : (fun s : ℝ => s ^ (p + 1 - 1) / (1 + s) ^ (2 : ℝ)) =
      (fun s : ℝ => s ^ p / (1 + s) ^ 2) := by
    ext s; simp only [add_sub_cancel_right]; norm_cast
  rwa [hsimp] at h

private lemma integral_Ioi_rpow_div_one_add_sq_right {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ s in Ioi (0 : ℝ), s ^ (p - 1) / (1 + s) ^ 2 =
      (1 - p) * (Real.pi / Real.sin (Real.pi * p)) := by
  have h := integral_Ioi_rpow_div_one_add_rpow (u := p) (v := 2 - p) hp0 (by linarith)
  have hsum : p + (2 - p) = (2 : ℝ) := by ring
  rw [hsum] at h
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have h2p : (2 - p : ℝ) = (1 - p) + 1 := by ring
  rw [hG2, div_one, h2p, Real.Gamma_add_one (by linarith : (1 - p : ℝ) ≠ 0)] at h
  have hmul : Real.Gamma p * ((1 - p) * Real.Gamma (1 - p)) =
      (1 - p) * (Real.Gamma p * Real.Gamma (1 - p)) := by ring
  rw [hmul, Real.Gamma_mul_Gamma_one_sub] at h
  have hsimp : (fun s : ℝ => s ^ (p - 1) / (1 + s) ^ (2 : ℝ)) =
      (fun s : ℝ => s ^ (p - 1) / (1 + s) ^ 2) := by
    ext s; norm_cast
  rwa [hsimp] at h

private lemma integral_Ioi_rpow_mul_div_add {p a : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 < a) :
    ∫ s in Ioi (0 : ℝ), s ^ (p - 1) * (a / (a + s)) =
      a ^ p * (Real.pi / Real.sin (Real.pi * p)) := by
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun s : ℝ => s ^ (p - 1) * (a / (a + s))) (0 : ℝ) ha
  simp only [mul_zero] at hsub
  have hlhs : ∫ u in Ioi (0 : ℝ), (a * u) ^ (p - 1) * (a / (a + a * u)) =
      a ^ (p - 1) * ∫ u in Ioi (0 : ℝ), u ^ (p - 1) / (1 + u) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : (0 : ℝ) < u := mem_Ioi.mp hu
    rw [Real.mul_rpow ha.le hu0.le]
    have hden : a + a * u = a * (1 + u) := by ring
    rw [hden, div_mul_eq_div_div, div_self ha.ne']
    ring
  rw [hlhs, integral_Ioi_rpow_div_one_add hp0 hp1] at hsub
  have hmul := congrArg (fun x => a * x) hsub
  simp only [smul_eq_mul] at hmul
  rw [mul_inv_cancel_left₀ ha.ne'] at hmul
  rw [← hmul, ← mul_assoc]
  congr 1
  have h1 : a * a ^ (p - 1) = a ^ (1 : ℝ) * a ^ (p - 1) := by rw [Real.rpow_one]
  rw [h1, ← Real.rpow_add ha]
  congr 1; ring

private lemma integrableOn_Ioi_rpow_div_one_add {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IntegrableOn (fun s : ℝ => s ^ (p - 1) / (1 + s)) (Ioi 0) := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hdom : IntegrableOn (fun s : ℝ => s ^ (p - 1)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)).1
    refine hdom.mono' ?_ ?_
    · refine ((continuousOn_id.rpow_const fun s hs => Or.inl (ne_of_gt hs.1)).div
        (continuousOn_const.add continuousOn_id) fun s hs => ?_).aestronglyMeasurable
        measurableSet_Ioc
      change (1 : ℝ) + s ≠ 0; linarith [hs.1]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs0 : 0 < s := hs.1
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_self (Real.rpow_nonneg hs0.le _) (by linarith)
  · have hdom : IntegrableOn (fun s : ℝ => s ^ (p - 2)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith : p - 2 < -1) zero_lt_one
    refine hdom.mono' ?_ ?_
    · refine ((continuousOn_id.rpow_const fun s hs => Or.inl ?_).div
        (continuousOn_const.add continuousOn_id) fun s hs => ?_).aestronglyMeasurable
        measurableSet_Ioi
      · change s ≠ 0; linarith [mem_Ioi.mp hs]
      · change (1 : ℝ) + s ≠ 0; linarith [mem_Ioi.mp hs]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs1 : 1 < s := mem_Ioi.mp hs
      have hs0 : 0 < s := by linarith
      rw [Real.norm_of_nonneg (by positivity)]
      calc s ^ (p - 1) / (1 + s) ≤ s ^ (p - 1) / s := by gcongr; linarith
        _ = s ^ (p - 2) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hs0]
            congr 1; ring

/-! ### Part 2: Pick-function Alzer inequality via Cauchy rectangle integrals -/

private lemma arctan_add_arctan_inv_pos {t : ℝ} (ht : 0 < t) :
    Real.arctan t + Real.arctan t⁻¹ = Real.pi / 2 := by
  have h1 : 0 < Real.arctan t := Real.arctan_pos.mpr ht
  have h2 : Real.arctan t < Real.pi / 2 := Real.arctan_lt_pi_div_two t
  have hmem : Real.pi / 2 - Real.arctan t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith, by linarith⟩
  have htan : Real.tan (Real.pi / 2 - Real.arctan t) = t⁻¹ := by
    rw [Real.tan_pi_div_two_sub, Real.tan_arctan]
  have heq : Real.arctan t⁻¹ = Real.pi / 2 - Real.arctan t := by
    rw [← htan, Real.arctan_tan hmem.1 hmem.2]
  linarith

private lemma integral_boundary_rect_inv_sub {a b c d : ℝ} {w : ℂ}
    (hax : a < w.re) (hxb : w.re < b) (hcy : c < w.im) (hyd : w.im < d) :
    (((∫ x in a..b, ((x : ℂ) + (c : ℂ) * I - w)⁻¹) -
      (∫ x in a..b, ((x : ℂ) + (d : ℂ) * I - w)⁻¹)) +
      I * (∫ y in c..d, ((b : ℂ) + (y : ℂ) * I - w)⁻¹)) -
      I * (∫ y in c..d, ((a : ℂ) + (y : ℂ) * I - w)⁻¹) = 2 * Real.pi * I := by
  set u := w.re
  set v := w.im
  have h_horiz : ∀ y : ℝ, y ≠ v →
      ∫ x in a..b, ((x : ℂ) + (y : ℂ) * I - w)⁻¹ =
        ((1 / 2 : ℝ) * Real.log ((b - u) ^ 2 + (y - v) ^ 2) -
         (1 / 2 : ℝ) * Real.log ((a - u) ^ 2 + (y - v) ^ 2) : ℝ) -
        ((Real.arctan ((b - u) / (y - v)) - Real.arctan ((a - u) / (y - v)) : ℝ) : ℂ) * I := by
    intro y hyv
    have hyv_sq : 0 < (y - v) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hyv)
    set F : ℝ → ℂ := fun x =>
      (((1 / 2 : ℝ) * Real.log ((x - u) ^ 2 + (y - v) ^ 2) : ℝ) : ℂ) -
      ((Real.arctan ((x - u) / (y - v)) : ℝ) : ℂ) * I
    have hderiv : ∀ x : ℝ, HasDerivAt F (((x : ℂ) + (y : ℂ) * I - w)⁻¹) x := by
      intro x
      have hpos : 0 < (x - u) ^ 2 + (y - v) ^ 2 := by positivity
      have hd1 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.log ((x - u) ^ 2 + (y - v) ^ 2))
          ((x - u) / ((x - u) ^ 2 + (y - v) ^ 2)) x := by
        have hq : HasDerivAt (fun x : ℝ => (x - u) ^ 2 + (y - v) ^ 2) (2 * (x - u)) x := by
          have := ((hasDerivAt_id x).sub_const u).pow 2
          simpa [pow_one] using this.add_const ((y - v) ^ 2)
        refine ((hq.log hpos.ne').const_mul (1 / 2 : ℝ)).congr_deriv ?_
        field_simp [hpos.ne']
      have hd2 : HasDerivAt (fun x : ℝ => Real.arctan ((x - u) / (y - v)))
          ((y - v) / ((x - u) ^ 2 + (y - v) ^ 2)) x := by
        have hl : HasDerivAt (fun x : ℝ => (x - u) / (y - v)) (1 / (y - v)) x :=
          ((hasDerivAt_id x).sub_const u).div_const (y - v)
        refine hl.arctan.congr_deriv ?_
        have hne : y - v ≠ 0 := sub_ne_zero.mpr hyv
        have h1 : 1 + ((x - u) / (y - v)) ^ 2 = ((x - u) ^ 2 + (y - v) ^ 2) / (y - v) ^ 2 := by
          field_simp [hne]; ring
        rw [h1]; field_simp [hne, hpos.ne']
      have hF : HasDerivAt F
          (((x - u) / ((x - u) ^ 2 + (y - v) ^ 2) : ℝ) -
           ((y - v) / ((x - u) ^ 2 + (y - v) ^ 2) : ℝ) * I) x :=
        (hd1.ofReal_comp).sub ((hd2.ofReal_comp).mul_const I)
      refine hF.congr_deriv ?_
      have hdecomp : (x : ℂ) + (y : ℂ) * I - w = ((x - u : ℝ) : ℂ) + ((y - v : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp [u, v]
      rw [hdecomp]
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.inv_re, Complex.add_re, Complex.add_im,
          Complex.normSq_apply]
        ring
      · simp only [Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.inv_im, Complex.add_re, Complex.add_im,
          Complex.normSq_apply]
        ring
    have hcont : Continuous (fun x : ℝ => ((x : ℂ) + (y : ℂ) * I - w)⁻¹) := by
      refine Continuous.inv₀ (by fun_prop) fun x h0 => ?_
      have him := congrArg Complex.im h0
      simp at him
      exact hyv (by linarith)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
      (hcont.intervalIntegrable a b)]
    simp only [F]; push_cast; ring
  have h_vert : ∀ x : ℝ, x ≠ u →
      I * ∫ y in c..d, ((x : ℂ) + (y : ℂ) * I - w)⁻¹ =
        ((1 / 2 : ℝ) * Real.log ((x - u) ^ 2 + (d - v) ^ 2) -
         (1 / 2 : ℝ) * Real.log ((x - u) ^ 2 + (c - v) ^ 2) : ℝ) +
        ((Real.arctan ((d - v) / (x - u)) - Real.arctan ((c - v) / (x - u)) : ℝ) : ℂ) * I := by
    intro x hxu
    rw [← intervalIntegral.integral_const_mul]
    have hxu_sq : 0 < (x - u) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxu)
    set G : ℝ → ℂ := fun y =>
      (((1 / 2 : ℝ) * Real.log ((x - u) ^ 2 + (y - v) ^ 2) : ℝ) : ℂ) +
      ((Real.arctan ((y - v) / (x - u)) : ℝ) : ℂ) * I
    have hderiv : ∀ y : ℝ, HasDerivAt G (I * ((x : ℂ) + (y : ℂ) * I - w)⁻¹) y := by
      intro y
      have hpos : 0 < (x - u) ^ 2 + (y - v) ^ 2 := by positivity
      have hd1 : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * Real.log ((x - u) ^ 2 + (y - v) ^ 2))
          ((y - v) / ((x - u) ^ 2 + (y - v) ^ 2)) y := by
        have hq : HasDerivAt (fun y : ℝ => (x - u) ^ 2 + (y - v) ^ 2) (2 * (y - v)) y := by
          have := ((hasDerivAt_id y).sub_const v).pow 2
          simpa [pow_one] using this.const_add ((x - u) ^ 2)
        refine ((hq.log hpos.ne').const_mul (1 / 2 : ℝ)).congr_deriv ?_
        field_simp [hpos.ne']
      have hd2 : HasDerivAt (fun y : ℝ => Real.arctan ((y - v) / (x - u)))
          ((x - u) / ((x - u) ^ 2 + (y - v) ^ 2)) y := by
        have hl : HasDerivAt (fun y : ℝ => (y - v) / (x - u)) (1 / (x - u)) y :=
          ((hasDerivAt_id y).sub_const v).div_const (x - u)
        refine hl.arctan.congr_deriv ?_
        have hne : x - u ≠ 0 := sub_ne_zero.mpr hxu
        have h1 : 1 + ((y - v) / (x - u)) ^ 2 = ((x - u) ^ 2 + (y - v) ^ 2) / (x - u) ^ 2 := by
          field_simp [hne]
        rw [h1]; field_simp [hne, hpos.ne']
      have hG : HasDerivAt G
          (((y - v) / ((x - u) ^ 2 + (y - v) ^ 2) : ℝ) +
           ((x - u) / ((x - u) ^ 2 + (y - v) ^ 2) : ℝ) * I) y :=
        (hd1.ofReal_comp).add ((hd2.ofReal_comp).mul_const I)
      refine hG.congr_deriv ?_
      have hdecomp : (x : ℂ) + (y : ℂ) * I - w = ((x - u : ℝ) : ℂ) + ((y - v : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp [u, v]
      rw [hdecomp]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.inv_re, Complex.inv_im, Complex.add_im,
          Complex.normSq_apply]
        ring
      · simp only [Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.inv_re, Complex.inv_im, Complex.add_re,
          Complex.normSq_apply]
        ring
    have hcont : Continuous (fun y : ℝ => I * ((x : ℂ) + (y : ℂ) * I - w)⁻¹) := by
      refine continuous_const.mul (Continuous.inv₀ (by fun_prop) fun y h0 => ?_)
      have hre := congrArg Complex.re h0
      simp at hre
      exact hxu (by linarith)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hderiv y)
      (hcont.intervalIntegrable c d)]
    simp only [G]; push_cast; ring
  rw [h_horiz c hcy.ne, h_horiz d hyd.ne', h_vert b hxb.ne', h_vert a hax.ne]
  have hatan : ∀ p q : ℝ, 0 < p → 0 < q →
      Real.arctan (p / q) + Real.arctan (q / p) = Real.pi / 2 := fun p q hp hq => by
    rw [show q / p = (p / q)⁻¹ by rw [inv_div]]
    exact arctan_add_arctan_inv_pos (div_pos hp hq)
  have h1 := hatan (b - u) (v - c) (sub_pos.mpr hxb) (sub_pos.mpr hcy)
  have h2 := hatan (u - a) (v - c) (sub_pos.mpr hax) (sub_pos.mpr hcy)
  have h3 := hatan (b - u) (d - v) (sub_pos.mpr hxb) (sub_pos.mpr hyd)
  have h4 := hatan (u - a) (d - v) (sub_pos.mpr hax) (sub_pos.mpr hyd)
  have hvc : v - c ≠ 0 := (sub_pos.mpr hcy).ne'
  have hcv : c - v ≠ 0 := by linarith
  have hdv : d - v ≠ 0 := (sub_pos.mpr hyd).ne'
  have hbu : b - u ≠ 0 := (sub_pos.mpr hxb).ne'
  have hua : u - a ≠ 0 := (sub_pos.mpr hax).ne'
  have hau : a - u ≠ 0 := by linarith
  have hneg1 : Real.arctan ((b - u) / (c - v)) = -Real.arctan ((b - u) / (v - c)) := by
    rw [← Real.arctan_neg]; congr 1; field_simp [hvc, hcv]; ring
  have hneg2 : Real.arctan ((a - u) / (c - v)) = Real.arctan ((u - a) / (v - c)) := by
    congr 1; field_simp [hvc, hcv]; ring
  have hneg3 : Real.arctan ((a - u) / (d - v)) = -Real.arctan ((u - a) / (d - v)) := by
    rw [← Real.arctan_neg]; congr 1; field_simp [hdv]; ring
  have hneg4 : Real.arctan ((c - v) / (b - u)) = -Real.arctan ((v - c) / (b - u)) := by
    rw [← Real.arctan_neg]; congr 1; field_simp [hbu]; ring
  have hneg5 : Real.arctan ((d - v) / (a - u)) = -Real.arctan ((d - v) / (u - a)) := by
    rw [← Real.arctan_neg]; congr 1; field_simp [hau, hua]; ring
  have hneg6 : Real.arctan ((c - v) / (a - u)) = Real.arctan ((v - c) / (u - a)) := by
    congr 1; field_simp [hau, hua]; ring
  rw [hneg1, hneg2, hneg3, hneg4, hneg5, hneg6]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  · simp only [Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero,
      zero_mul, sub_zero, Complex.re_ofNat, Complex.im_ofNat]
    linarith

private lemma integral_boundary_rect_inv_sub_sq {a b c d : ℝ} {w : ℂ}
    (hax : a ≠ w.re) (hbx : b ≠ w.re) (hcy : c ≠ w.im) (hdy : d ≠ w.im) :
    (((∫ x in a..b, (((x : ℂ) + (c : ℂ) * I - w) ^ 2)⁻¹) -
      (∫ x in a..b, (((x : ℂ) + (d : ℂ) * I - w) ^ 2)⁻¹)) +
      I * (∫ y in c..d, (((b : ℂ) + (y : ℂ) * I - w) ^ 2)⁻¹)) -
      I * (∫ y in c..d, (((a : ℂ) + (y : ℂ) * I - w) ^ 2)⁻¹) = 0 := by
  have h_horiz : ∀ y : ℝ, y ≠ w.im →
      ∫ x in a..b, (((x : ℂ) + (y : ℂ) * I - w) ^ 2)⁻¹ =
        -((b : ℂ) + (y : ℂ) * I - w)⁻¹ + ((a : ℂ) + (y : ℂ) * I - w)⁻¹ := by
    intro y hy
    have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I - w ≠ 0 := fun x h0 =>
      hy (by have := congrArg Complex.im h0; simp at this; linarith)
    have hderiv : ∀ x : ℝ, HasDerivAt (fun x : ℝ => -((x : ℂ) + (y : ℂ) * I - w)⁻¹)
        ((((x : ℂ) + (y : ℂ) * I - w) ^ 2)⁻¹) x := by
      intro x
      have hl : HasDerivAt (fun x : ℝ => (x : ℂ) + (y : ℂ) * I - w) 1 x := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)).sub_const w
      have hi : HasDerivAt (fun x : ℝ => -((x : ℂ) + (y : ℂ) * I - w)⁻¹)
          (-(-(1 : ℂ) / ((x : ℂ) + (y : ℂ) * I - w) ^ 2)) x := (hl.inv (hne x)).neg
      refine hi.congr_deriv ?_
      field_simp [hne x]
    have hcont : Continuous (fun x : ℝ => (((x : ℂ) + (y : ℂ) * I - w) ^ 2)⁻¹) :=
      Continuous.inv₀ (by fun_prop) (fun x => pow_ne_zero 2 (hne x))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
      (hcont.intervalIntegrable a b)]
    ring
  have h_vert : ∀ x : ℝ, x ≠ w.re →
      I * ∫ y in c..d, (((x : ℂ) + (y : ℂ) * I - w) ^ 2)⁻¹ =
        -((x : ℂ) + (d : ℂ) * I - w)⁻¹ + ((x : ℂ) + (c : ℂ) * I - w)⁻¹ := by
    intro x hx
    rw [← intervalIntegral.integral_const_mul]
    have hne : ∀ y : ℝ, (x : ℂ) + (y : ℂ) * I - w ≠ 0 := fun y h0 =>
      hx (by have := congrArg Complex.re h0; simp at this; linarith)
    have hderiv : ∀ y : ℝ, HasDerivAt (fun y : ℝ => -((x : ℂ) + (y : ℂ) * I - w)⁻¹)
        (I * (((x : ℂ) + (y : ℂ) * I - w) ^ 2)⁻¹) y := by
      intro y
      have hl : HasDerivAt (fun y : ℝ => (x : ℂ) + (y : ℂ) * I - w) I y := by
        simpa using (((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)).sub_const w
      have hi : HasDerivAt (fun y : ℝ => -((x : ℂ) + (y : ℂ) * I - w)⁻¹)
          (-(-(I : ℂ) / ((x : ℂ) + (y : ℂ) * I - w) ^ 2)) y := (hl.inv (hne y)).neg
      refine hi.congr_deriv ?_
      field_simp [hne y]
    have hcont : Continuous (fun y : ℝ => I * (((x : ℂ) + (y : ℂ) * I - w) ^ 2)⁻¹) :=
      continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun y => pow_ne_zero 2 (hne y)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hderiv y)
      (hcont.intervalIntegrable c d)]
    ring
  rw [h_horiz c hcy, h_horiz d hdy, h_vert b hbx, h_vert a hax]
  ring

private noncomputable def cauchyR (γ : ℝ) (z : ℂ) : ℂ :=
  2 / ((z - (γ : ℂ) * I) ^ 2 * ((z - (γ : ℂ) * I) ^ 2 - 1))

private noncomputable def cauchyRtilde (γ : ℝ) (z : ℂ) : ℂ :=
  2 / ((z + (γ : ℂ) * I) ^ 2 * ((z + (γ : ℂ) * I) ^ 2 - 1))

private noncomputable def cauchyW (γ x : ℝ) : ℝ :=
  2 * (cauchyR γ x).re

private lemma cauchyR_add_Rtilde_real (γ x : ℝ) :
    cauchyR γ x + cauchyRtilde γ x = (cauchyW γ x : ℂ) := by
  have hconj : cauchyRtilde γ x = starRingEnd ℂ (cauchyR γ x) := by
    simp only [cauchyR, cauchyRtilde, map_div₀, map_ofNat, map_mul, map_pow, map_sub, map_one,
      Complex.conj_ofReal, Complex.conj_I]
    ring_nf
  rw [hconj, Complex.add_conj, cauchyW]

private lemma cauchyW_pos_of_abs_ge {γ ρ x : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ)
    (hγρ : 6 * γ ^ 2 ≤ ρ) (hx : 1 + ρ ≤ |x|) : 0 < cauchyW γ x := by
  have hsq : (1 + ρ) ^ 2 ≤ x ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_pos (by linarith : 0 < 1 + ρ)]; exact hx)
  set z : ℂ := (x : ℂ) - (γ : ℂ) * I
  set d : ℂ := z ^ 2 * (z ^ 2 - 1)
  have hd_re : d.re = x ^ 4 - (1 + 6 * γ ^ 2) * x ^ 2 + γ ^ 2 * (γ ^ 2 + 1) := by
    simp only [d, z, sq, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.one_im]
    ring
  have hd_re_pos : 0 < d.re := by
    rw [hd_re]
    have hx2_pos : 0 < x ^ 2 := by nlinarith
    have h1 : 1 + 6 * γ ^ 2 ≤ 1 + ρ := by linarith
    have h2 : (1 + ρ) * x ^ 2 < x ^ 4 := by
      have : 1 + ρ < (1 + ρ) ^ 2 := by nlinarith
      nlinarith
    nlinarith [sq_nonneg γ]
  have hd_ne : d ≠ 0 := fun h0 => hd_re_pos.ne' (by simp [h0])
  have hre : (cauchyR γ x).re = 2 * d.re / Complex.normSq d := by
    have h1 : cauchyR γ x = 2 * d⁻¹ := by rfl
    rw [h1, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, Complex.inv_re]
    ring
  rw [cauchyW, hre]
  have hnsq : 0 < Complex.normSq d := Complex.normSq_pos.mpr hd_ne
  positivity

private lemma cauchyR_partial_frac {γ : ℝ} {z : ℂ}
    (h0 : z ≠ (γ : ℂ) * I) (h1 : z ≠ 1 + (γ : ℂ) * I) (h2 : z ≠ -1 + (γ : ℂ) * I) :
    cauchyR γ z = (z - (1 + (γ : ℂ) * I))⁻¹ - (z - (-1 + (γ : ℂ) * I))⁻¹ -
      2 * ((z - (γ : ℂ) * I) ^ 2)⁻¹ := by
  have hw0 : z - (γ : ℂ) * I ≠ 0 := sub_ne_zero.mpr h0
  have hw1 : z - (1 + (γ : ℂ) * I) ≠ 0 := sub_ne_zero.mpr h1
  have hw2 : z - (-1 + (γ : ℂ) * I) ≠ 0 := sub_ne_zero.mpr h2
  have hfac : (z - (γ : ℂ) * I) ^ 2 - 1 = (z - (1 + (γ : ℂ) * I)) * (z - (-1 + (γ : ℂ) * I)) := by
    ring
  simp only [cauchyR, hfac]
  field_simp [hw0, hw1, hw2]
  ring

private lemma pick_rect_identity {g : ℂ → ℂ} {γ δ M : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 4) (hδ0 : 0 < δ) (hM4 : 4 ≤ M)
    (hg_diff : ∀ z : ℂ, -δ < z.im → DifferentiableAt ℂ g z) :
    (((∫ x in (-M)..M, g (x : ℂ) * (cauchyR γ x + cauchyRtilde γ x)) -
      (∫ x in (-M)..M, g ((x : ℂ) + (M : ℂ) * I) *
        (cauchyR γ ((x : ℂ) + (M : ℂ) * I) + cauchyRtilde γ ((x : ℂ) + (M : ℂ) * I)))) +
      I * (∫ y in (0 : ℝ)..M, g ((M : ℂ) + (y : ℂ) * I) *
        (cauchyR γ ((M : ℂ) + (y : ℂ) * I) + cauchyRtilde γ ((M : ℂ) + (y : ℂ) * I)))) -
      I * (∫ y in (0 : ℝ)..M, g ((-M : ℂ) + (y : ℂ) * I) *
        (cauchyR γ ((-M : ℂ) + (y : ℂ) * I) + cauchyRtilde γ ((-M : ℂ) + (y : ℂ) * I))) =
    2 * Real.pi * I * (g (1 + (γ : ℂ) * I) - g (-1 + (γ : ℂ) * I) - 2 * deriv g ((γ : ℂ) * I)) := by
  have hM_pos : 0 < M := by linarith
  set z₀ : ℂ := (γ : ℂ) * I
  set z₁ : ℂ := 1 + (γ : ℂ) * I
  set z₂ : ℂ := -1 + (γ : ℂ) * I
  set za : ℂ := (-M : ℂ) + (0 : ℂ) * I
  set zb : ℂ := (M : ℂ) + (M : ℂ) * I
  have hza_re : za.re = -M := by simp [za]
  have hza_im : za.im = 0 := by simp [za]
  have hzb_re : zb.re = M := by simp [zb]
  have hzb_im : zb.im = M := by simp [zb]
  have hRtilde_zero :
      (((∫ x in (-M)..M, g ((x : ℂ) + (0 : ℂ) * I) * cauchyRtilde γ ((x : ℂ) + (0 : ℂ) * I)) -
        (∫ x in (-M)..M, g ((x : ℂ) + (M : ℂ) * I) * cauchyRtilde γ ((x : ℂ) + (M : ℂ) * I))) +
        I * (∫ y in (0 : ℝ)..M, g ((M : ℂ) + (y : ℂ) * I) * cauchyRtilde γ ((M : ℂ) + (y : ℂ) * I))) -
        I * (∫ y in (0 : ℝ)..M, g ((-M : ℂ) + (y : ℂ) * I) * cauchyRtilde γ ((-M : ℂ) + (y : ℂ) * I)) = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (fun z => g z * cauchyRtilde γ z) za zb ?_
    · simpa only [hza_re, hza_im, hzb_re, hzb_im, smul_eq_mul, Complex.ofReal_neg,
        Complex.ofReal_zero] using h
    · intro z hz
      have hzim : 0 ≤ z.im := by
        have := hz.2; rw [hza_im, hzb_im, Set.uIcc_of_le hM_pos.le] at this; exact this.1
      have hg_z : DifferentiableAt ℂ g z := hg_diff z (by linarith)
      have hne1 : z + (γ : ℂ) * I ≠ 0 := fun h0 => by
        have := congrArg Complex.im h0; simp at this; linarith
      have hne2 : (z + (γ : ℂ) * I) ^ 2 - 1 ≠ 0 := fun h0 => by
        rcases sq_eq_one_iff.mp (sub_eq_zero.mp h0) with hp | hm
        · have := congrArg Complex.im hp; simp at this; linarith
        · have := congrArg Complex.im hm; simp at this; linarith
      have hRt : DifferentiableAt ℂ (cauchyRtilde γ) z := by
        unfold cauchyRtilde
        refine (differentiableAt_const _).div ?_ (mul_ne_zero (pow_ne_zero 2 hne1) hne2)
        exact ((differentiableAt_id.add_const _).pow 2).mul
          (((differentiableAt_id.add_const _).pow 2).sub_const 1)
      exact (hg_z.mul hRt).differentiableWithinAt
  set hfun : ℂ → ℂ := fun z =>
    dslope g z₁ z - dslope g z₂ z - 2 * dslope (dslope g z₀) z₀ z
  have hh_cont_diff : ∀ z : ℂ, -δ < z.im → DifferentiableAt ℂ hfun z := by
    intro z hz
    have hopen : IsOpen {w : ℂ | -δ < w.im} := isOpen_lt continuous_const Complex.continuous_im
    have hg_on : DifferentiableOn ℂ g {w : ℂ | -δ < w.im} :=
      fun w hw => (hg_diff w hw).differentiableWithinAt
    have hd1 := (Complex.differentiableOn_dslope (c := z₁) (hopen.mem_nhds (by simp [z₁]; linarith))).mpr hg_on
    have hd2 := (Complex.differentiableOn_dslope (c := z₂) (hopen.mem_nhds (by simp [z₂]; linarith))).mpr hg_on
    have hd0 := (Complex.differentiableOn_dslope (c := z₀) (hopen.mem_nhds (by simp [z₀]; linarith))).mpr hg_on
    have hd00 := (Complex.differentiableOn_dslope (c := z₀) (hopen.mem_nhds (by simp [z₀]; linarith))).mpr hd0
    exact ((hd1.differentiableAt (hopen.mem_nhds hz)).sub
      (hd2.differentiableAt (hopen.mem_nhds hz))).sub
      ((hd00.differentiableAt (hopen.mem_nhds hz)).const_mul 2)
  have hh_zero :
      (((∫ x in (-M)..M, hfun ((x : ℂ) + (0 : ℂ) * I)) -
        (∫ x in (-M)..M, hfun ((x : ℂ) + (M : ℂ) * I))) +
        I * (∫ y in (0 : ℝ)..M, hfun ((M : ℂ) + (y : ℂ) * I))) -
        I * (∫ y in (0 : ℝ)..M, hfun ((-M : ℂ) + (y : ℂ) * I)) = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn hfun za zb ?_
    · simpa only [hza_re, hza_im, hzb_re, hzb_im, smul_eq_mul, Complex.ofReal_neg,
        Complex.ofReal_zero] using h
    · intro z hz
      have hzim : 0 ≤ z.im := by
        have := hz.2; rw [hza_im, hzb_im, Set.uIcc_of_le hM_pos.le] at this; exact this.1
      exact (hh_cont_diff z (by linarith)).differentiableWithinAt
  have hdecomp : ∀ z : ℂ, z ≠ z₀ → z ≠ z₁ → z ≠ z₂ →
      g z * cauchyR γ z =
        hfun z + g z₁ * (z - z₁)⁻¹ - g z₂ * (z - z₂)⁻¹ -
          2 * g z₀ * ((z - z₀) ^ 2)⁻¹ - 2 * deriv g z₀ * (z - z₀)⁻¹ := by
    intro z h0 h1 h2
    rw [cauchyR_partial_frac h0 h1 h2]
    simp only [hfun, dslope_of_ne _ h1, dslope_of_ne _ h2, dslope_of_ne _ h0,
      slope_def_field, dslope_same]
    have h0' : z - z₀ ≠ 0 := sub_ne_zero.mpr h0
    have h1' : z - z₁ ≠ 0 := sub_ne_zero.mpr h1
    have h2' : z - z₂ ≠ 0 := sub_ne_zero.mpr h2
    change g z * ((z - z₁)⁻¹ - (z - z₂)⁻¹ - 2 * ((z - z₀) ^ 2)⁻¹) = _
    field_simp [h0', h1', h2']
    ring
  have hP1 := integral_boundary_rect_inv_sub (a := -M) (b := M) (c := 0) (d := M) (w := z₁)
    (by simp [z₁]; linarith) (by simp [z₁]; linarith) (by simp [z₁]; linarith) (by simp [z₁]; linarith)
  have hP2 := integral_boundary_rect_inv_sub (a := -M) (b := M) (c := 0) (d := M) (w := z₂)
    (by simp [z₂]; linarith) (by simp [z₂]; linarith) (by simp [z₂]; linarith) (by simp [z₂]; linarith)
  have hP0 := integral_boundary_rect_inv_sub (a := -M) (b := M) (c := 0) (d := M) (w := z₀)
    (by simp [z₀]; linarith) (by simp [z₀]; linarith) (by simp [z₀]; linarith) (by simp [z₀]; linarith)
  have hP0sq := integral_boundary_rect_inv_sub_sq (a := -M) (b := M) (c := 0) (d := M) (w := z₀)
    (by simp [z₀]; linarith) (by simp [z₀]; linarith) (by simp [z₀]; linarith) (by simp [z₀]; linarith)
  have h_edge_split : ∀ (p : ℝ → ℂ) (a' b' : ℝ),
      ContinuousOn p (uIcc a' b') →
      (∀ t ∈ uIcc a' b', 0 ≤ (p t).im) →
      (∀ t ∈ uIcc a' b', p t ≠ z₀ ∧ p t ≠ z₁ ∧ p t ≠ z₂) →
      ∫ t in a'..b', g (p t) * (cauchyR γ (p t) + cauchyRtilde γ (p t)) =
        (∫ t in a'..b', g (p t) * cauchyRtilde γ (p t)) +
        (∫ t in a'..b', hfun (p t)) +
        g z₁ * (∫ t in a'..b', (p t - z₁)⁻¹) -
        g z₂ * (∫ t in a'..b', (p t - z₂)⁻¹) -
        2 * g z₀ * (∫ t in a'..b', ((p t - z₀) ^ 2)⁻¹) -
        2 * deriv g z₀ * (∫ t in a'..b', (p t - z₀)⁻¹) := by
    intro p a' b' hp hpi hpne
    have hint_Rt : IntervalIntegrable (fun t => g (p t) * cauchyRtilde γ (p t)) volume a' b' := by
      refine ContinuousOn.intervalIntegrable fun t ht => ?_
      have hgt : ContinuousAt g (p t) := (hg_diff _ (by linarith [hpi t ht])).continuousAt
      have hne1 : p t + (γ : ℂ) * I ≠ 0 := fun h0 => by
        have := congrArg Complex.im h0; simp at this; linarith [hpi t ht]
      have hne2 : (p t + (γ : ℂ) * I) ^ 2 - 1 ≠ 0 := fun h0 => by
        rcases sq_eq_one_iff.mp (sub_eq_zero.mp h0) with h1 | h2
        · have := congrArg Complex.im h1; simp at this; linarith [hpi t ht]
        · have := congrArg Complex.im h2; simp at this; linarith [hpi t ht]
      have hRt : ContinuousAt (cauchyRtilde γ) (p t) := by
        unfold cauchyRtilde
        refine continuousAt_const.div ?_ (mul_ne_zero (pow_ne_zero 2 hne1) hne2)
        exact ((continuousAt_id.add continuousAt_const).pow 2).mul
          (((continuousAt_id.add continuousAt_const).pow 2).sub continuousAt_const)
      exact (hgt.mul hRt).comp_continuousWithinAt (hp t ht)
    have hint_h : IntervalIntegrable (fun t => hfun (p t)) volume a' b' :=
      ContinuousOn.intervalIntegrable fun t ht =>
        (hh_cont_diff _ (by linarith [hpi t ht])).continuousAt.comp_continuousWithinAt (hp t ht)
    have hint_p1 : IntervalIntegrable (fun t => g z₁ * (p t - z₁)⁻¹) volume a' b' :=
      ContinuousOn.intervalIntegrable fun t ht =>
        continuousWithinAt_const.mul
          (((hp t ht).sub continuousWithinAt_const).inv₀ (sub_ne_zero.mpr (hpne t ht).2.1))
    have hint_p2 : IntervalIntegrable (fun t => g z₂ * (p t - z₂)⁻¹) volume a' b' :=
      ContinuousOn.intervalIntegrable fun t ht =>
        continuousWithinAt_const.mul
          (((hp t ht).sub continuousWithinAt_const).inv₀ (sub_ne_zero.mpr (hpne t ht).2.2))
    have hint_p0sq : IntervalIntegrable (fun t => 2 * g z₀ * ((p t - z₀) ^ 2)⁻¹) volume a' b' :=
      ContinuousOn.intervalIntegrable fun t ht =>
        continuousWithinAt_const.mul
          ((((hp t ht).sub continuousWithinAt_const).pow 2).inv₀
            (pow_ne_zero 2 (sub_ne_zero.mpr (hpne t ht).1)))
    have hint_p0 : IntervalIntegrable (fun t => 2 * deriv g z₀ * (p t - z₀)⁻¹) volume a' b' :=
      ContinuousOn.intervalIntegrable fun t ht =>
        continuousWithinAt_const.mul
          (((hp t ht).sub continuousWithinAt_const).inv₀ (sub_ne_zero.mpr (hpne t ht).1))
    have hcongr : ∫ t in a'..b', g (p t) * (cauchyR γ (p t) + cauchyRtilde γ (p t)) =
        ∫ t in a'..b', ((((g (p t) * cauchyRtilde γ (p t) + hfun (p t)) +
          g z₁ * (p t - z₁)⁻¹) - g z₂ * (p t - z₂)⁻¹) -
          2 * g z₀ * ((p t - z₀) ^ 2)⁻¹) - 2 * deriv g z₀ * (p t - z₀)⁻¹ := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      have hne := hpne t ht
      rw [mul_add, hdecomp (p t) hne.1 hne.2.1 hne.2.2]
      ring
    rw [hcongr]
    rw [intervalIntegral.integral_sub ((((hint_Rt.add hint_h).add hint_p1).sub hint_p2).sub hint_p0sq) hint_p0]
    rw [intervalIntegral.integral_sub (((hint_Rt.add hint_h).add hint_p1).sub hint_p2) hint_p0sq]
    rw [intervalIntegral.integral_sub ((hint_Rt.add hint_h).add hint_p1) hint_p2]
    rw [intervalIntegral.integral_add (hint_Rt.add hint_h) hint_p1]
    rw [intervalIntegral.integral_add hint_Rt hint_h]
    simp only [intervalIntegral.integral_const_mul]
  have hbot := h_edge_split (fun x : ℝ => (x : ℂ) + (0 : ℂ) * I) (-M) M (by fun_prop)
    (fun t _ => by simp) (fun t _ => by
      refine ⟨?_, ?_, ?_⟩ <;> intro h0 <;> (have := congrArg Complex.im h0; simp [z₀, z₁, z₂] at this; linarith))
  have htop := h_edge_split (fun x : ℝ => (x : ℂ) + (M : ℂ) * I) (-M) M (by fun_prop)
    (fun t _ => by simp; linarith) (fun t _ => by
      refine ⟨?_, ?_, ?_⟩ <;> intro h0 <;> (have := congrArg Complex.im h0; simp [z₀, z₁, z₂] at this; linarith))
  have hright := h_edge_split (fun y : ℝ => (M : ℂ) + (y : ℂ) * I) 0 M (by fun_prop)
    (fun t ht => by rw [Set.uIcc_of_le hM_pos.le] at ht; simp; exact ht.1)
    (fun t _ => by
      refine ⟨?_, ?_, ?_⟩ <;> intro h0 <;> (have := congrArg Complex.re h0; simp [z₀, z₁, z₂] at this; linarith))
  have hleft := h_edge_split (fun y : ℝ => (-M : ℂ) + (y : ℂ) * I) 0 M (by fun_prop)
    (fun t ht => by rw [Set.uIcc_of_le hM_pos.le] at ht; simp; exact ht.1)
    (fun t _ => by
      refine ⟨?_, ?_, ?_⟩ <;> intro h0 <;> (have := congrArg Complex.re h0; simp [z₀, z₁, z₂] at this; linarith))
  have hbot' : ∫ x in (-M)..M, g (x : ℂ) * (cauchyR γ x + cauchyRtilde γ x) =
      ∫ x in (-M)..M, g ((x : ℂ) + (0 : ℂ) * I) *
        (cauchyR γ ((x : ℂ) + (0 : ℂ) * I) + cauchyRtilde γ ((x : ℂ) + (0 : ℂ) * I)) := by
    simp only [zero_mul, add_zero]
  rw [hbot', hbot, htop, hright, hleft]
  simp only [Complex.ofReal_neg, Complex.ofReal_zero] at hP1 hP2 hP0sq hP0
  linear_combination hRtilde_zero + hh_zero + g z₁ * hP1 - g z₂ * hP2 -
    2 * g z₀ * hP0sq - 2 * deriv g z₀ * hP0

private lemma pick_fixed_gamma_delta {f : ℂ → ℂ} {ρ C R₀ γ δ : ℝ}
    (hρ : 0 < ρ) (hC : 0 < C) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 4) (hγρ : 6 * γ ^ 2 ≤ ρ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hf_uhp : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ f z)
    (hf_im_nonneg : ∀ z : ℂ, 0 < z.im → 0 ≤ (f z).im)
    (hf_growth : ∀ z : ℂ, 0 < z.im → R₀ ≤ ‖z‖ → ‖f z‖ ≤ C * ‖z‖) :
    ∫ x in -(1 + ρ)..(1 + ρ), (f ((x : ℂ) + (δ : ℂ) * I)).im * cauchyW γ x ≤
      2 * Real.pi *
        (f (1 + ((δ + γ : ℝ) : ℂ) * I) - f (-1 + ((δ + γ : ℝ) : ℂ) * I) -
          2 * deriv f (((δ + γ : ℝ) : ℂ) * I)).re := by
  set g : ℂ → ℂ := fun z => f (z + (δ : ℂ) * I)
  have hg_diff : ∀ z : ℂ, -δ < z.im → DifferentiableAt ℂ g z := fun z hz =>
    (hf_uhp _ (by simp; linarith)).comp z (differentiableAt_id.add_const _)
  have hg_deriv : ∀ z : ℂ, deriv g z = deriv f (z + (δ : ℂ) * I) := fun z => by
    simpa [g] using deriv_comp_add_const f ((δ : ℂ) * I) z
  set z₀ : ℂ := (γ : ℂ) * I
  set z₁ : ℂ := 1 + (γ : ℂ) * I
  set z₂ : ℂ := -1 + (γ : ℂ) * I
  have h_outer_bound : ∀ M : ℝ, max (max R₀ (1 + ρ)) 4 ≤ M →
      ∫ x in -(1 + ρ)..(1 + ρ), (g x).im * cauchyW γ x ≤
        2 * Real.pi * (g z₁ - g z₂ - 2 * deriv g z₀).re + 1000 * C / M ^ 2 := by
    intro M hM
    have hM_R0 : R₀ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
    have hM_rho : 1 + ρ ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
    have hM4 : (4 : ℝ) ≤ M := le_trans (le_max_right _ _) hM
    have hM_pos : 0 < M := by linarith
    have hK_bound : ∀ z : ℂ, M ≤ ‖z‖ → ‖cauchyR γ z + cauchyRtilde γ z‖ ≤ 64 / M ^ 4 := by
      intro z hz
      have h1' : ∀ s : ℝ, |s| ≤ 1 / 4 →
          ‖(2 : ℂ) / ((z + (s : ℂ) * I) ^ 2 * ((z + (s : ℂ) * I) ^ 2 - 1))‖ ≤ 32 / M ^ 4 := by
        intro s hs
        have hzw : 3 * M / 4 ≤ ‖z + (s : ℂ) * I‖ := by
          have htri := norm_sub_norm_le z (-(s : ℂ) * I)
          rw [show z - -(s : ℂ) * I = z + (s : ℂ) * I by ring] at htri
          have : ‖-(s : ℂ) * I‖ = |s| := by simp
          linarith
        have hsq_ge : M ^ 2 / 2 ≤ ‖(z + (s : ℂ) * I) ^ 2‖ := by rw [norm_pow]; nlinarith
        have hsq1_ge : M ^ 2 / 4 ≤ ‖(z + (s : ℂ) * I) ^ 2 - 1‖ := by
          have htri := norm_sub_norm_le ((z + (s : ℂ) * I) ^ 2) 1
          rw [norm_one] at htri; nlinarith
        have hden_ge : M ^ 4 / 8 ≤ ‖(z + (s : ℂ) * I) ^ 2 * ((z + (s : ℂ) * I) ^ 2 - 1)‖ := by
          rw [norm_mul]; nlinarith
        rw [norm_div, Complex.norm_ofNat]
        calc (2 : ℝ) / ‖(z + (s : ℂ) * I) ^ 2 * ((z + (s : ℂ) * I) ^ 2 - 1)‖
            ≤ 2 / (M ^ 4 / 8) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
          _ = 16 / M ^ 4 := by ring
          _ ≤ 32 / M ^ 4 := by gcongr; norm_num
      have hR : ‖cauchyR γ z‖ ≤ 32 / M ^ 4 := by
        have := h1' (-γ) (by rw [abs_neg, abs_of_pos hγ0]; exact hγ1)
        convert this using 2; unfold cauchyR; push_cast; ring
      have hRt : ‖cauchyRtilde γ z‖ ≤ 32 / M ^ 4 := h1' γ (by rw [abs_of_pos hγ0]; exact hγ1)
      calc ‖cauchyR γ z + cauchyRtilde γ z‖ ≤ ‖cauchyR γ z‖ + ‖cauchyRtilde γ z‖ := norm_add_le _ _
        _ ≤ 32 / M ^ 4 + 32 / M ^ 4 := add_le_add hR hRt
        _ = 64 / M ^ 4 := by ring
    have h_int_bound : ∀ z : ℂ, 0 ≤ z.im → M ≤ ‖z‖ → ‖z‖ ≤ 2 * M →
        ‖g z * (cauchyR γ z + cauchyRtilde γ z)‖ ≤ 192 * C / M ^ 3 := by
      intro z hzim hzge hzle
      have hzd_im : 0 < (z + (δ : ℂ) * I).im := by simp; linarith
      have hzd_ge : R₀ ≤ ‖z + (δ : ℂ) * I‖ := by
        have h1 : ‖z‖ ^ 2 ≤ ‖z + (δ : ℂ) * I‖ ^ 2 := by
          simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
          nlinarith
        nlinarith [norm_nonneg z, norm_nonneg (z + (δ : ℂ) * I)]
      have hzd_le : ‖z + (δ : ℂ) * I‖ ≤ 3 * M := by
        calc ‖z + (δ : ℂ) * I‖ ≤ ‖z‖ + ‖(δ : ℂ) * I‖ := norm_add_le _ _
          _ = ‖z‖ + δ := by simp [abs_of_pos hδ0]
          _ ≤ 3 * M := by linarith
      have hgz : ‖g z‖ ≤ 3 * C * M := by
        calc ‖g z‖ ≤ C * ‖z + (δ : ℂ) * I‖ := hf_growth _ hzd_im hzd_ge
          _ ≤ C * (3 * M) := mul_le_mul_of_nonneg_left hzd_le hC.le
          _ = 3 * C * M := by ring
      calc ‖g z * (cauchyR γ z + cauchyRtilde γ z)‖
          = ‖g z‖ * ‖cauchyR γ z + cauchyRtilde γ z‖ := norm_mul _ _
        _ ≤ (3 * C * M) * (64 / M ^ 4) :=
            mul_le_mul hgz (hK_bound z hzge) (norm_nonneg _) (by positivity)
        _ = 192 * C / M ^ 3 := by field_simp [hM_pos.ne']; ring
    have htop_norm : ‖∫ x in (-M)..M, g ((x : ℂ) + (M : ℂ) * I) *
        (cauchyR γ ((x : ℂ) + (M : ℂ) * I) + cauchyRtilde γ ((x : ℂ) + (M : ℂ) * I))‖ ≤
        384 * C / M ^ 2 := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 192 * C / M ^ 3)
        (a := -M) (b := M) fun x hx => by
          rw [Set.uIoc_of_le (by linarith)] at hx
          apply h_int_bound
          · have him : ((x : ℂ) + (M : ℂ) * I).im = M := by
              simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
                Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
            linarith
          · have him : ((x : ℂ) + (M : ℂ) * I).im = M := by
              simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
                Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
            have habs : M ≤ |((x : ℂ) + (M : ℂ) * I).im| := by rw [him, abs_of_pos hM_pos]
            exact le_trans habs (Complex.abs_im_le_norm _)
          · calc ‖(x : ℂ) + (M : ℂ) * I‖ ≤ ‖(x : ℂ)‖ + ‖(M : ℂ) * I‖ := norm_add_le _ _
              _ = |x| + M := by
                  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
                    Real.norm_of_nonneg hM_pos.le, Complex.norm_I, mul_one]
              _ ≤ 2 * M := by
                  have : |x| ≤ M := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
                  linarith
      calc _ ≤ (192 * C / M ^ 3) * |M - -M| := h
        _ = (192 * C / M ^ 3) * (2 * M) := by
            rw [show M - -M = 2 * M by ring, abs_of_pos (by linarith)]
        _ = 384 * C / M ^ 2 := by field_simp [hM_pos.ne']; ring
    have hright_norm : ‖I * ∫ y in (0 : ℝ)..M, g ((M : ℂ) + (y : ℂ) * I) *
        (cauchyR γ ((M : ℂ) + (y : ℂ) * I) + cauchyRtilde γ ((M : ℂ) + (y : ℂ) * I))‖ ≤
        192 * C / M ^ 2 := by
      rw [norm_mul, Complex.norm_I, one_mul]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 192 * C / M ^ 3)
        (a := (0 : ℝ)) (b := M) fun y hy => by
          rw [Set.uIoc_of_le hM_pos.le] at hy
          apply h_int_bound
          · have him : ((M : ℂ) + (y : ℂ) * I).im = y := by
              simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
                Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
            linarith [hy.1]
          · have hre : ((M : ℂ) + (y : ℂ) * I).re = M := by
              simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
            have habs : M ≤ |((M : ℂ) + (y : ℂ) * I).re| := by rw [hre, abs_of_pos hM_pos]
            exact le_trans habs (Complex.abs_re_le_norm _)
          · calc ‖(M : ℂ) + (y : ℂ) * I‖ ≤ ‖(M : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
              _ = M + y := by
                  rw [Complex.norm_real, Real.norm_of_nonneg hM_pos.le, norm_mul,
                    Complex.norm_real, Real.norm_of_nonneg hy.1.le, Complex.norm_I, mul_one]
              _ ≤ 2 * M := by linarith [hy.2]
      calc _ ≤ (192 * C / M ^ 3) * |M - 0| := h
        _ = (192 * C / M ^ 3) * M := by rw [sub_zero, abs_of_pos hM_pos]
        _ = 192 * C / M ^ 2 := by field_simp [hM_pos.ne']
    have hleft_norm : ‖I * ∫ y in (0 : ℝ)..M, g ((-M : ℂ) + (y : ℂ) * I) *
        (cauchyR γ ((-M : ℂ) + (y : ℂ) * I) + cauchyRtilde γ ((-M : ℂ) + (y : ℂ) * I))‖ ≤
        192 * C / M ^ 2 := by
      rw [norm_mul, Complex.norm_I, one_mul]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 192 * C / M ^ 3)
        (a := (0 : ℝ)) (b := M) fun y hy => by
          rw [Set.uIoc_of_le hM_pos.le] at hy
          apply h_int_bound
          · have him : ((-M : ℂ) + (y : ℂ) * I).im = y := by
              simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, Complex.I_re, Complex.I_im, neg_zero, mul_zero, mul_one,
                add_zero, zero_add]
            linarith [hy.1]
          · have hre : ((-M : ℂ) + (y : ℂ) * I).re = -M := by
              simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
            have habs : M ≤ |((-M : ℂ) + (y : ℂ) * I).re| := by rw [hre, abs_neg, abs_of_pos hM_pos]
            exact le_trans habs (Complex.abs_re_le_norm _)
          · calc ‖(-M : ℂ) + (y : ℂ) * I‖ ≤ ‖(-M : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
              _ = M + y := by
                  rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hM_pos.le, norm_mul,
                    Complex.norm_real, Real.norm_of_nonneg hy.1.le, Complex.norm_I, mul_one]
              _ ≤ 2 * M := by linarith [hy.2]
      calc _ ≤ (192 * C / M ^ 3) * |M - 0| := h
        _ = (192 * C / M ^ 3) * M := by rw [sub_zero, abs_of_pos hM_pos]
        _ = 192 * C / M ^ 2 := by field_simp [hM_pos.ne']
    have hrect := pick_rect_identity hγ0 hγ1 hδ0 hM4 hg_diff
    have hcont_W : Continuous (fun x : ℝ => (g x).im * cauchyW γ x) := by
      have h1 : Continuous (fun x : ℝ => (g x).im) :=
        Complex.continuous_im.comp (continuous_iff_continuousAt.mpr fun x =>
          (hg_diff (x : ℂ) (by simp; linarith)).continuousAt.comp Complex.continuous_ofReal.continuousAt)
      have h2 : Continuous (fun x : ℝ => cauchyW γ x) := by
        unfold cauchyW cauchyR
        refine continuous_const.mul (Complex.continuous_re.comp (continuous_const.div (by fun_prop) fun x => ?_))
        have hne1 : (x : ℂ) - (γ : ℂ) * I ≠ 0 := fun h0 => by
          have := congrArg Complex.im h0; simp at this; linarith
        have hne2 : ((x : ℂ) - (γ : ℂ) * I) ^ 2 - 1 ≠ 0 := fun h0 => by
          rcases sq_eq_one_iff.mp (sub_eq_zero.mp h0) with h1 | h2
          · have := congrArg Complex.im h1; simp at this; linarith
          · have := congrArg Complex.im h2; simp at this; linarith
        exact mul_ne_zero (pow_ne_zero 2 hne1) hne2
      exact h1.mul h2
    have hbot_im : (∫ x in (-M)..M, g (x : ℂ) * (cauchyR γ x + cauchyRtilde γ x)).im =
        ∫ x in (-M)..M, (g x).im * cauchyW γ x := by
      have hcont_bot : Continuous (fun x : ℝ => g (x : ℂ) * (cauchyR γ x + cauchyRtilde γ x)) := by
        have h1 : Continuous (fun x : ℝ => g (x : ℂ)) :=
          continuous_iff_continuousAt.mpr fun x =>
            (hg_diff (x : ℂ) (by simp; linarith)).continuousAt.comp Complex.continuous_ofReal.continuousAt
        have h2 : Continuous (fun x : ℝ => (cauchyW γ x : ℂ)) := by
          refine Complex.continuous_ofReal.comp ?_
          unfold cauchyW cauchyR
          refine continuous_const.mul (Complex.continuous_re.comp (continuous_const.div (by fun_prop) fun x => ?_))
          have hne1 : (x : ℂ) - (γ : ℂ) * I ≠ 0 := fun h0 => by
            have := congrArg Complex.im h0; simp at this; linarith
          have hne2 : ((x : ℂ) - (γ : ℂ) * I) ^ 2 - 1 ≠ 0 := fun h0 => by
            rcases sq_eq_one_iff.mp (sub_eq_zero.mp h0) with h1 | h2
            · have := congrArg Complex.im h1; simp at this; linarith
            · have := congrArg Complex.im h2; simp at this; linarith
          exact mul_ne_zero (pow_ne_zero 2 hne1) hne2
        have hfun_eq : (fun x : ℝ => g (x : ℂ) * (cauchyR γ x + cauchyRtilde γ x)) =
            fun x : ℝ => g (x : ℂ) * (cauchyW γ x : ℂ) := by
          ext x; rw [cauchyR_add_Rtilde_real]
        rw [hfun_eq]
        exact h1.mul h2
      have him_eq := Complex.imCLM.intervalIntegral_comp_comm (hcont_bot.intervalIntegrable (μ := volume) (-M) M)
      simpa only [Complex.imCLM_apply, cauchyR_add_Rtilde_real, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero, zero_add] using him_eq.symm
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_W.intervalIntegrable (μ := volume) (-M) (-(1 + ρ)))
      (hcont_W.intervalIntegrable (μ := volume) (-(1 + ρ)) (1 + ρ))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_W.intervalIntegrable (μ := volume) (-M) (1 + ρ))
      (hcont_W.intervalIntegrable (μ := volume) (1 + ρ) M)
    have hleft_nonneg : 0 ≤ ∫ x in (-M)..(-(1 + ρ)), (g x).im * cauchyW γ x := by
      refine intervalIntegral.integral_nonneg (by linarith) fun x hx =>
        mul_nonneg (hf_im_nonneg _ (by simp; linarith))
          (cauchyW_pos_of_abs_ge hγ0 hρ hγρ (by rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2])).le
    have hright_nonneg : 0 ≤ ∫ x in (1 + ρ)..M, (g x).im * cauchyW γ x := by
      refine intervalIntegral.integral_nonneg (by linarith) fun x hx =>
        mul_nonneg (hf_im_nonneg _ (by simp; linarith))
          (cauchyW_pos_of_abs_ge hγ0 hρ hγρ (by rw [abs_of_pos (by linarith [hx.1])]; exact hx.1)).le
    have him_eq := congrArg Complex.im hrect
    have hrhs_im : (2 * Real.pi * I * (g z₁ - g z₂ - 2 * deriv g z₀)).im =
        2 * Real.pi * (g z₁ - g z₂ - 2 * deriv g z₀).re := by
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [Complex.sub_im, Complex.add_im, Complex.sub_im, hbot_im, hrhs_im] at him_eq
    have habs_top := abs_le.mp (le_trans (Complex.abs_im_le_norm _) htop_norm)
    have habs_right := abs_le.mp (le_trans (Complex.abs_im_le_norm _) hright_norm)
    have habs_left := abs_le.mp (le_trans (Complex.abs_im_le_norm _) hleft_norm)
    have h768 : 768 * C / M ^ 2 ≤ 1000 * C / M ^ 2 := by gcongr; norm_num
    have hsum_err : 384 * C / M ^ 2 + 192 * C / M ^ 2 + 192 * C / M ^ 2 = 768 * C / M ^ 2 := by ring
    linarith
  have h_drop_M : ∫ x in -(1 + ρ)..(1 + ρ), (g x).im * cauchyW γ x ≤
      2 * Real.pi * (g z₁ - g z₂ - 2 * deriv g z₀).re := by
    by_contra hlt
    have hdiff_pos : 0 < (∫ x in -(1 + ρ)..(1 + ρ), (g x).im * cauchyW γ x) -
        2 * Real.pi * (g z₁ - g z₂ - 2 * deriv g z₀).re := sub_pos.mpr (lt_of_not_ge hlt)
    set diff := (∫ x in -(1 + ρ)..(1 + ρ), (g x).im * cauchyW γ x) -
      2 * Real.pi * (g z₁ - g z₂ - 2 * deriv g z₀).re
    set M : ℝ := max (max (max R₀ (1 + ρ)) 4) (Real.sqrt (2000 * C / diff) + 1)
    have hM_ge : max (max R₀ (1 + ρ)) 4 ≤ M := le_max_left _ _
    have hM_big : Real.sqrt (2000 * C / diff) < M := by
      linarith [le_max_right (max (max R₀ (1 + ρ)) 4) (Real.sqrt (2000 * C / diff) + 1)]
    have hM_sq : 2000 * C / diff < M ^ 2 := by
      have := sq_lt_sq' (by linarith [Real.sqrt_nonneg (2000 * C / diff)]) hM_big
      rwa [Real.sq_sqrt (by positivity)] at this
    have hM_pos : 0 < M := by linarith [Real.sqrt_nonneg (2000 * C / diff)]
    have hsmall : 1000 * C / M ^ 2 < diff := by
      rw [div_lt_iff₀ (sq_pos_of_pos hM_pos)]
      have h1 : 2000 * C < M ^ 2 * diff := by rwa [div_lt_iff₀ hdiff_pos] at hM_sq
      linarith
    have hbound := h_outer_bound M hM_ge
    linarith
  have hz1_eq : z₁ + (δ : ℂ) * I = 1 + ((δ + γ : ℝ) : ℂ) * I := by simp only [z₁]; push_cast; ring
  have hz2_eq : z₂ + (δ : ℂ) * I = -1 + ((δ + γ : ℝ) : ℂ) * I := by simp only [z₂]; push_cast; ring
  have hz0_eq : z₀ + (δ : ℂ) * I = ((δ + γ : ℝ) : ℂ) * I := by simp only [z₀]; push_cast; ring
  simpa only [g, hg_deriv, hz1_eq, hz2_eq, hz0_eq] using h_drop_M

private theorem pick_alzer_ineq {f : ℂ → ℂ} {ρ C R₀ : ℝ}
    (hρ : 0 < ρ) (hC : 0 < C)
    (hf_uhp : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ f z)
    (hf_right : ∀ z : ℂ, -(1 + 2 * ρ) < z.re → DifferentiableAt ℂ f z)
    (hf_im_nonneg : ∀ z : ℂ, 0 < z.im → 0 ≤ (f z).im)
    (hf_real_im : ∀ x : ℝ, -(1 + ρ) ≤ x → x ≤ 1 + ρ → (f x).im = 0)
    (hf_growth : ∀ z : ℂ, 0 < z.im → R₀ ≤ ‖z‖ → ‖f z‖ ≤ C * ‖z‖) :
    2 * (deriv f 0).re ≤ (f 1).re - (f (-1)).re := by
  have hopen_right : IsOpen {z : ℂ | -(1 + 2 * ρ) < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hf_diff_right : DifferentiableOn ℂ f {z : ℂ | -(1 + 2 * ρ) < z.re} :=
    fun z hz => (hf_right z hz).differentiableWithinAt
  have h_gamma : ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 → 6 * γ ^ 2 ≤ ρ →
      0 ≤ (f (1 + (γ : ℂ) * I) - f (-1 + (γ : ℂ) * I) - 2 * deriv f ((γ : ℂ) * I)).re := by
    intro γ hγ0 hγ1 hγρ
    have hderiv_cont : ContinuousAt (deriv f) ((γ : ℂ) * I) :=
      ((hf_diff_right.deriv hopen_right).differentiableAt
        (hopen_right.mem_nhds (by simp; linarith))).continuousAt
    have hRHS_lim : Tendsto (fun δ : ℝ => 2 * Real.pi *
        (f (1 + ((δ + γ : ℝ) : ℂ) * I) - f (-1 + ((δ + γ : ℝ) : ℂ) * I) -
          2 * deriv f (((δ + γ : ℝ) : ℂ) * I)).re)
        (𝓝[>] (0 : ℝ))
        (𝓝 (2 * Real.pi *
          (f (1 + (γ : ℂ) * I) - f (-1 + (γ : ℂ) * I) - 2 * deriv f ((γ : ℂ) * I)).re)) := by
      have hlim_z : Tendsto (fun δ : ℝ => ((δ + γ : ℝ) : ℂ) * I) (𝓝[>] 0) (𝓝 ((γ : ℂ) * I)) := by
        have h0 : ContinuousAt (fun δ : ℝ => ((δ + γ : ℝ) : ℂ) * I) 0 := by fun_prop
        simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
      have h1 : Tendsto (fun δ : ℝ => f (1 + ((δ + γ : ℝ) : ℂ) * I)) (𝓝[>] 0) (𝓝 (f (1 + (γ : ℂ) * I))) :=
        ((hf_uhp (1 + (γ : ℂ) * I) (by simp [hγ0])).continuousAt.tendsto).comp (tendsto_const_nhds.add hlim_z)
      have h2 : Tendsto (fun δ : ℝ => f (-1 + ((δ + γ : ℝ) : ℂ) * I)) (𝓝[>] 0) (𝓝 (f (-1 + (γ : ℂ) * I))) :=
        ((hf_uhp (-1 + (γ : ℂ) * I) (by simp [hγ0])).continuousAt.tendsto).comp (tendsto_const_nhds.add hlim_z)
      have h3 := hderiv_cont.tendsto.comp hlim_z
      exact tendsto_const_nhds.mul
        (Complex.continuous_re.continuousAt.tendsto.comp ((h1.sub h2).sub (tendsto_const_nhds.mul h3)))
    have hLHS_lim : Tendsto (fun δ : ℝ => ∫ x in -(1 + ρ)..(1 + ρ),
        (f ((x : ℂ) + (δ : ℂ) * I)).im * cauchyW γ x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      set K : Set (ℝ × ℝ) := Icc (-(1 + ρ)) (1 + ρ) ×ˢ Icc (0 : ℝ) 1
      have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
      have hF_cont : ContinuousOn (fun p : ℝ × ℝ => (f ((p.1 : ℂ) + (p.2 : ℂ) * I)).im * cauchyW γ p.1) K := by
        intro p hp
        have hre : -(1 + 2 * ρ) < ((p.1 : ℂ) + (p.2 : ℂ) * I).re := by
          simp; linarith [hp.1.1]
        have hmap : ContinuousAt (fun q : ℝ × ℝ => (q.1 : ℂ) + (q.2 : ℂ) * I) p := by fun_prop
        have hf_comp : ContinuousAt (fun q : ℝ × ℝ => f ((q.1 : ℂ) + (q.2 : ℂ) * I)) p :=
          ContinuousAt.comp (g := f) (hf_right _ hre).continuousAt hmap
        have hf_c : ContinuousAt (fun q : ℝ × ℝ => (f ((q.1 : ℂ) + (q.2 : ℂ) * I)).im) p :=
          Complex.continuous_im.continuousAt.comp hf_comp
        have hW_c : ContinuousAt (fun q : ℝ × ℝ => cauchyW γ q.1) p := by
          unfold cauchyW cauchyR
          refine continuousAt_const.mul (Complex.continuous_re.continuousAt.comp ?_)
          have hne1 : (p.1 : ℂ) - (γ : ℂ) * I ≠ 0 := fun h0 => by
            have := congrArg Complex.im h0; simp at this; linarith
          have hne2 : ((p.1 : ℂ) - (γ : ℂ) * I) ^ 2 - 1 ≠ 0 := fun h0 => by
            rcases sq_eq_one_iff.mp (sub_eq_zero.mp h0) with h1 | h2
            · have := congrArg Complex.im h1; simp at this; linarith
            · have := congrArg Complex.im h2; simp at this; linarith
          exact continuousAt_const.div (by fun_prop) (mul_ne_zero (pow_ne_zero 2 hne1) hne2)
        exact (hf_c.mul hW_c).continuousWithinAt
      obtain ⟨B, hB⟩ := hK_compact.exists_bound_of_continuousOn hF_cont
      rw [show (𝓝 (0 : ℝ)) = 𝓝 (∫ _x in -(1 + ρ)..(1 + ρ), (0 : ℝ)) by simp]
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (bound := fun _ => max B 0) ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
        refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc)
        exact hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn (fun y hy => by
          rw [Set.uIoc_of_le (by linarith)] at hy
          exact ⟨⟨hy.1.le, hy.2⟩, ⟨hδ.1.le, hδ.2.le⟩⟩)
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
        filter_upwards with x hx
        rw [Set.uIoc_of_le (by linarith)] at hx
        exact le_trans (hB (x, δ) ⟨⟨hx.1.le, hx.2⟩, ⟨hδ.1.le, hδ.2.le⟩⟩) (le_max_left _ _)
      · filter_upwards with x hx
        rw [Set.uIoc_of_le (by linarith)] at hx
        have hre : -(1 + 2 * ρ) < (x : ℂ).re := by simp; linarith [hx.1]
        have hmap : ContinuousAt (fun δ : ℝ => (x : ℂ) + (δ : ℂ) * I) 0 := by fun_prop
        have h1 : ContinuousAt f ((x : ℂ) + ((0 : ℝ) : ℂ) * I) := by
          simpa using (hf_right _ hre).continuousAt
        have hf_comp : ContinuousAt (fun δ : ℝ => f ((x : ℂ) + (δ : ℂ) * I)) 0 :=
          ContinuousAt.comp (g := f) h1 hmap
        have hc : ContinuousAt (fun δ : ℝ => (f ((x : ℂ) + (δ : ℂ) * I)).im * cauchyW γ x) 0 :=
          (Complex.continuous_im.continuousAt.comp hf_comp).mul continuousAt_const
        have hval : (f ((x : ℂ) + ((0 : ℝ) : ℂ) * I)).im * cauchyW γ x = 0 := by
          simp [hf_real_im x hx.1.le hx.2]
        have htend : Tendsto (fun δ : ℝ => (f ((x : ℂ) + (δ : ℂ) * I)).im * cauchyW γ x) (𝓝[>] 0)
            (𝓝 ((f ((x : ℂ) + ((0 : ℝ) : ℂ) * I)).im * cauchyW γ x)) :=
          hc.tendsto.mono_left nhdsWithin_le_nhds
        rwa [hval] at htend
    have hle_ev : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
        ∫ x in -(1 + ρ)..(1 + ρ), (f ((x : ℂ) + (δ : ℂ) * I)).im * cauchyW γ x ≤
          2 * Real.pi *
            (f (1 + ((δ + γ : ℝ) : ℂ) * I) - f (-1 + ((δ + γ : ℝ) : ℂ) * I) -
              2 * deriv f (((δ + γ : ℝ) : ℂ) * I)).re := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
      exact pick_fixed_gamma_delta hρ hC hγ0 hγ1 hγρ hδ.1 hδ.2.le hf_uhp hf_im_nonneg hf_growth
    have hlim_le := le_of_tendsto_of_tendsto hLHS_lim hRHS_lim hle_ev
    have h2pi : 0 < 2 * Real.pi := by positivity
    nlinarith
  have hderiv_cont0 : ContinuousAt (deriv f) 0 :=
    ((hf_diff_right.deriv hopen_right).differentiableAt
      (hopen_right.mem_nhds (by simp; linarith))).continuousAt
  have hlim_g : Tendsto (fun γ : ℝ =>
      (f (1 + (γ : ℂ) * I) - f (-1 + (γ : ℂ) * I) - 2 * deriv f ((γ : ℂ) * I)).re)
      (𝓝[>] (0 : ℝ)) (𝓝 ((f 1 - f (-1) - 2 * deriv f 0).re)) := by
    have hlim0 : Tendsto (fun γ : ℝ => (γ : ℂ) * I) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun γ : ℝ => (γ : ℂ) * I) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun γ : ℝ => f (1 + (γ : ℂ) * I)) (𝓝[>] 0) (𝓝 (f 1)) := by
      have hc : ContinuousAt f 1 := (hf_right 1 (by simp; linarith)).continuousAt
      exact hc.tendsto.comp (by simpa using tendsto_const_nhds.add hlim0)
    have h2 : Tendsto (fun γ : ℝ => f (-1 + (γ : ℂ) * I)) (𝓝[>] 0) (𝓝 (f (-1))) := by
      have hc : ContinuousAt f (-1) := (hf_right (-1) (by simp; linarith)).continuousAt
      exact hc.tendsto.comp (by simpa using tendsto_const_nhds.add hlim0)
    have h3 : Tendsto (fun γ : ℝ => deriv f ((γ : ℂ) * I)) (𝓝[>] 0) (𝓝 (deriv f 0)) :=
      hderiv_cont0.tendsto.comp hlim0
    exact Complex.continuous_re.continuousAt.tendsto.comp ((h1.sub h2).sub (tendsto_const_nhds.mul h3))
  have hγ_upper : 0 < min (1 / 4) (Real.sqrt (ρ / 6)) :=
    lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hnonneg_ev : ∀ᶠ γ : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ (f (1 + (γ : ℂ) * I) - f (-1 + (γ : ℂ) * I) - 2 * deriv f ((γ : ℂ) * I)).re := by
    filter_upwards [Ioo_mem_nhdsGT hγ_upper] with γ hγ
    have hγ1 : γ ≤ 1 / 4 := (lt_min_iff.mp hγ.2).1.le
    have hγsq : 6 * γ ^ 2 ≤ ρ := by
      have hlt := (lt_min_iff.mp hγ.2).2
      have hsq : γ ^ 2 ≤ ρ / 6 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ ρ / 6 by positivity), hγ.1]
      linarith
    exact h_gamma γ hγ.1 hγ1 hγsq
  have hfin := ge_of_tendsto hlim_g hnonneg_ev
  simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero] at hfin
  linarith

/-! ### Part 3: Operator Cones, Parallel Sums, and Holomorphic Kubo-Ando Mean -/

section OperatorCones

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma ring_inverse_eq_of_mul_eq_one {R : Type*} [Ring R] {a b : R}
    (h1 : a * b = 1) (h2 : b * a = 1) : Ring.inverse a = b := by
  have hu : IsUnit a := ⟨⟨a, b, h1, h2⟩, rfl⟩
  rw [← one_mul b, ← Ring.inverse_mul_cancel a hu, mul_assoc, h1, mul_one]

omit [CompleteSpace H] in
private lemma opNorm_one_le : ‖(1 : H →L[ℂ] H)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by simp

private lemma isSelfAdjoint_smul_real (r : ℝ) {A : H →L[ℂ] H} (h : IsSelfAdjoint A) :
    IsSelfAdjoint (r • A) := by
  rw [IsSelfAdjoint, star_smul, star_trivial, h.star_eq]

private lemma ring_inverse_nonneg {Y : H →L[ℂ] H} (hY0 : 0 ≤ Y) (hYu : IsUnit Y) :
    0 ≤ Ring.inverse Y := by
  obtain ⟨u, rfl⟩ := hYu
  rw [Ring.inverse_unit]
  exact (CFC.inv_nonneg u).mpr hY0

private lemma conjSqrt_nonneg {Y A : H →L[ℂ] H} (hA : 0 ≤ A) : 0 ≤ CFC.conjSqrt Y A := by
  rw [CFC.conjSqrt_apply]
  rw [CStarAlgebra.nonneg_iff_eq_star_mul_self] at hA ⊢
  obtain ⟨b, rfl⟩ := hA
  have hsy : star (CFC.sqrt Y) = CFC.sqrt Y := (CFC.sqrt_nonneg Y).isSelfAdjoint.star_eq
  refine ⟨b * CFC.sqrt Y, ?_⟩
  rw [star_mul, hsy]
  noncomm_ring

omit [CompleteSpace H] in
private lemma inner_self_eq_complex_norm_sq (y : H) : ⟪y, y⟫_ℂ = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

omit [CompleteSpace H] in
private lemma inner_real_smul_left (r : ℝ) (u v : H) :
    ⟪r • u, v⟫_ℂ = (r : ℂ) * ⟪u, v⟫_ℂ := by
  change ⟪(r : ℂ) • u, v⟫_ℂ = (r : ℂ) * ⟪u, v⟫_ℂ
  rw [inner_smul_left, Complex.conj_ofReal]

omit [CompleteSpace H] in
private lemma inner_real_smul_right (r : ℝ) (u v : H) :
    ⟪u, r • v⟫_ℂ = (r : ℂ) * ⟪u, v⟫_ℂ := by
  change ⟪u, (r : ℂ) • v⟫_ℂ = (r : ℂ) * ⟪u, v⟫_ℂ
  rw [inner_smul_right]

private def InCone (φ α M : ℝ) (T : H →L[ℂ] H) : Prop :=
  ‖T‖ ≤ M ∧ ∀ x : H, α * ‖x‖ ^ 2 ≤ (Complex.exp ((φ : ℂ) * I) * ⟪x, T x⟫_ℂ).re

omit [CompleteSpace H] in
private lemma norm_ge_of_inCone {φ α M : ℝ} {T : H →L[ℂ] H} (hT : InCone φ α M T) (x : H) :
    α * ‖x‖ ≤ ‖T x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h1 : α * ‖x‖ ^ 2 ≤ (Complex.exp ((φ : ℂ) * I) * ⟪x, T x⟫_ℂ).re := hT.2 x
    have h2 : (Complex.exp ((φ : ℂ) * I) * ⟪x, T x⟫_ℂ).re ≤
        ‖Complex.exp ((φ : ℂ) * I) * ⟪x, T x⟫_ℂ‖ := Complex.re_le_norm _
    have h3 : ‖Complex.exp ((φ : ℂ) * I) * ⟪x, T x⟫_ℂ‖ = ‖⟪x, T x⟫_ℂ‖ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have h4 : ‖⟪x, T x⟫_ℂ‖ ≤ ‖x‖ * ‖T x‖ := norm_inner_le_norm x (T x)
    have h5 : α * ‖x‖ * ‖x‖ ≤ ‖T x‖ * ‖x‖ := by nlinarith
    exact le_of_mul_le_mul_right h5 hnx

private lemma adjoint_inCone {φ α M : ℝ} {T : H →L[ℂ] H} (hT : InCone φ α M T) :
    InCone (-φ) α M (ContinuousLinearMap.adjoint T) := by
  refine ⟨by rw [LinearIsometryEquiv.norm_map]; exact hT.1, fun x => ?_⟩
  have h1 : ⟪x, (ContinuousLinearMap.adjoint T) x⟫_ℂ = starRingEnd ℂ ⟪x, T x⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
  have h2 : Complex.exp (((-φ : ℝ) : ℂ) * I) = starRingEnd ℂ (Complex.exp ((φ : ℂ) * I)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
    ring
  rw [h1, h2, ← map_mul, Complex.conj_re]
  exact hT.2 x

private lemma isUnit_of_inCone {φ α M : ℝ} {T : H →L[ℂ] H} (hα : 0 < α) (hT : InCone φ α M T) :
    IsUnit T ∧ ‖Ring.inverse T‖ ≤ α⁻¹ := by
  have hanti : AntilipschitzWith ⟨α⁻¹, inv_nonneg.mpr hα.le⟩ T := by
    refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    have hge := norm_ge_of_inCone hT (x - y)
    change ‖x - y‖ ≤ α⁻¹ * ‖T (x - y)‖
    rw [inv_mul_eq_div, le_div_iff₀' hα]
    exact hge
  have hinj : Function.Injective T := hanti.injective
  have hclosed : IsClosed (LinearMap.range T.toLinearMap : Set H) := by
    change IsClosed (Set.range T)
    exact hanti.isClosed_range T.uniformContinuous
  have _ : CompleteSpace (LinearMap.range T.toLinearMap) := hclosed.completeSpace_coe
  have horth : (LinearMap.range T.toLinearMap)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have hTadj : ContinuousLinearMap.adjoint T y = 0 := by
      refine ext_inner_left ℂ fun x => ?_
      rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
      exact (Submodule.mem_orthogonal (LinearMap.range T.toLinearMap) y).mp hy (T x) ⟨x, rfl⟩
    have hge := norm_ge_of_inCone (adjoint_inCone hT) y
    rw [hTadj, norm_zero] at hge
    have hny : ‖y‖ ≤ 0 := by nlinarith [norm_nonneg y]
    exact norm_le_zero_iff.mp hny
  have htop : LinearMap.range T.toLinearMap = ⊤ :=
    (Submodule.orthogonal_eq_bot_iff).mp horth
  have hsurj : Function.Surjective T := LinearMap.range_eq_top.mp htop
  have hunit : IsUnit T := ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hinj, hsurj⟩
  refine ⟨hunit, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hα.le) fun y => ?_
  have hTy : T (Ring.inverse T y) = y := by
    have hmul : T * Ring.inverse T = 1 := Ring.mul_inverse_cancel T hunit
    exact congrArg (fun f : H →L[ℂ] H => f y) hmul
  have hge := norm_ge_of_inCone hT (Ring.inverse T y)
  rw [hTy] at hge
  rw [inv_mul_eq_div, le_div_iff₀' hα]
  exact hge

private lemma inv_inCone {φ α M : ℝ} {T : H →L[ℂ] H} (hα : 0 < α) (hM : 0 < M)
    (hT : InCone φ α M T) :
    InCone (-φ) (α / M ^ 2) α⁻¹ (Ring.inverse T) := by
  obtain ⟨hunit, hnorm⟩ := isUnit_of_inCone hα hT
  refine ⟨hnorm, fun x => ?_⟩
  set y : H := Ring.inverse T x
  have hTy : T y = x := congrArg (fun f : H →L[ℂ] H => f x) (Ring.mul_inverse_cancel T hunit)
  have hxy : ‖x‖ ≤ M * ‖y‖ := by
    calc ‖x‖ = ‖T y‖ := by rw [hTy]
      _ ≤ ‖T‖ * ‖y‖ := T.le_opNorm y
      _ ≤ M * ‖y‖ := mul_le_mul_of_nonneg_right hT.1 (norm_nonneg y)
  have hsq : ‖x‖ ^ 2 / M ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hM)]
    have h1 : ‖x‖ ^ 2 ≤ (M * ‖y‖) ^ 2 := sq_le_sq' (by nlinarith [norm_nonneg x, norm_nonneg y]) hxy
    linarith [show (M * ‖y‖) ^ 2 = M ^ 2 * ‖y‖ ^ 2 by ring]
  have hinner : ⟪x, Ring.inverse T x⟫_ℂ = starRingEnd ℂ ⟪y, T y⟫_ℂ := by
    change ⟪x, y⟫_ℂ = _
    rw [← hTy, inner_conj_symm]
  have hexp : Complex.exp (((-φ : ℝ) : ℂ) * I) = starRingEnd ℂ (Complex.exp ((φ : ℂ) * I)) := by
    rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]; ring
  rw [hinner, hexp, ← map_mul, Complex.conj_re]
  calc α / M ^ 2 * ‖x‖ ^ 2 = α * (‖x‖ ^ 2 / M ^ 2) := by ring
    _ ≤ α * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_left hsq hα.le
    _ ≤ (Complex.exp ((φ : ℂ) * I) * ⟪y, T y⟫_ℂ).re := hT.2 y

omit [CompleteSpace H] in
private lemma add_inCone {φ α₁ M₁ α₂ M₂ : ℝ} {X Y : H →L[ℂ] H}
    (hX : InCone φ α₁ M₁ X) (hY : InCone φ α₂ M₂ Y) :
    InCone φ (α₁ + α₂) (M₁ + M₂) (X + Y) := by
  refine ⟨le_trans (norm_add_le X Y) (add_le_add hX.1 hY.1), fun x => ?_⟩
  simp only [ContinuousLinearMap.coe_add', Pi.add_apply, inner_add_right, mul_add, Complex.add_re]
  linarith [hX.2 x, hY.2 x]

omit [CompleteSpace H] in
private lemma smul_pos_inCone {φ α M s : ℝ} {T : H →L[ℂ] H} (hs : 0 < s) (hT : InCone φ α M T) :
    InCone φ (s * α) (s * M) ((s : ℂ) • T) := by
  refine ⟨?_, fun x => ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    exact mul_le_mul_of_nonneg_left hT.1 hs.le
  · simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, inner_smul_right]
    rw [show Complex.exp ((φ : ℂ) * I) * ((s : ℂ) * ⟪x, T x⟫_ℂ) =
      (s : ℂ) * (Complex.exp ((φ : ℂ) * I) * ⟪x, T x⟫_ℂ) by ring]
    rw [Complex.re_ofReal_mul]
    have := mul_le_mul_of_nonneg_left (hT.2 x) hs.le
    linarith

omit [CompleteSpace H] in
private lemma inCone_mono {φ α₁ α₂ M₁ M₂ : ℝ} {T : H →L[ℂ] H}
    (hα : α₂ ≤ α₁) (hM : M₁ ≤ M₂) (hT : InCone φ α₁ M₁ T) : InCone φ α₂ M₂ T :=
  ⟨le_trans hT.1 hM, fun x => le_trans (mul_le_mul_of_nonneg_right hα (sq_nonneg _)) (hT.2 x)⟩

private noncomputable def parSum (s : ℝ) (X Y : H →L[ℂ] H) : H →L[ℂ] H :=
  Ring.inverse (Ring.inverse Y + (s : ℂ) • Ring.inverse X)

private lemma parSum_inCone {φ α M s : ℝ} {X Y : H →L[ℂ] H}
    (hα : 0 < α) (hM : 0 < M) (hs : 0 < s)
    (hX : InCone φ α M X) (hY : InCone φ α M Y) :
    InCone φ (α ^ 3 / (M ^ 2 * (1 + s))) (M ^ 2 / (α * (1 + s))) (parSum s X Y) := by
  have hXi := inv_inCone hα hM hX
  have hYi := inv_inCone hα hM hY
  have hsXi := smul_pos_inCone hs hXi
  have hsum := add_inCone hYi hsXi
  have hsum' : InCone (-φ) ((1 + s) * (α / M ^ 2)) ((1 + s) * α⁻¹)
      (Ring.inverse Y + (s : ℂ) • Ring.inverse X) := by
    convert hsum using 1 <;> ring
  have hinv := inv_inCone (by positivity : 0 < (1 + s) * (α / M ^ 2))
    (by positivity : 0 < (1 + s) * α⁻¹) hsum'
  have hφ : -(-φ) = φ := neg_neg φ
  have ha_eq : (1 + s) * (α / M ^ 2) / ((1 + s) * α⁻¹) ^ 2 = α ^ 3 / (M ^ 2 * (1 + s)) := by
    field_simp [hα.ne', hM.ne', (by linarith : (1 + s : ℝ) ≠ 0)]
  have hm_eq : ((1 + s) * (α / M ^ 2))⁻¹ = M ^ 2 / (α * (1 + s)) := by
    field_simp [hα.ne', hM.ne', (by linarith : (1 + s : ℝ) ≠ 0)]
  rw [hφ, ha_eq, hm_eq] at hinv
  exact hinv

private lemma parSum_smul_pos {s c : ℝ} {X Y : H →L[ℂ] H} (hc : 0 < c)
    (huX : IsUnit X) (huY : IsUnit Y) (huS : IsUnit (Ring.inverse Y + (s : ℂ) • Ring.inverse X)) :
    parSum s ((c : ℂ) • X) ((c : ℂ) • Y) = (c : ℂ) • parSum s X Y := by
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hinv_smul : ∀ (a : ℂ) (T : H →L[ℂ] H), a ≠ 0 → IsUnit T →
      Ring.inverse (a • T) = a⁻¹ • Ring.inverse T := by
    intro a T ha huT
    have hmul : (a • T) * (a⁻¹ • Ring.inverse T) = 1 := by
      rw [smul_mul_smul_comm, mul_inv_cancel₀ ha, one_smul, Ring.mul_inverse_cancel T huT]
    have hmul' : (a⁻¹ • Ring.inverse T) * (a • T) = 1 := by
      rw [smul_mul_smul_comm, inv_mul_cancel₀ ha, one_smul, Ring.inverse_mul_cancel T huT]
    exact ring_inverse_eq_of_mul_eq_one hmul hmul'
  unfold parSum
  rw [hinv_smul (c : ℂ) Y hc_ne huY, hinv_smul (c : ℂ) X hc_ne huX]
  have hpull : (c : ℂ)⁻¹ • Ring.inverse Y + (s : ℂ) • (c : ℂ)⁻¹ • Ring.inverse X =
      (c : ℂ)⁻¹ • (Ring.inverse Y + (s : ℂ) • Ring.inverse X) := by
    rw [smul_add, smul_comm]
  rw [hpull, hinv_smul (c : ℂ)⁻¹ _ (inv_ne_zero hc_ne) huS, inv_inv]

private lemma parSum_continuousOn_Ioi {φ α M : ℝ} {X Y : H →L[ℂ] H}
    (hα : 0 < α) (hM : 0 < M) (hX : InCone φ α M X) (hY : InCone φ α M Y) :
    ContinuousOn (fun s : ℝ => parSum s X Y) (Ioi 0) := by
  intro s hs
  have hs0 : 0 < s := mem_Ioi.mp hs
  have hsum_cone : InCone (-φ) ((1 + s) * (α / M ^ 2)) ((1 + s) * α⁻¹)
      (Ring.inverse Y + (s : ℂ) • Ring.inverse X) := by
    convert add_inCone (inv_inCone hα hM hY) (smul_pos_inCone hs0 (inv_inCone hα hM hX)) using 1 <;> ring
  obtain ⟨u, hu⟩ := (isUnit_of_inCone (by positivity : 0 < (1 + s) * (α / M ^ 2)) hsum_cone).1
  have hinv_cont : ContinuousAt Ring.inverse (Ring.inverse Y + (s : ℂ) • Ring.inverse X) := by
    rw [← hu]; exact NormedRing.inverse_continuousAt u
  have hlin : ContinuousAt (fun t : ℝ => Ring.inverse Y + (t : ℂ) • Ring.inverse X) s :=
    continuousAt_const.add ((Complex.continuous_ofReal.continuousAt).smul continuousAt_const)
  exact (ContinuousAt.comp (f := fun t : ℝ => Ring.inverse Y + (t : ℂ) • Ring.inverse X)
    (g := Ring.inverse) hinv_cont hlin).continuousWithinAt

private lemma hasDerivAt_ring_inverse {F : ℂ → (H →L[ℂ] H)} {F' : H →L[ℂ] H} {z₀ : ℂ}
    (hF : HasDerivAt F F' z₀) (hu : IsUnit (F z₀)) :
    HasDerivAt (fun z => Ring.inverse (F z))
      (-(Ring.inverse (F z₀) * F' * Ring.inverse (F z₀))) z₀ := by
  have hcont_inv : ContinuousAt Ring.inverse (F z₀) := by
    obtain ⟨u, hu'⟩ := hu
    rw [← hu']
    exact NormedRing.inverse_continuousAt u
  have hopen_unit : IsOpen {T : H →L[ℂ] H | IsUnit T} := by
    have h : {T : H →L[ℂ] H | IsUnit T} = Set.range (Units.val : (H →L[ℂ] H)ˣ → (H →L[ℂ] H)) := by
      ext T; simp [IsUnit]
    rw [h]
    exact Units.isOpenMap_val.isOpen_range
  have hev_unit : ∀ᶠ z in 𝓝 z₀, IsUnit (F z) :=
    hF.continuousAt.preimage_mem_nhds (hopen_unit.mem_nhds hu)
  have hcont_F_inv : Tendsto (fun z => Ring.inverse (F z)) (𝓝 z₀) (𝓝 (Ring.inverse (F z₀))) :=
    hcont_inv.tendsto.comp hF.continuousAt.tendsto
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope : (fun z => slope (fun w => Ring.inverse (F w)) z₀ z) =ᶠ[𝓝[≠] z₀]
      fun z => -(Ring.inverse (F z) * slope F z₀ z * Ring.inverse (F z₀)) := by
    filter_upwards [hev_unit.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzne
    have hdiff : Ring.inverse (F z) - Ring.inverse (F z₀) =
        -(Ring.inverse (F z) * (F z - F z₀) * Ring.inverse (F z₀)) := by
      have h1 : Ring.inverse (F z) * F z = 1 := Ring.inverse_mul_cancel (F z) hz
      have h2 : F z₀ * Ring.inverse (F z₀) = 1 := Ring.mul_inverse_cancel (F z₀) hu
      calc Ring.inverse (F z) - Ring.inverse (F z₀)
          = Ring.inverse (F z) * (F z₀ * Ring.inverse (F z₀)) -
            (Ring.inverse (F z) * F z) * Ring.inverse (F z₀) := by rw [h1, h2, mul_one, one_mul]
        _ = -(Ring.inverse (F z) * (F z - F z₀) * Ring.inverse (F z₀)) := by noncomm_ring
    simp only [slope_def_module, hdiff, smul_neg, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  rw [tendsto_congr' hslope]
  have hslopeF : Tendsto (slope F z₀) (𝓝[≠] z₀) (𝓝 F') :=
    hasDerivAt_iff_tendsto_slope.mp hF
  exact (((hcont_F_inv.mono_left nhdsWithin_le_nhds).mul hslopeF).mul tendsto_const_nhds).neg

private lemma hasDerivAt_parSum {X Y : ℂ → (H →L[ℂ] H)} {X' Y' : H →L[ℂ] H} {z₀ : ℂ} {φ α M s : ℝ}
    (hα : 0 < α) (hM : 0 < M) (hs : 0 < s)
    (hX_cone : InCone φ α M (X z₀)) (hY_cone : InCone φ α M (Y z₀))
    (hX : HasDerivAt X X' z₀) (hY : HasDerivAt Y Y' z₀) :
    HasDerivAt (fun z => parSum s (X z) (Y z))
      (parSum s (X z₀) (Y z₀) *
        (Ring.inverse (Y z₀) * Y' * Ring.inverse (Y z₀) +
         (s : ℂ) • (Ring.inverse (X z₀) * X' * Ring.inverse (X z₀))) *
        parSum s (X z₀) (Y z₀)) z₀ := by
  have huX := (isUnit_of_inCone hα hX_cone).1
  have huY := (isUnit_of_inCone hα hY_cone).1
  have hdXi := hasDerivAt_ring_inverse hX huX
  have hdYi := hasDerivAt_ring_inverse hY huY
  have hdSum : HasDerivAt (fun z => Ring.inverse (Y z) + (s : ℂ) • Ring.inverse (X z))
      (-(Ring.inverse (Y z₀) * Y' * Ring.inverse (Y z₀) +
        (s : ℂ) • (Ring.inverse (X z₀) * X' * Ring.inverse (X z₀)))) z₀ := by
    have := hdYi.add (hdXi.const_smul (s : ℂ))
    refine this.congr_deriv ?_
    simp only [smul_neg]
    abel
  have hSum_cone : InCone (-φ) ((1 + s) * (α / M ^ 2)) ((1 + s) * α⁻¹)
      (Ring.inverse (Y z₀) + (s : ℂ) • Ring.inverse (X z₀)) := by
    convert add_inCone (inv_inCone hα hM hY_cone) (smul_pos_inCone hs (inv_inCone hα hM hX_cone)) using 1 <;> ring
  have huSum := (isUnit_of_inCone (by positivity : 0 < (1 + s) * (α / M ^ 2)) hSum_cone).1
  have hd := hasDerivAt_ring_inverse hdSum huSum
  refine hd.congr_deriv ?_
  unfold parSum
  noncomm_ring

private noncomputable def kuboMean (p : ℝ) (X Y : H →L[ℂ] H) : H →L[ℂ] H :=
  ((Real.sin (Real.pi * p) / Real.pi : ℝ) : ℂ) •
    ∫ s in Ioi (0 : ℝ), ((s ^ (p - 1) : ℝ) : ℂ) • parSum s X Y

private lemma integrableOn_parSum_weighted {p φ α M : ℝ} {X Y : H →L[ℂ] H}
    (hp0 : 0 < p) (hp1 : p < 1) (hα : 0 < α) (hM : 0 < M)
    (hX : InCone φ α M X) (hY : InCone φ α M Y) :
    IntegrableOn (fun s : ℝ => ((s ^ (p - 1) : ℝ) : ℂ) • parSum s X Y) (Ioi 0) := by
  have hdom : IntegrableOn (fun s : ℝ => (M ^ 2 / α) * (s ^ (p - 1) / (1 + s))) (Ioi 0) :=
    (integrableOn_Ioi_rpow_div_one_add hp0 hp1).const_mul (M ^ 2 / α)
  refine hdom.mono' ?_ ?_
  · have hcont : ContinuousOn (fun s : ℝ => ((s ^ (p - 1) : ℝ) : ℂ) • parSum s X Y) (Ioi 0) := by
      have hsc : ContinuousOn (fun s : ℝ => ((s ^ (p - 1) : ℝ) : ℂ)) (Ioi 0) :=
        Complex.continuous_ofReal.continuousOn.comp
          (continuousOn_id.rpow_const fun s hs => Or.inl (mem_Ioi.mp hs).ne') (mapsTo_univ _ _)
      exact hsc.smul (parSum_continuousOn_Ioi hα hM hX hY)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    have hps := parSum_inCone hα hM hs0 hX hY
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
    calc s ^ (p - 1) * ‖parSum s X Y‖
        ≤ s ^ (p - 1) * (M ^ 2 / (α * (1 + s))) :=
            mul_le_mul_of_nonneg_left hps.1 (Real.rpow_nonneg hs0.le _)
      _ = (M ^ 2 / α) * (s ^ (p - 1) / (1 + s)) := by
            field_simp [hα.ne', (by linarith : (1 + s : ℝ) ≠ 0)]

private lemma kuboMean_inCone {p φ α M : ℝ} {X Y : H →L[ℂ] H}
    (hp0 : 0 < p) (hp1 : p < 1) (hα : 0 < α) (hM : 0 < M)
    (hX : InCone φ α M X) (hY : InCone φ α M Y) :
    InCone φ (α ^ 3 / M ^ 2) (M ^ 2 / α) (kuboMean p X Y) := by
  have hsin_pos : 0 < Real.sin (Real.pi * p) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hc_pos : 0 < Real.sin (Real.pi * p) / Real.pi := by positivity
  have hint := integrableOn_parSum_weighted hp0 hp1 hα hM hX hY
  have hint_sc := integrableOn_Ioi_rpow_div_one_add hp0 hp1
  have hval := integral_Ioi_rpow_div_one_add hp0 hp1
  constructor
  · unfold kuboMean
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    have hnorm_le : ‖∫ s in Ioi (0 : ℝ), ((s ^ (p - 1) : ℝ) : ℂ) • parSum s X Y‖ ≤
        ∫ s in Ioi (0 : ℝ), (M ^ 2 / α) * (s ^ (p - 1) / (1 + s)) := by
      calc ‖∫ s in Ioi (0 : ℝ), ((s ^ (p - 1) : ℝ) : ℂ) • parSum s X Y‖
          ≤ ∫ s in Ioi (0 : ℝ), ‖((s ^ (p - 1) : ℝ) : ℂ) • parSum s X Y‖ :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ s in Ioi (0 : ℝ), (M ^ 2 / α) * (s ^ (p - 1) / (1 + s)) := by
              refine MeasureTheory.setIntegral_mono_on hint.norm (hint_sc.const_mul _)
                measurableSet_Ioi fun s hs => ?_
              have hs0 : 0 < s := mem_Ioi.mp hs
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
              calc s ^ (p - 1) * ‖parSum s X Y‖
                  ≤ s ^ (p - 1) * (M ^ 2 / (α * (1 + s))) :=
                      mul_le_mul_of_nonneg_left (parSum_inCone hα hM hs0 hX hY).1
                        (Real.rpow_nonneg hs0.le _)
                _ = (M ^ 2 / α) * (s ^ (p - 1) / (1 + s)) := by
                      field_simp [hα.ne', (by linarith : (1 + s : ℝ) ≠ 0)]
    rw [MeasureTheory.integral_const_mul, hval] at hnorm_le
    calc (Real.sin (Real.pi * p) / Real.pi) *
            ‖∫ s in Ioi (0 : ℝ), ((s ^ (p - 1) : ℝ) : ℂ) • parSum s X Y‖
        ≤ (Real.sin (Real.pi * p) / Real.pi) * ((M ^ 2 / α) * (Real.pi / Real.sin (Real.pi * p))) :=
            mul_le_mul_of_nonneg_left hnorm_le hc_pos.le
      _ = M ^ 2 / α := by field_simp [Real.pi_pos.ne', hsin_pos.ne']
  · intro x
    -- Apply the continuous ℝ-linear functional `L(T) = (exp(φI) * ⟪x, T x⟫).re` to the integral!
    let L : (H →L[ℂ] H) →L[ℝ] ℝ :=
      Complex.reCLM.comp
        (((ContinuousLinearMap.mul ℂ ℂ (Complex.exp ((φ : ℂ) * I))).restrictScalars ℝ).comp
          (((innerSL ℂ x).restrictScalars ℝ).comp
            ((ContinuousLinearMap.apply ℂ H x).restrictScalars ℝ)))
    have hL_apply : ∀ T : H →L[ℂ] H, L T = (Complex.exp ((φ : ℂ) * I) * ⟪x, T x⟫_ℂ).re := by
      intro T; rfl
    rw [← hL_apply]
    unfold kuboMean
    have hsmul_real : ((Real.sin (Real.pi * p) / Real.pi : ℝ) : ℂ) •
        (∫ s in Ioi (0 : ℝ), ((s ^ (p - 1) : ℝ) : ℂ) • parSum s X Y) =
        (Real.sin (Real.pi * p) / Real.pi : ℝ) •
        (∫ s in Ioi (0 : ℝ), ((s ^ (p - 1) : ℝ) : ℂ) • parSum s X Y) := rfl
    rw [hsmul_real, map_smul, ← L.integral_comp_comm hint]
    have hmono : ∫ s in Ioi (0 : ℝ), (α ^ 3 / M ^ 2 * ‖x‖ ^ 2) * (s ^ (p - 1) / (1 + s)) ≤
        ∫ s in Ioi (0 : ℝ), L (((s ^ (p - 1) : ℝ) : ℂ) • parSum s X Y) := by
      refine MeasureTheory.setIntegral_mono_on (hint_sc.const_mul _) (L.integrable_comp hint)
        measurableSet_Ioi fun s hs => ?_
      have hs0 : 0 < s := mem_Ioi.mp hs
      have hsr : ((s ^ (p - 1) : ℝ) : ℂ) • parSum s X Y = (s ^ (p - 1) : ℝ) • parSum s X Y := rfl
      rw [hsr, map_smul, smul_eq_mul, hL_apply]
      calc (α ^ 3 / M ^ 2 * ‖x‖ ^ 2) * (s ^ (p - 1) / (1 + s))
          = s ^ (p - 1) * (α ^ 3 / (M ^ 2 * (1 + s)) * ‖x‖ ^ 2) := by
              field_simp [hM.ne', (by linarith : (1 + s : ℝ) ≠ 0)]
        _ ≤ s ^ (p - 1) * (Complex.exp ((φ : ℂ) * I) * ⟪x, parSum s X Y x⟫_ℂ).re :=
            mul_le_mul_of_nonneg_left ((parSum_inCone hα hM hs0 hX hY).2 x)
              (Real.rpow_nonneg hs0.le _)
    rw [MeasureTheory.integral_const_mul, hval] at hmono
    rw [smul_eq_mul]
    calc α ^ 3 / M ^ 2 * ‖x‖ ^ 2
        = (Real.sin (Real.pi * p) / Real.pi) *
            ((α ^ 3 / M ^ 2 * ‖x‖ ^ 2) * (Real.pi / Real.sin (Real.pi * p))) := by
              field_simp [Real.pi_pos.ne', hsin_pos.ne']
      _ ≤ (Real.sin (Real.pi * p) / Real.pi) *
            ∫ s in Ioi (0 : ℝ), L (((s ^ (p - 1) : ℝ) : ℂ) • parSum s X Y) :=
            mul_le_mul_of_nonneg_left hmono hc_pos.le

private lemma kuboMean_smul_pos {p c φ α M : ℝ} {X Y : H →L[ℂ] H}
    (hc : 0 < c) (hα : 0 < α) (hM : 0 < M)
    (hX : InCone φ α M X) (hY : InCone φ α M Y) :
    kuboMean p ((c : ℂ) • X) ((c : ℂ) • Y) = (c : ℂ) • kuboMean p X Y := by
  have huX := (isUnit_of_inCone hα hX).1
  have huY := (isUnit_of_inCone hα hY).1
  unfold kuboMean
  have hcongr : ∫ s in Ioi (0 : ℝ), ((s ^ (p - 1) : ℝ) : ℂ) • parSum s ((c : ℂ) • X) ((c : ℂ) • Y) =
      ∫ s in Ioi (0 : ℝ), (c : ℂ) • (((s ^ (p - 1) : ℝ) : ℂ) • parSum s X Y) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : 0 < s := mem_Ioi.mp hs
    have hsum_cone : InCone (-φ) ((1 + s) * (α / M ^ 2)) ((1 + s) * α⁻¹)
        (Ring.inverse Y + (s : ℂ) • Ring.inverse X) := by
      convert add_inCone (inv_inCone hα hM hY) (smul_pos_inCone hs0 (inv_inCone hα hM hX)) using 1 <;> ring
    have huS := (isUnit_of_inCone (by positivity : 0 < (1 + s) * (α / M ^ 2)) hsum_cone).1
    rw [parSum_smul_pos hc huX huY huS, smul_comm]
  rw [hcongr, MeasureTheory.integral_smul, smul_comm]

private lemma kuboMean_one_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    kuboMean (H := H) p 1 1 = 1 := by
  have hsin_pos : 0 < Real.sin (Real.pi * p) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  unfold kuboMean
  have hcongr : ∫ s in Ioi (0 : ℝ), ((s ^ (p - 1) : ℝ) : ℂ) • parSum s (1 : H →L[ℂ] H) 1 =
      ∫ s in Ioi (0 : ℝ), (((s ^ (p - 1) / (1 + s) : ℝ) : ℂ)) • (1 : H →L[ℂ] H) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : 0 < s := mem_Ioi.mp hs
    have h1s : (1 + s : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (by linarith)
    have hps1 : parSum s (1 : H →L[ℂ] H) 1 = ((1 + s : ℝ) : ℂ)⁻¹ • (1 : H →L[ℂ] H) := by
      unfold parSum
      rw [Ring.inverse_one]
      have hadd : (1 : H →L[ℂ] H) + (s : ℂ) • (1 : H →L[ℂ] H) = ((1 + s : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
        rw [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
      rw [hadd]
      have hmul1 : (((1 + s : ℝ) : ℂ) • (1 : H →L[ℂ] H)) * (((1 + s : ℝ) : ℂ)⁻¹ • (1 : H →L[ℂ] H)) = 1 := by
        rw [smul_mul_smul_comm, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (by linarith)), one_smul, mul_one]
      have hmul2 : (((1 + s : ℝ) : ℂ)⁻¹ • (1 : H →L[ℂ] H)) * (((1 + s : ℝ) : ℂ) • (1 : H →L[ℂ] H)) = 1 := by
        rw [smul_mul_smul_comm, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (by linarith)), one_smul, mul_one]
      exact ring_inverse_eq_of_mul_eq_one hmul1 hmul2
    rw [hps1, smul_smul]
    congr 1
    rw [Complex.ofReal_div, div_eq_mul_inv]
  have hofReal : ∫ x in Ioi (0 : ℝ), ((x ^ (p - 1) / (1 + x) : ℝ) : ℂ) =
      ((∫ x in Ioi (0 : ℝ), x ^ (p - 1) / (1 + x) : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm (integrableOn_Ioi_rpow_div_one_add hp0 hp1)
  rw [hcongr, integral_smul_const, hofReal,
    integral_Ioi_rpow_div_one_add hp0 hp1, smul_smul]
  have h1 : ((Real.sin (Real.pi * p) / Real.pi : ℝ) : ℂ) *
      ((Real.pi / Real.sin (Real.pi * p) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]
    have : Real.sin (Real.pi * p) / Real.pi * (Real.pi / Real.sin (Real.pi * p)) = 1 := by
      field_simp [Real.pi_pos.ne', hsin_pos.ne']
    rw [this, Complex.ofReal_one]
  rw [h1, one_smul]

/-- Holomorphicity (differentiability) of `z ↦ kuboMean p (X z) (Y z)` on a neighborhood
where `X z, Y z` stay in `InCone φ α M` with bounded derivatives. -/
private lemma hasDerivAt_kuboMean {p φ α M D : ℝ} {X Y : ℂ → (H →L[ℂ] H)}
    {X' Y' : ℂ → (H →L[ℂ] H)} {z₀ : ℂ} {U : Set ℂ}
    (hp0 : 0 < p) (hp1 : p < 1) (hα : 0 < α) (hM : 0 < M) (hD : 0 ≤ D)
    (hU : U ∈ 𝓝 z₀)
    (hX_cone : ∀ z ∈ U, InCone φ α M (X z)) (hY_cone : ∀ z ∈ U, InCone φ α M (Y z))
    (hX_deriv : ∀ z ∈ U, HasDerivAt X (X' z) z) (hY_deriv : ∀ z ∈ U, HasDerivAt Y (Y' z) z)
    (hX'_bd : ∀ z ∈ U, ‖X' z‖ ≤ D) (hY'_bd : ∀ z ∈ U, ‖Y' z‖ ≤ D) :
    HasDerivAt (fun z => kuboMean p (X z) (Y z))
      (((Real.sin (Real.pi * p) / Real.pi : ℝ) : ℂ) •
        ∫ s in Ioi (0 : ℝ), ((s ^ (p - 1) : ℝ) : ℂ) •
          (parSum s (X z₀) (Y z₀) *
            (Ring.inverse (Y z₀) * Y' z₀ * Ring.inverse (Y z₀) +
             (s : ℂ) • (Ring.inverse (X z₀) * X' z₀ * Ring.inverse (X z₀))) *
            parSum s (X z₀) (Y z₀))) z₀ := by
  have hz₀ : z₀ ∈ U := mem_of_mem_nhds hU
  let F : ℂ → ℝ → (H →L[ℂ] H) := fun z s => ((s ^ (p - 1) : ℝ) : ℂ) • parSum s (X z) (Y z)
  let F' : ℂ → ℝ → (H →L[ℂ] H) := fun z s =>
    ((s ^ (p - 1) : ℝ) : ℂ) •
      (parSum s (X z) (Y z) *
        (Ring.inverse (Y z) * Y' z * Ring.inverse (Y z) +
         (s : ℂ) • (Ring.inverse (X z) * X' z * Ring.inverse (X z))) *
        parSum s (X z) (Y z))
  let bound : ℝ → ℝ := fun s => (M ^ 4 * D / α ^ 4) * (s ^ (p - 1) / (1 + s))
  have hbound_int : IntegrableOn bound (Ioi 0) :=
    (integrableOn_Ioi_rpow_div_one_add hp0 hp1).const_mul _
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (volume.restrict (Ioi 0)) := by
    filter_upwards [hU] with z hz
    exact (integrableOn_parSum_weighted hp0 hp1 hα hM (hX_cone z hz) (hY_cone z hz)).aestronglyMeasurable
  have hF_int : Integrable (F z₀) (volume.restrict (Ioi 0)) :=
    integrableOn_parSum_weighted hp0 hp1 hα hM (hX_cone z₀ hz₀) (hY_cone z₀ hz₀)
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ioi 0)) := by
    have hcont : ContinuousOn (F' z₀) (Ioi 0) := by
      have hps := parSum_continuousOn_Ioi hα hM (hX_cone z₀ hz₀) (hY_cone z₀ hz₀)
      have hrp : ContinuousOn (fun s : ℝ => ((s ^ (p - 1) : ℝ) : ℂ)) (Ioi 0) :=
        Complex.continuous_ofReal.continuousOn.comp
          (continuousOn_id.rpow_const fun s hs => Or.inl (mem_Ioi.mp hs).ne') (mapsTo_univ _ _)
      have hmid : ContinuousOn (fun s : ℝ =>
          Ring.inverse (Y z₀) * Y' z₀ * Ring.inverse (Y z₀) +
          (s : ℂ) • (Ring.inverse (X z₀) * X' z₀ * Ring.inverse (X z₀))) (Ioi 0) :=
        continuousOn_const.add
          ((Complex.continuous_ofReal.continuousOn).smul continuousOn_const)
      exact hrp.smul ((hps.mul hmid).mul hps)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hF'_bd : ∀ᵐ s ∂(volume.restrict (Ioi 0)), ∀ z ∈ U, ‖F' z s‖ ≤ bound s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs z hz
    have hs0 : 0 < s := mem_Ioi.mp hs
    have h1s : 0 < 1 + s := by linarith
    have hps_n : ‖parSum s (X z) (Y z)‖ ≤ M ^ 2 / (α * (1 + s)) :=
      (parSum_inCone hα hM hs0 (hX_cone z hz) (hY_cone z hz)).1
    have hXi_n : ‖Ring.inverse (X z)‖ ≤ α⁻¹ := (isUnit_of_inCone hα (hX_cone z hz)).2
    have hYi_n : ‖Ring.inverse (Y z)‖ ≤ α⁻¹ := (isUnit_of_inCone hα (hY_cone z hz)).2
    have htermY : ‖Ring.inverse (Y z) * Y' z * Ring.inverse (Y z)‖ ≤ D / α ^ 2 := by
      calc ‖Ring.inverse (Y z) * Y' z * Ring.inverse (Y z)‖
          ≤ ‖Ring.inverse (Y z)‖ * ‖Y' z‖ * ‖Ring.inverse (Y z)‖ :=
              le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ α⁻¹ * D * α⁻¹ := by
              have h1 := mul_le_mul hYi_n (hY'_bd z hz) (norm_nonneg _) (inv_nonneg.mpr hα.le)
              exact mul_le_mul h1 hYi_n (norm_nonneg _) (by positivity)
        _ = D / α ^ 2 := by ring
    have htermX : ‖(s : ℂ) • (Ring.inverse (X z) * X' z * Ring.inverse (X z))‖ ≤ s * (D / α ^ 2) := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      refine mul_le_mul_of_nonneg_left ?_ hs0.le
      calc ‖Ring.inverse (X z) * X' z * Ring.inverse (X z)‖
          ≤ ‖Ring.inverse (X z)‖ * ‖X' z‖ * ‖Ring.inverse (X z)‖ :=
              le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ α⁻¹ * D * α⁻¹ := by
              have h1 := mul_le_mul hXi_n (hX'_bd z hz) (norm_nonneg _) (inv_nonneg.mpr hα.le)
              exact mul_le_mul h1 hXi_n (norm_nonneg _) (by positivity)
        _ = D / α ^ 2 := by ring
    have hmid_n : ‖Ring.inverse (Y z) * Y' z * Ring.inverse (Y z) +
        (s : ℂ) • (Ring.inverse (X z) * X' z * Ring.inverse (X z))‖ ≤ (1 + s) * (D / α ^ 2) := by
      calc _ ≤ ‖Ring.inverse (Y z) * Y' z * Ring.inverse (Y z)‖ +
              ‖(s : ℂ) • (Ring.inverse (X z) * X' z * Ring.inverse (X z))‖ := norm_add_le _ _
        _ ≤ D / α ^ 2 + s * (D / α ^ 2) := add_le_add htermY htermX
        _ = (1 + s) * (D / α ^ 2) := by ring
    simp only [F', bound, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
    have hprod : ‖parSum s (X z) (Y z) *
        (Ring.inverse (Y z) * Y' z * Ring.inverse (Y z) +
         (s : ℂ) • (Ring.inverse (X z) * X' z * Ring.inverse (X z))) *
        parSum s (X z) (Y z)‖ ≤ (M ^ 4 * D / α ^ 4) / (1 + s) := by
      calc _ ≤ ‖parSum s (X z) (Y z)‖ *
              ‖Ring.inverse (Y z) * Y' z * Ring.inverse (Y z) +
                (s : ℂ) • (Ring.inverse (X z) * X' z * Ring.inverse (X z))‖ *
              ‖parSum s (X z) (Y z)‖ :=
              le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (M ^ 2 / (α * (1 + s))) * ((1 + s) * (D / α ^ 2)) * (M ^ 2 / (α * (1 + s))) := by
              have h1 := mul_le_mul hps_n hmid_n (norm_nonneg _) (by positivity)
              exact mul_le_mul h1 hps_n (norm_nonneg _) (by positivity)
        _ = (M ^ 4 * D / α ^ 4) / (1 + s) := by field_simp [hα.ne', h1s.ne']
    calc s ^ (p - 1) * ‖parSum s (X z) (Y z) * _ * parSum s (X z) (Y z)‖
        ≤ s ^ (p - 1) * ((M ^ 4 * D / α ^ 4) / (1 + s)) :=
            mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hs0.le _)
      _ = (M ^ 4 * D / α ^ 4) * (s ^ (p - 1) / (1 + s)) := by ring
  have hF_deriv : ∀ᵐ s ∂(volume.restrict (Ioi 0)), ∀ z ∈ U, HasDerivAt (fun w => F w s) (F' z s) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs z hz
    have hs0 : 0 < s := mem_Ioi.mp hs
    exact (hasDerivAt_parSum hα hM hs0 (hX_cone z hz) (hY_cone z hz)
      (hX_deriv z hz) (hY_deriv z hz)).const_smul ((s ^ (p - 1) : ℝ) : ℂ)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU hF_meas hF_int hF'_meas
    hF'_bd hbound_int hF_deriv).2
  exact hres.const_smul ((Real.sin (Real.pi * p) / Real.pi : ℝ) : ℂ)

/-- Derivative of `kuboMean p (X z) (Y z)` at a point `z₀` where `X z₀ = 1` and `Y z₀ = 1`
is `p • X'(z₀) + (1 - p) • Y'(z₀)`. -/
private lemma hasDerivAt_kuboMean_at_one {p φ α M D : ℝ} {X Y : ℂ → (H →L[ℂ] H)}
    {X' Y' : ℂ → (H →L[ℂ] H)} {z₀ : ℂ} {U : Set ℂ}
    (hp0 : 0 < p) (hp1 : p < 1) (hα : 0 < α) (hM : 0 < M) (hD : 0 ≤ D)
    (hU : U ∈ 𝓝 z₀)
    (hX_cone : ∀ z ∈ U, InCone φ α M (X z)) (hY_cone : ∀ z ∈ U, InCone φ α M (Y z))
    (hX_deriv : ∀ z ∈ U, HasDerivAt X (X' z) z) (hY_deriv : ∀ z ∈ U, HasDerivAt Y (Y' z) z)
    (hX'_bd : ∀ z ∈ U, ‖X' z‖ ≤ D) (hY'_bd : ∀ z ∈ U, ‖Y' z‖ ≤ D)
    (hX1 : X z₀ = 1) (hY1 : Y z₀ = 1) :
    HasDerivAt (fun z => kuboMean p (X z) (Y z))
      (((p : ℝ) : ℂ) • X' z₀ + (((1 - p : ℝ) : ℂ)) • Y' z₀) z₀ := by
  have hd := hasDerivAt_kuboMean hp0 hp1 hα hM hD hU hX_cone hY_cone hX_deriv hY_deriv hX'_bd hY'_bd
  refine hd.congr_deriv ?_
  rw [hX1, hY1, Ring.inverse_one]
  have hsin_pos : 0 < Real.sin (Real.pi * p) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hps1 : ∀ s : ℝ, 0 < s → parSum s (1 : H →L[ℂ] H) 1 = ((1 + s : ℝ) : ℂ)⁻¹ • (1 : H →L[ℂ] H) := by
    intro s hs
    unfold parSum
    rw [Ring.inverse_one]
    have hadd : (1 : H →L[ℂ] H) + (s : ℂ) • (1 : H →L[ℂ] H) = ((1 + s : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
      rw [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
    rw [hadd]
    have hne : ((1 + s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    exact ring_inverse_eq_of_mul_eq_one
      (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hne, one_smul, mul_one])
      (by rw [smul_mul_smul_comm, inv_mul_cancel₀ hne, one_smul, mul_one])
  have hcongr : ∫ s in Ioi (0 : ℝ), ((s ^ (p - 1) : ℝ) : ℂ) •
      (parSum s (1 : H →L[ℂ] H) 1 *
        (1 * Y' z₀ * 1 + (s : ℂ) • (1 * X' z₀ * 1)) * parSum s (1 : H →L[ℂ] H) 1) =
      ∫ s in Ioi (0 : ℝ),
        (((s ^ (p - 1) / (1 + s) ^ 2 : ℝ) : ℂ) • Y' z₀ +
         ((s ^ p / (1 + s) ^ 2 : ℝ) : ℂ) • X' z₀) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : 0 < s := mem_Ioi.mp hs
    rw [hps1 s hs0, one_mul, mul_one, one_mul, mul_one]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add, smul_smul]
    congr 1
    · congr 1
      rw [Complex.ofReal_div, Complex.ofReal_pow, sq]
      ring
    · congr 1
      have hsp : s ^ (p - 1) * s = s ^ p := by
        rw [← Real.rpow_add_one hs0.ne']; congr 1; ring
      rw [Complex.ofReal_div, Complex.ofReal_pow, sq, ← hsp, Complex.ofReal_mul]
      ring
  have hint_r : IntegrableOn (fun s : ℝ => ((s ^ (p - 1) / (1 + s) ^ 2 : ℝ) : ℂ) • Y' z₀) (Ioi 0) := by
    have hdom : IntegrableOn (fun s : ℝ => ‖Y' z₀‖ * (s ^ (p - 1) / (1 + s))) (Ioi 0) :=
      (integrableOn_Ioi_rpow_div_one_add hp0 hp1).const_mul _
    refine hdom.mono' ?_ ?_
    · have hcont : ContinuousOn (fun s : ℝ => ((s ^ (p - 1) / (1 + s) ^ 2 : ℝ) : ℂ) • Y' z₀) (Ioi 0) := by
        refine (Complex.continuous_ofReal.continuousOn.comp ?_ (mapsTo_univ _ _)).smul continuousOn_const
        refine (continuousOn_id.rpow_const fun s hs => Or.inl (mem_Ioi.mp hs).ne').div
          ((continuousOn_const.add continuousOn_id).pow 2) fun s hs => ?_
        exact pow_ne_zero 2 (by change (1 : ℝ) + s ≠ 0; linarith [mem_Ioi.mp hs])
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := mem_Ioi.mp hs
      have h1s : 1 ≤ 1 + s := by linarith
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc s ^ (p - 1) / (1 + s) ^ 2 * ‖Y' z₀‖
          ≤ s ^ (p - 1) / (1 + s) * ‖Y' z₀‖ := by
              gcongr; nlinarith
        _ = ‖Y' z₀‖ * (s ^ (p - 1) / (1 + s)) := by ring
  have hint_l : IntegrableOn (fun s : ℝ => ((s ^ p / (1 + s) ^ 2 : ℝ) : ℂ) • X' z₀) (Ioi 0) := by
    have hdom : IntegrableOn (fun s : ℝ => ‖X' z₀‖ * (s ^ (p - 1) / (1 + s))) (Ioi 0) :=
      (integrableOn_Ioi_rpow_div_one_add hp0 hp1).const_mul _
    refine hdom.mono' ?_ ?_
    · have hcont : ContinuousOn (fun s : ℝ => ((s ^ p / (1 + s) ^ 2 : ℝ) : ℂ) • X' z₀) (Ioi 0) := by
        refine (Complex.continuous_ofReal.continuousOn.comp ?_ (mapsTo_univ _ _)).smul continuousOn_const
        refine (continuousOn_id.rpow_const fun s hs => Or.inl (mem_Ioi.mp hs).ne').div
          ((continuousOn_const.add continuousOn_id).pow 2) fun s hs => ?_
        exact pow_ne_zero 2 (by change (1 : ℝ) + s ≠ 0; linarith [mem_Ioi.mp hs])
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := mem_Ioi.mp hs
      have h1s : 0 < 1 + s := by linarith
      have hsp : s ^ p = s ^ (p - 1) * s := by
        rw [← Real.rpow_add_one hs0.ne']; congr 1; ring
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc s ^ p / (1 + s) ^ 2 * ‖X' z₀‖
          = s ^ (p - 1) / (1 + s) * (s / (1 + s)) * ‖X' z₀‖ := by
              rw [hsp]; field_simp [h1s.ne']
        _ ≤ s ^ (p - 1) / (1 + s) * 1 * ‖X' z₀‖ := by
              have hsle : s / (1 + s) ≤ 1 := (div_le_one h1s).mpr (by linarith)
              gcongr
        _ = ‖X' z₀‖ * (s ^ (p - 1) / (1 + s)) := by ring
  have hint_sc_r : IntegrableOn (fun s : ℝ => s ^ (p - 1) / (1 + s) ^ 2) (Ioi 0) := by
    refine (integrableOn_Ioi_rpow_div_one_add hp0 hp1).mono' ?_ ?_
    · have hcont : ContinuousOn (fun s : ℝ => s ^ (p - 1) / (1 + s) ^ 2) (Ioi 0) :=
        (continuousOn_id.rpow_const fun s hs => Or.inl (mem_Ioi.mp hs).ne').div
          ((continuousOn_const.add continuousOn_id).pow 2)
          (fun s hs => pow_ne_zero 2 (by linarith [mem_Ioi.mp hs]))
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := mem_Ioi.mp hs
      have h1s : 0 < 1 + s := by linarith
      rw [Real.norm_of_nonneg (by positivity)]
      calc s ^ (p - 1) / (1 + s) ^ 2 = (s ^ (p - 1) / (1 + s)) / (1 + s) := by field_simp [h1s.ne']
        _ ≤ s ^ (p - 1) / (1 + s) := div_le_self (by positivity) (by linarith)
  have hint_sc_l : IntegrableOn (fun s : ℝ => s ^ p / (1 + s) ^ 2) (Ioi 0) := by
    refine (integrableOn_Ioi_rpow_div_one_add hp0 hp1).mono' ?_ ?_
    · have hcont : ContinuousOn (fun s : ℝ => s ^ p / (1 + s) ^ 2) (Ioi 0) :=
        (continuousOn_id.rpow_const fun s hs => Or.inl (mem_Ioi.mp hs).ne').div
          ((continuousOn_const.add continuousOn_id).pow 2)
          (fun s hs => pow_ne_zero 2 (by linarith [mem_Ioi.mp hs]))
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := mem_Ioi.mp hs
      have h1s : 0 < 1 + s := by linarith
      have hsp : s ^ p = s ^ (p - 1) * s := by rw [← Real.rpow_add_one hs0.ne']; congr 1; ring
      rw [Real.norm_of_nonneg (by positivity)]
      calc s ^ p / (1 + s) ^ 2 = s ^ (p - 1) / (1 + s) * (s / (1 + s)) := by rw [hsp]; field_simp [h1s.ne']
        _ ≤ s ^ (p - 1) / (1 + s) * 1 := by
            have : s / (1 + s) ≤ 1 := (div_le_one h1s).mpr (by linarith)
            gcongr
        _ = s ^ (p - 1) / (1 + s) := mul_one _
  have hofReal_r : ∫ x in Ioi (0 : ℝ), ((x ^ (p - 1) / (1 + x) ^ 2 : ℝ) : ℂ) =
      ((∫ x in Ioi (0 : ℝ), x ^ (p - 1) / (1 + x) ^ 2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hint_sc_r
  have hofReal_l : ∫ x in Ioi (0 : ℝ), ((x ^ p / (1 + x) ^ 2 : ℝ) : ℂ) =
      ((∫ x in Ioi (0 : ℝ), x ^ p / (1 + x) ^ 2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hint_sc_l
  rw [hcongr, MeasureTheory.integral_add hint_r hint_l, integral_smul_const,
    integral_smul_const, hofReal_r, hofReal_l,
    integral_Ioi_rpow_div_one_add_sq_right hp0 hp1, integral_Ioi_rpow_div_one_add_sq_left hp0 hp1]
  rw [smul_add, smul_smul, smul_smul, add_comm]
  congr 1
  · congr 1
    rw [← Complex.ofReal_mul]
    congr 1; field_simp [Real.pi_pos.ne', hsin_pos.ne']
  · congr 1
    rw [← Complex.ofReal_mul]
    congr 1; field_simp [Real.pi_pos.ne', hsin_pos.ne']

/-! ### Part 4: Agreement of `kuboMean` with `step` on strictly positive self-adjoint operators -/

/-- A self-adjoint operator `A` with `∀ x, α ‖x‖² ≤ Re ⟪x, A x⟫` satisfies `0 ≤ A`. -/
private lemma nonneg_of_selfAdjoint_inCone0 {α M : ℝ} {A : H →L[ℂ] H}
    (hA_sa : IsSelfAdjoint A) (hα : 0 ≤ α) (hA : InCone 0 α M A) : 0 ≤ A := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
  have hsym : (A : H →ₗ[ℂ] H).IsSymmetric := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA_sa
  refine ⟨hsym, fun x => ?_⟩
  have hxx : ⟪A x, x⟫_ℂ = ⟪x, A x⟫_ℂ := hsym x x
  have him : (⟪A x, x⟫_ℂ).im = 0 := by
    have hconj : starRingEnd ℂ ⟪A x, x⟫_ℂ = ⟪A x, x⟫_ℂ := by
      rw [inner_conj_symm, hxx]
    exact Complex.conj_eq_iff_im.mp hconj
  have hre : 0 ≤ (⟪A x, x⟫_ℂ).re := by
    have h := hA.2 x
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at h
    rw [← hxx] at h
    exact le_trans (by positivity) h
  rw [Complex.le_def]
  exact ⟨by simpa using hre, by simpa using him.symm⟩

private lemma spectrum_pos_of_selfAdjoint_inCone0 {α M : ℝ} {A : H →L[ℂ] H}
    (hA_sa : IsSelfAdjoint A) (hα : 0 < α) (hA : InCone 0 α M A) :
    ∀ t ∈ spectrum ℝ A, 0 < t := by
  intro t ht
  have hnonneg : 0 ≤ t := spectrum_nonneg_of_nonneg (nonneg_of_selfAdjoint_inCone0 hA_sa hα.le hA) ht
  have hne : t ≠ 0 := by
    intro ht0
    rw [ht0] at ht
    have hu : IsUnit A := (isUnit_of_inCone hα hA).1
    exact (spectrum.zero_notMem_iff ℝ |>.mpr hu) ht
  exact lt_of_le_of_ne hnonneg hne.symm

private lemma sqrt_mul_sqrt_inv {Y : H →L[ℂ] H} (hY0 : 0 ≤ Y) (hYu : IsUnit Y) :
    CFC.sqrt Y * CFC.sqrt (Ring.inverse Y) = 1 ∧ CFC.sqrt (Ring.inverse Y) * CFC.sqrt Y = 1 := by
  have hYi0 : 0 ≤ Ring.inverse Y := ring_inverse_nonneg hY0 hYu
  have hSY_u : IsUnit (CFC.sqrt Y) := (CFC.isUnit_sqrt_iff Y hY0).mpr hYu
  have hSYi0 : 0 ≤ Ring.inverse (CFC.sqrt Y) := ring_inverse_nonneg (CFC.sqrt_nonneg Y) hSY_u
  have hsq_eq : (CFC.sqrt (Ring.inverse Y)) ^ 2 = (Ring.inverse (CFC.sqrt Y)) ^ 2 := by
    rw [CFC.sq_sqrt (Ring.inverse Y) hYi0, sq]
    have hmul1 : Y * (Ring.inverse (CFC.sqrt Y) * Ring.inverse (CFC.sqrt Y)) = 1 := by
      calc Y * (Ring.inverse (CFC.sqrt Y) * Ring.inverse (CFC.sqrt Y))
          = CFC.sqrt Y * CFC.sqrt Y * (Ring.inverse (CFC.sqrt Y) * Ring.inverse (CFC.sqrt Y)) := by
              rw [CFC.sqrt_mul_sqrt_self Y hY0]
        _ = CFC.sqrt Y * (CFC.sqrt Y * Ring.inverse (CFC.sqrt Y)) * Ring.inverse (CFC.sqrt Y) := by noncomm_ring
        _ = CFC.sqrt Y * 1 * Ring.inverse (CFC.sqrt Y) := by rw [Ring.mul_inverse_cancel _ hSY_u]
        _ = CFC.sqrt Y * Ring.inverse (CFC.sqrt Y) := by rw [mul_one]
        _ = 1 := Ring.mul_inverse_cancel _ hSY_u
    have hmul2 : (Ring.inverse (CFC.sqrt Y) * Ring.inverse (CFC.sqrt Y)) * Y = 1 := by
      calc Ring.inverse (CFC.sqrt Y) * Ring.inverse (CFC.sqrt Y) * Y
          = Ring.inverse (CFC.sqrt Y) * Ring.inverse (CFC.sqrt Y) * (CFC.sqrt Y * CFC.sqrt Y) := by
              rw [CFC.sqrt_mul_sqrt_self Y hY0]
        _ = Ring.inverse (CFC.sqrt Y) * (Ring.inverse (CFC.sqrt Y) * CFC.sqrt Y) * CFC.sqrt Y := by noncomm_ring
        _ = Ring.inverse (CFC.sqrt Y) * 1 * CFC.sqrt Y := by rw [Ring.inverse_mul_cancel _ hSY_u]
        _ = Ring.inverse (CFC.sqrt Y) * CFC.sqrt Y := by rw [mul_one]
        _ = 1 := Ring.inverse_mul_cancel _ hSY_u
    exact ring_inverse_eq_of_mul_eq_one hmul1 hmul2
  have heq : CFC.sqrt (Ring.inverse Y) = Ring.inverse (CFC.sqrt Y) :=
    (CFC.sq_eq_sq_iff _ _ (CFC.sqrt_nonneg _) hSYi0).mp hsq_eq
  rw [heq]
  exact ⟨Ring.mul_inverse_cancel _ hSY_u, Ring.inverse_mul_cancel _ hSY_u⟩

private lemma parSum_eq_conjSqrt_mul_inv {α M : ℝ} {X Y : H →L[ℂ] H}
    (hα : 0 < α) (hX_sa : IsSelfAdjoint X) (hY_sa : IsSelfAdjoint Y)
    (hX : InCone 0 α M X) (hY : InCone 0 α M Y) (s : ℝ) (hs : 0 < s) :
    parSum s X Y =
      CFC.conjSqrt Y (CFC.conjSqrt (Ring.inverse Y) X *
        Ring.inverse (CFC.conjSqrt (Ring.inverse Y) X + (s : ℝ) • (1 : H →L[ℂ] H))) := by
  have hX0 : 0 ≤ X := nonneg_of_selfAdjoint_inCone0 hX_sa hα.le hX
  have hY0 : 0 ≤ Y := nonneg_of_selfAdjoint_inCone0 hY_sa hα.le hY
  have hXu : IsUnit X := (isUnit_of_inCone hα hX).1
  have hYu : IsUnit Y := (isUnit_of_inCone hα hY).1
  have hYi0 : 0 ≤ Ring.inverse Y := ring_inverse_nonneg hY0 hYu
  have hSY := sqrt_mul_sqrt_inv hY0 hYu
  set Sy : H →L[ℂ] H := CFC.sqrt Y
  set Syi : H →L[ℂ] H := CFC.sqrt (Ring.inverse Y)
  set A : H →L[ℂ] H := CFC.conjSqrt (Ring.inverse Y) X
  have hSyi_sq : Syi * Syi = Ring.inverse Y := CFC.sqrt_mul_sqrt_self (Ring.inverse Y) hYi0
  have hA_eq : A = Syi * X * Syi := CFC.conjSqrt_apply
  have hA_nonneg : 0 ≤ A := conjSqrt_nonneg hX0
  have hA_u : IsUnit A := by
    have hSyi_u : IsUnit Syi := ⟨⟨Syi, Sy, hSY.2, hSY.1⟩, rfl⟩
    rw [hA_eq]
    exact (hSyi_u.mul hXu).mul hSyi_u
  have hAs_inCone : InCone 0 s (‖A‖ + s) (A + (s : ℝ) • (1 : H →L[ℂ] H)) := by
    refine ⟨le_trans (norm_add_le _ _) (by
      rw [norm_smul, Real.norm_of_nonneg hs.le]
      have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := opNorm_one_le
      nlinarith), fun x => ?_⟩
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
      ContinuousLinearMap.coe_add', Pi.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
      ContinuousLinearMap.one_apply, inner_add_right, inner_real_smul_right,
      Complex.add_re, Complex.re_ofReal_mul, inner_self_eq_complex_norm_sq, Complex.ofReal_re]
    have hAx : 0 ≤ (⟪x, A x⟫_ℂ).re := by
      have hpos := (ContinuousLinearMap.isPositive_iff A).mp
        ((ContinuousLinearMap.nonneg_iff_isPositive A).mp hA_nonneg)
      have hle := hpos.2 x
      rw [Complex.le_def] at hle
      have hxx : ⟪A x, x⟫_ℂ = ⟪x, A x⟫_ℂ := hpos.1 x x
      rw [← hxx]
      simpa using hle.1
    linarith
  have hAs_u : IsUnit (A + (s : ℝ) • (1 : H →L[ℂ] H)) := (isUnit_of_inCone hs hAs_inCone).1
  have hAi_eq : Ring.inverse A = Sy * Ring.inverse X * Sy := by
    have h1 : A * (Sy * Ring.inverse X * Sy) = 1 := by
      rw [hA_eq]
      calc Syi * X * Syi * (Sy * Ring.inverse X * Sy)
          = Syi * X * (Syi * Sy) * Ring.inverse X * Sy := by noncomm_ring
        _ = Syi * (X * Ring.inverse X) * Sy := by rw [hSY.2]; noncomm_ring
        _ = Syi * 1 * Sy := by rw [Ring.mul_inverse_cancel X hXu]
        _ = Syi * Sy := by rw [mul_one]
        _ = 1 := hSY.2
    have h2 : (Sy * Ring.inverse X * Sy) * A = 1 := by
      rw [hA_eq]
      calc Sy * Ring.inverse X * Sy * (Syi * X * Syi)
          = Sy * Ring.inverse X * (Sy * Syi) * X * Syi := by noncomm_ring
        _ = Sy * (Ring.inverse X * X) * Syi := by rw [hSY.1]; noncomm_ring
        _ = Sy * 1 * Syi := by rw [Ring.inverse_mul_cancel X hXu]
        _ = Sy * Syi := by rw [mul_one]
        _ = 1 := hSY.1
    exact ring_inverse_eq_of_mul_eq_one h1 h2
  have hXi_eq : Ring.inverse X = Syi * Ring.inverse A * Syi := by
    rw [hAi_eq]
    calc Ring.inverse X = 1 * Ring.inverse X * 1 := by rw [one_mul, mul_one]
      _ = (Syi * Sy) * Ring.inverse X * (Sy * Syi) := by rw [hSY.2, hSY.1]
      _ = Syi * (Sy * Ring.inverse X * Sy) * Syi := by noncomm_ring
  have hsmul_eq : (s : ℂ) • Ring.inverse X = (s : ℝ) • Ring.inverse X := rfl
  have hprod1 : (Ring.inverse Y + (s : ℂ) • Ring.inverse X) *
      (Sy * (A * Ring.inverse (A + (s : ℝ) • (1 : H →L[ℂ] H))) * Sy) = 1 := by
    rw [hsmul_eq, ← hSyi_sq, hXi_eq]
    have hmid : (Syi * Syi + (s : ℝ) • (Syi * Ring.inverse A * Syi)) * Sy =
        Syi * (1 + (s : ℝ) • Ring.inverse A) := by
      calc (Syi * Syi + (s : ℝ) • (Syi * Ring.inverse A * Syi)) * Sy
          = Syi * (Syi * Sy) + (s : ℝ) • (Syi * Ring.inverse A * (Syi * Sy)) := by
              rw [add_mul, smul_mul_assoc]; noncomm_ring
        _ = Syi * 1 + (s : ℝ) • (Syi * Ring.inverse A * 1) := by rw [hSY.2]
        _ = Syi * (1 + (s : ℝ) • Ring.inverse A) := by
              rw [mul_one, mul_one, mul_add, mul_one, mul_smul_comm]
    have hAA : (1 + (s : ℝ) • Ring.inverse A) * A = A + (s : ℝ) • (1 : H →L[ℂ] H) := by
      rw [add_mul, one_mul, smul_mul_assoc, Ring.inverse_mul_cancel A hA_u]
    calc (Syi * Syi + (s : ℝ) • (Syi * Ring.inverse A * Syi)) *
          (Sy * (A * Ring.inverse (A + (s : ℝ) • 1)) * Sy)
        = ((Syi * Syi + (s : ℝ) • (Syi * Ring.inverse A * Syi)) * Sy) *
          (A * Ring.inverse (A + (s : ℝ) • 1)) * Sy := by noncomm_ring
      _ = Syi * ((1 + (s : ℝ) • Ring.inverse A) * A) *
          Ring.inverse (A + (s : ℝ) • 1) * Sy := by rw [hmid]; noncomm_ring
      _ = Syi * ((A + (s : ℝ) • 1) * Ring.inverse (A + (s : ℝ) • 1)) * Sy := by
          rw [hAA]; noncomm_ring
      _ = Syi * 1 * Sy := by rw [Ring.mul_inverse_cancel _ hAs_u]
      _ = 1 := by rw [mul_one, hSY.2]
  have hprod2 : (Sy * (A * Ring.inverse (A + (s : ℝ) • (1 : H →L[ℂ] H))) * Sy) *
      (Ring.inverse Y + (s : ℂ) • Ring.inverse X) = 1 := by
    have hcomm : A * Ring.inverse (A + (s : ℝ) • (1 : H →L[ℂ] H)) =
        Ring.inverse (A + (s : ℝ) • (1 : H →L[ℂ] H)) * A := by
      have hc : A * (A + (s : ℝ) • (1 : H →L[ℂ] H)) = (A + (s : ℝ) • (1 : H →L[ℂ] H)) * A := by
        rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
      calc A * Ring.inverse (A + (s : ℝ) • 1)
          = (Ring.inverse (A + (s : ℝ) • 1) * (A + (s : ℝ) • 1)) * (A * Ring.inverse (A + (s : ℝ) • 1)) := by
              rw [Ring.inverse_mul_cancel _ hAs_u, one_mul]
        _ = Ring.inverse (A + (s : ℝ) • 1) * ((A + (s : ℝ) • 1) * A) *
              Ring.inverse (A + (s : ℝ) • 1) := by noncomm_ring
        _ = Ring.inverse (A + (s : ℝ) • 1) * (A * (A + (s : ℝ) • 1)) *
              Ring.inverse (A + (s : ℝ) • 1) := by rw [hc]
        _ = Ring.inverse (A + (s : ℝ) • 1) * A *
              ((A + (s : ℝ) • 1) * Ring.inverse (A + (s : ℝ) • 1)) := by noncomm_ring
        _ = Ring.inverse (A + (s : ℝ) • 1) * A := by
              rw [Ring.mul_inverse_cancel _ hAs_u, mul_one]
    rw [hcomm, hsmul_eq, ← hSyi_sq, hXi_eq]
    have hmid : Sy * (Syi * Syi + (s : ℝ) • (Syi * Ring.inverse A * Syi)) =
        (1 + (s : ℝ) • Ring.inverse A) * Syi := by
      calc Sy * (Syi * Syi + (s : ℝ) • (Syi * Ring.inverse A * Syi))
          = (Sy * Syi) * Syi + (s : ℝ) • ((Sy * Syi) * Ring.inverse A * Syi) := by
              rw [mul_add, mul_smul_comm]; noncomm_ring
        _ = 1 * Syi + (s : ℝ) • (1 * Ring.inverse A * Syi) := by rw [hSY.1]
        _ = (1 + (s : ℝ) • Ring.inverse A) * Syi := by
              rw [one_mul, one_mul, add_mul, one_mul, smul_mul_assoc]
    have hAA : A * (1 + (s : ℝ) • Ring.inverse A) = A + (s : ℝ) • (1 : H →L[ℂ] H) := by
      rw [mul_add, mul_one, mul_smul_comm, Ring.mul_inverse_cancel A hA_u]
    calc Sy * (Ring.inverse (A + (s : ℝ) • 1) * A) * Sy *
          (Syi * Syi + (s : ℝ) • (Syi * Ring.inverse A * Syi))
        = Sy * Ring.inverse (A + (s : ℝ) • 1) * A *
          (Sy * (Syi * Syi + (s : ℝ) • (Syi * Ring.inverse A * Syi))) := by noncomm_ring
      _ = Sy * (Ring.inverse (A + (s : ℝ) • 1) * (A * (1 + (s : ℝ) • Ring.inverse A))) * Syi := by
          rw [hmid]; noncomm_ring
      _ = Sy * (Ring.inverse (A + (s : ℝ) • 1) * (A + (s : ℝ) • 1)) * Syi := by rw [hAA]
      _ = Sy * 1 * Syi := by rw [Ring.inverse_mul_cancel _ hAs_u]
      _ = 1 := by rw [mul_one, hSY.1]
  unfold parSum
  rw [CFC.conjSqrt_apply]
  exact ring_inverse_eq_of_mul_eq_one hprod1 hprod2

private lemma kuboMean_eq_step {p : ℝ≥0} {α M : ℝ} {X Y : H →L[ℂ] H}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hα : 0 < α) (hM : 0 < M)
    (hX_sa : IsSelfAdjoint X) (hY_sa : IsSelfAdjoint Y)
    (hX : InCone 0 α M X) (hY : InCone 0 α M Y) :
    kuboMean (p : ℝ) X Y = step p X Y := by
  by_cases hH : Nontrivial H
  swap
  · have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hH
    exact Subsingleton.elim _ _
  have : Nontrivial H := hH
  have hX0 : 0 ≤ X := nonneg_of_selfAdjoint_inCone0 hX_sa hα.le hX
  have hY0 : 0 ≤ Y := nonneg_of_selfAdjoint_inCone0 hY_sa hα.le hY
  have hXu : IsUnit X := (isUnit_of_inCone hα hX).1
  have hYu : IsUnit Y := (isUnit_of_inCone hα hY).1
  have hSY := sqrt_mul_sqrt_inv hY0 hYu
  set Sy : H →L[ℂ] H := CFC.sqrt Y
  set Syi : H →L[ℂ] H := CFC.sqrt (Ring.inverse Y)
  set A : H →L[ℂ] H := CFC.conjSqrt (Ring.inverse Y) X
  have hA_eq : A = Syi * X * Syi := CFC.conjSqrt_apply
  have hA_nonneg : 0 ≤ A := conjSqrt_nonneg hX0
  have hA_sa : IsSelfAdjoint A := hA_nonneg.isSelfAdjoint
  have hA_u : IsUnit A := by
    have hSyi_u : IsUnit Syi := ⟨⟨Syi, Sy, hSY.2, hSY.1⟩, rfl⟩
    rw [hA_eq]
    exact (hSyi_u.mul hXu).mul hSyi_u
  have hA_spec_pos : ∀ t ∈ spectrum ℝ A, 0 < t := by
    intro t ht
    have h0 : 0 ≤ t := spectrum_nonneg_of_nonneg hA_nonneg ht
    have hne : t ≠ 0 := fun ht0 => by
      rw [ht0] at ht
      exact (spectrum.zero_notMem_iff ℝ |>.mpr hA_u) ht
    exact lt_of_le_of_ne h0 hne.symm
  have hpar_eq : ∀ s : ℝ, 0 < s →
      parSum s X Y = CFC.conjSqrt Y (A * Ring.inverse (A + (s : ℝ) • (1 : H →L[ℂ] H))) :=
    fun s hs => parSum_eq_conjSqrt_mul_inv hα hX_sa hY_sa hX hY s hs
  -- Step 2: Pull `CFC.conjSqrt Y` outside the integral, then apply `cfcHom hA_sa`!
  let Φ : C(spectrum ℝ A, ℝ) →L[ℝ] (H →L[ℂ] H) :=
    { (cfcHom hA_sa).toLinearMap with cont := cfcHom_continuous hA_sa }
  -- Define `f_s : C(spectrum ℝ A, ℝ)` for `s > 0` by `f_s(t) = t / (t + s)`.
  let f_s : ℝ → C(spectrum ℝ A, ℝ) := fun s =>
    ⟨fun t => (t : ℝ) / ((t : ℝ) + max s 0), by
      refine continuous_subtype_val.div (continuous_subtype_val.add continuous_const) fun t => ?_
      have ht : 0 < (t : ℝ) := hA_spec_pos t t.2
      have hs0 : 0 ≤ max s 0 := le_max_right s 0
      linarith⟩
  have hΦ_fs : ∀ s : ℝ, 0 < s → Φ (f_s s) = A * Ring.inverse (A + (s : ℝ) • (1 : H →L[ℂ] H)) := by
    intro s hs
    have hAs_inCone : InCone 0 s (‖A‖ + s) (A + (s : ℝ) • (1 : H →L[ℂ] H)) := by
      refine ⟨le_trans (norm_add_le _ _) (by
        rw [norm_smul, Real.norm_of_nonneg hs.le]
        have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := opNorm_one_le
        nlinarith), fun x => ?_⟩
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
        ContinuousLinearMap.coe_add', Pi.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
        ContinuousLinearMap.one_apply, inner_add_right, inner_real_smul_right,
        Complex.add_re, Complex.re_ofReal_mul, inner_self_eq_complex_norm_sq, Complex.ofReal_re]
      have hAx : 0 ≤ (⟪x, A x⟫_ℂ).re := by
        have hpos := (ContinuousLinearMap.isPositive_iff A).mp
          ((ContinuousLinearMap.nonneg_iff_isPositive A).mp hA_nonneg)
        have hle := hpos.2 x
        rw [Complex.le_def] at hle
        have hxx : ⟪A x, x⟫_ℂ = ⟪x, A x⟫_ℂ := hpos.1 x x
        rw [← hxx]
        simpa using hle.1
      linarith
    have hAs_u : IsUnit (A + (s : ℝ) • (1 : H →L[ℂ] H)) := (isUnit_of_inCone hs hAs_inCone).1
    let g_s : C(spectrum ℝ A, ℝ) := ⟨fun t => (t : ℝ) + s, continuous_subtype_val.add continuous_const⟩
    let id_s : C(spectrum ℝ A, ℝ) := ⟨fun t => (t : ℝ), continuous_subtype_val⟩
    have hmul_f : f_s s * g_s = id_s := by
      ext t
      simp only [ContinuousMap.mul_apply, f_s, g_s, id_s, ContinuousMap.coe_mk, max_eq_left hs.le]
      have ht : 0 < (t : ℝ) := hA_spec_pos t t.2
      exact div_mul_cancel₀ (t : ℝ) (by linarith)
    have hΦ_id : Φ id_s = A := cfcHom_id hA_sa
    have hΦ_gs : Φ g_s = A + (s : ℝ) • (1 : H →L[ℂ] H) := by
      have hg_eq : g_s = id_s + s • (1 : C(spectrum ℝ A, ℝ)) := by ext t; simp [g_s, id_s]
      change (cfcHom hA_sa) g_s = _
      rw [hg_eq, map_add, map_smul, map_one]
      exact congrArg (· + (s : ℝ) • (1 : H →L[ℂ] H)) hΦ_id
    have hmul_op : Φ (f_s s) * (A + (s : ℝ) • (1 : H →L[ℂ] H)) = A := by
      rw [← hΦ_gs]
      change (cfcHom hA_sa) (f_s s) * (cfcHom hA_sa) g_s = A
      rw [← map_mul, hmul_f]
      exact hΦ_id
    calc Φ (f_s s) = Φ (f_s s) * ((A + (s : ℝ) • 1) * Ring.inverse (A + (s : ℝ) • 1)) := by
          rw [Ring.mul_inverse_cancel _ hAs_u, mul_one]
      _ = (Φ (f_s s) * (A + (s : ℝ) • 1)) * Ring.inverse (A + (s : ℝ) • 1) := by rw [mul_assoc]
      _ = A * Ring.inverse (A + (s : ℝ) • 1) := by rw [hmul_op]
  -- Integrability of `s ↦ s ^ ((p : ℝ) - 1) • f_s s` in `C(spectrum ℝ A, ℝ)`:
  have hspec_compact : IsCompact (spectrum ℝ A) := IsCompact.of_isClosed_subset
    (isCompact_closedBall 0 ‖A‖) (spectrum.isClosed A) (fun t ht => by
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact spectrum.norm_le_norm_of_mem ht)
  have hf_int : IntegrableOn (fun s : ℝ => (s ^ ((p : ℝ) - 1) : ℝ) • f_s s) (Ioi 0) := by
    have hbound : ∀ s : ℝ, 0 < s → ‖f_s s‖ ≤ (2 * ‖A‖ + 2) / (1 + s) := by
      intro s hs
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro t
      have ht0 : 0 < (t : ℝ) := hA_spec_pos t t.2
      have htle : (t : ℝ) ≤ ‖A‖ := by
        have := spectrum.norm_le_norm_of_mem t.2
        rwa [Real.norm_of_nonneg ht0.le] at this
      simp only [f_s, ContinuousMap.coe_mk, max_eq_left hs.le]
      rw [Real.norm_of_nonneg (by positivity)]
      by_cases hs1 : s ≤ 1
      · calc (t : ℝ) / ((t : ℝ) + s) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          _ ≤ (2 * ‖A‖ + 2) / (1 + s) := by
              rw [le_div_iff₀ (by linarith)]
              have hA0 : 0 ≤ ‖A‖ := norm_nonneg A
              nlinarith
      · push Not at hs1
        calc (t : ℝ) / ((t : ℝ) + s) ≤ ‖A‖ / s := by
              calc (t : ℝ) / ((t : ℝ) + s) ≤ (t : ℝ) / s := div_le_div_of_nonneg_left ht0.le hs (by linarith)
                _ ≤ ‖A‖ / s := div_le_div_of_nonneg_right htle hs.le
          _ ≤ (2 * ‖A‖ + 2) / (1 + s) := by
              rw [div_le_div_iff₀ hs (by linarith)]
              nlinarith [norm_nonneg A]
    have hdom : IntegrableOn (fun s : ℝ => (2 * ‖A‖ + 2) * (s ^ ((p : ℝ) - 1) / (1 + s))) (Ioi 0) :=
      (integrableOn_Ioi_rpow_div_one_add hp0 hp1).const_mul _
    refine hdom.mono' ?_ ?_
    · -- Continuity of `s ↦ f_s s` on `Ioi 0` in `C(spectrum ℝ A, ℝ)`:
      have hf_cont : ContinuousOn f_s (Ioi 0) := by
        rw [Metric.continuousOn_iff]
        intro s hs ε hε
        have hs0 : 0 < s := mem_Ioi.mp hs
        refine ⟨min (s / 2) (ε * (s / 2) ^ 2 / (‖A‖ + 1)), by positivity, fun s' hs' hdist => ?_⟩
        have hs'0 : 0 < s' := mem_Ioi.mp hs'
        have hlt1 : |s' - s| < s / 2 := lt_of_lt_of_le (by simpa [Real.dist_eq] using hdist) (min_le_left _ _)
        have hlt2 : |s' - s| < ε * (s / 2) ^ 2 / (‖A‖ + 1) :=
          lt_of_lt_of_le (by simpa [Real.dist_eq] using hdist) (min_le_right _ _)
        have hs'_ge : s / 2 < s' := by linarith [(abs_lt.mp hlt1).1]
        rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
        intro t
        have ht0 : 0 < (t : ℝ) := hA_spec_pos t t.2
        have htle : (t : ℝ) ≤ ‖A‖ := by
          have := spectrum.norm_le_norm_of_mem t.2
          rwa [Real.norm_of_nonneg ht0.le] at this
        simp only [ContinuousMap.sub_apply, f_s, ContinuousMap.coe_mk, max_eq_left hs0.le,
          max_eq_left hs'0.le, Real.norm_eq_abs]
        have hdiff : (t : ℝ) / ((t : ℝ) + s') - (t : ℝ) / ((t : ℝ) + s) =
            (t : ℝ) * (s - s') / (((t : ℝ) + s') * ((t : ℝ) + s)) := by
          field_simp [(by linarith : (t : ℝ) + s' ≠ 0), (by linarith : (t : ℝ) + s ≠ 0)]; ring
        rw [hdiff, abs_div, abs_mul, abs_of_pos ht0, abs_sub_comm,
          abs_of_pos (mul_pos (add_pos ht0 hs'0) (add_pos ht0 hs0))]
        have hden : (s / 2) ^ 2 ≤ ((t : ℝ) + s') * ((t : ℝ) + s) := by nlinarith
        calc (t : ℝ) * |s' - s| / (((t : ℝ) + s') * ((t : ℝ) + s))
            ≤ ‖A‖ * |s' - s| / (s / 2) ^ 2 := by
                have h1 : (t : ℝ) * |s' - s| ≤ ‖A‖ * |s' - s| :=
                  mul_le_mul_of_nonneg_right htle (abs_nonneg _)
                exact div_le_div₀ (by positivity) h1 (by positivity) hden
          _ ≤ (‖A‖ + 1) * |s' - s| / (s / 2) ^ 2 := by gcongr; linarith
          _ < (‖A‖ + 1) * (ε * (s / 2) ^ 2 / (‖A‖ + 1)) / (s / 2) ^ 2 := by
                gcongr
          _ = ε := by field_simp [(by positivity : (‖A‖ + 1 : ℝ) ≠ 0), (by positivity : (s / 2) ^ 2 ≠ 0)]
      have hcont : ContinuousOn (fun s : ℝ => (s ^ ((p : ℝ) - 1) : ℝ) • f_s s) (Ioi 0) :=
        (continuousOn_id.rpow_const fun s hs => Or.inl (mem_Ioi.mp hs).ne').smul hf_cont
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := mem_Ioi.mp hs
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
      calc s ^ ((p : ℝ) - 1) * ‖f_s s‖ ≤ s ^ ((p : ℝ) - 1) * ((2 * ‖A‖ + 2) / (1 + s)) :=
            mul_le_mul_of_nonneg_left (hbound s hs0) (Real.rpow_nonneg hs0.le _)
        _ = (2 * ‖A‖ + 2) * (s ^ ((p : ℝ) - 1) / (1 + s)) := by ring
  -- Evaluate the integral in `C(spectrum ℝ A, ℝ)` pointwise!
  let pow_p : C(spectrum ℝ A, ℝ) := ⟨fun t => (t : ℝ) ^ (p : ℝ),
    continuous_subtype_val.rpow_const fun t => Or.inl (hA_spec_pos t t.2).ne'⟩
  have hf_integral_eq : (Real.sin (Real.pi * p) / Real.pi : ℝ) •
      (∫ s in Ioi (0 : ℝ), (s ^ ((p : ℝ) - 1) : ℝ) • f_s s) = pow_p := by
    have hsin_pos : 0 < Real.sin (Real.pi * p) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    ext t
    have ht0 : 0 < (t : ℝ) := hA_spec_pos t t.2
    let ev : C(spectrum ℝ A, ℝ) →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun g => g t
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        1 (fun g => by simpa [one_mul] using ContinuousMap.norm_coe_le_norm g t)
    change (Real.sin (Real.pi * p) / Real.pi) * ev (∫ s in Ioi (0 : ℝ), (s ^ ((p : ℝ) - 1) : ℝ) • f_s s) =
      (t : ℝ) ^ (p : ℝ)
    rw [← ev.integral_comp_comm hf_int]
    have heval : ∫ s in Ioi (0 : ℝ), ev ((s ^ ((p : ℝ) - 1) : ℝ) • f_s s) =
        ∫ s in Ioi (0 : ℝ), s ^ ((p : ℝ) - 1) * ((t : ℝ) / ((t : ℝ) + s)) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      have hs0 : 0 < s := mem_Ioi.mp hs
      simp [ev, f_s, max_eq_left hs0.le]
    rw [heval, integral_Ioi_rpow_mul_div_add hp0 hp1 ht0]
    field_simp [Real.pi_pos.ne', hsin_pos.ne']
  -- Combine `CFC.conjSqrt Y` + `Φ` + `hf_integral_eq`!
  have hcomp_L : (CFC.conjSqrt Y).comp Φ (∫ s in Ioi (0 : ℝ), (s ^ ((p : ℝ) - 1) : ℝ) • f_s s) =
      ∫ s in Ioi (0 : ℝ), ((s ^ ((p : ℝ) - 1) : ℝ) : ℂ) • parSum s X Y := by
    rw [← ((CFC.conjSqrt Y).comp Φ).integral_comp_comm hf_int]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : 0 < s := mem_Ioi.mp hs
    simp only [ContinuousLinearMap.comp_apply, map_smul, hΦ_fs s hs0, ← hpar_eq s hs0]
    rfl
  unfold kuboMean step
  change (Real.sin (Real.pi * p) / Real.pi : ℝ) •
    (∫ s in Ioi (0 : ℝ), ((s ^ ((p : ℝ) - 1) : ℝ) : ℂ) • parSum s X Y) = CFC.conjSqrt Y (A ^ p)
  rw [← hcomp_L, ← map_smul, hf_integral_eq]
  simp only [ContinuousLinearMap.comp_apply]
  congr 1
  -- Show `Φ pow_p = A ^ p`!
  have hcont_p : ContinuousOn (fun x : ℝ => x ^ (p : ℝ)) (spectrum ℝ A) :=
    (Real.continuous_rpow_const hp0.le).continuousOn
  rw [CFC.nnrpow_eq_cfcₙ_real A p hA_nonneg,
    cfcₙ_eq_cfc (hf := (Real.continuous_rpow_const hp0.le).continuousOn) (hf0 := Real.zero_rpow hp0.ne'),
    cfc_apply (fun x : ℝ => x ^ (p : ℝ)) A hA_sa hcont_p]
  rfl

/-! ### Part 5: Iterated Holomorphic Mean, Induction, and Main Alzer Theorem -/

private noncomputable def iterMean : (H →L[ℂ] H) → List (H →L[ℂ] H) → (H →L[ℂ] H)
  | a, [] => a
  | a, b :: bs => kuboMean (headWeight bs.length : ℝ) a (iterMean b bs)

private lemma headWeight_pos (n : ℕ) : 0 < (headWeight n : ℝ) := by
  unfold headWeight; positivity

private lemma headWeight_lt_one (n : ℕ) : (headWeight n : ℝ) < 1 := by
  unfold headWeight
  push_cast
  rw [div_lt_one (by positivity)]
  linarith

private lemma iterMean_inCone {φ α M : ℝ} (hα : 0 < α) (hM : 0 < M) :
    ∀ (a : H →L[ℂ] H) (as : List (H →L[ℂ] H)),
      (∀ c ∈ a :: as, InCone φ α M c) →
      ∃ α' M', 0 < α' ∧ 0 < M' ∧ InCone φ α' M' (iterMean a as) := by
  intro a as
  induction as generalizing a with
  | nil =>
    intro h
    exact ⟨α, M, hα, hM, h a (by simp)⟩
  | cons b bs ih =>
    intro h
    obtain ⟨α₁, M₁, hα₁, hM₁, hcone₁⟩ := ih b (fun c hc => h c (by simp [hc]))
    let α₂ := min α α₁
    let M₂ := max M M₁
    have hα₂ : 0 < α₂ := lt_min hα hα₁
    have hM₂ : 0 < M₂ := lt_of_lt_of_le hM (le_max_left _ _)
    have ha₂ : InCone φ α₂ M₂ a := inCone_mono (min_le_left _ _) (le_max_left _ _) (h a (by simp))
    have hb₂ : InCone φ α₂ M₂ (iterMean b bs) :=
      inCone_mono (min_le_right _ _) (le_max_right _ _) hcone₁
    have hk := kuboMean_inCone (headWeight_pos bs.length) (headWeight_lt_one bs.length)
      hα₂ hM₂ ha₂ hb₂
    exact ⟨α₂ ^ 3 / M₂ ^ 2, M₂ ^ 2 / α₂, by positivity, by positivity, hk⟩

/-- Uniform norm bound on `iterMean` depending only on the list length and `(α, M)`, not on `φ`! -/
private lemma iterMean_cone_bounds_uniform (k : ℕ) {α M : ℝ} (hα : 0 < α) (hM : 0 < M) :
    ∃ α' M', 0 < α' ∧ 0 < M' ∧
      ∀ (φ : ℝ) (a : H →L[ℂ] H) (as : List (H →L[ℂ] H)),
        as.length = k → (∀ c ∈ a :: as, InCone φ α M c) →
        InCone φ α' M' (iterMean a as) := by
  induction k with
  | zero =>
    refine ⟨α, M, hα, hM, fun φ a as hlen h => ?_⟩
    cases as with
    | nil => exact h a (by simp)
    | cons _ _ => simp at hlen
  | succ k ih =>
    obtain ⟨α₁, M₁, hα₁, hM₁, h1⟩ := ih
    let α₂ := min α α₁
    let M₂ := max M M₁
    have hα₂ : 0 < α₂ := lt_min hα hα₁
    have hM₂ : 0 < M₂ := lt_of_lt_of_le hM (le_max_left _ _)
    refine ⟨α₂ ^ 3 / M₂ ^ 2, M₂ ^ 2 / α₂, by positivity, by positivity, fun φ a as hlen h => ?_⟩
    cases as with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : bs.length = k := Nat.succ.inj hlen
      have hcone₁ := h1 φ b bs hlen' (fun c hc => h c (by simp [hc]))
      have ha₂ : InCone φ α₂ M₂ a := inCone_mono (min_le_left _ _) (le_max_left _ _) (h a (by simp))
      have hb₂ : InCone φ α₂ M₂ (iterMean b bs) :=
        inCone_mono (min_le_right _ _) (le_max_right _ _) hcone₁
      exact kuboMean_inCone (headWeight_pos bs.length) (headWeight_lt_one bs.length)
        hα₂ hM₂ ha₂ hb₂

private lemma iterMean_smul_pos {c φ α M : ℝ} (hc : 0 < c) (hα : 0 < α) (hM : 0 < M) :
    ∀ (a : H →L[ℂ] H) (as : List (H →L[ℂ] H)),
      (∀ d ∈ a :: as, InCone φ α M d) →
      iterMean ((c : ℂ) • a) (as.map fun d => (c : ℂ) • d) = (c : ℂ) • iterMean a as := by
  intro a as
  induction as generalizing a with
  | nil => intro _; rfl
  | cons b bs ih =>
    intro h
    simp only [List.map_cons, List.length_map, iterMean]
    rw [ih b (fun d hd => h d (by simp [hd]))]
    obtain ⟨α₁, M₁, hα₁, hM₁, hcone₁⟩ := iterMean_inCone hα hM b bs (fun d hd => h d (by simp [hd]))
    let α₂ := min α α₁
    let M₂ := max M M₁
    have hα₂ : 0 < α₂ := lt_min hα hα₁
    have hM₂ : 0 < M₂ := lt_of_lt_of_le hM (le_max_left _ _)
    exact kuboMean_smul_pos hc hα₂ hM₂
      (inCone_mono (min_le_left _ _) (le_max_left _ _) (h a (by simp)))
      (inCone_mono (min_le_right _ _) (le_max_right _ _) hcone₁)

private lemma iterMean_eq_geometric {α M : ℝ} (hα : 0 < α) (hM : 0 < M) :
    ∀ (a : H →L[ℂ] H) (as : List (H →L[ℂ] H)),
      (∀ d ∈ a :: as, IsSelfAdjoint d ∧ InCone 0 α M d) →
      iterMean a as = geometric a as ∧ IsSelfAdjoint (iterMean a as) := by
  intro a as
  induction as generalizing a with
  | nil =>
    intro h
    exact ⟨rfl, (h a (by simp)).1⟩
  | cons b bs ih =>
    intro h
    obtain ⟨heq, hsa⟩ := ih b (fun d hd => h d (by simp [hd]))
    obtain ⟨α₁, M₁, hα₁, hM₁, hcone₁⟩ :=
      iterMean_inCone hα hM b bs (fun d hd => (h d (by simp [hd])).2)
    let α₂ := min α α₁
    let M₂ := max M M₁
    have hα₂ : 0 < α₂ := lt_min hα hα₁
    have hM₂ : 0 < M₂ := lt_of_lt_of_le hM (le_max_left _ _)
    have ha_cone : InCone 0 α₂ M₂ a :=
      inCone_mono (min_le_left _ _) (le_max_left _ _) (h a (by simp)).2
    have hb_cone : InCone 0 α₂ M₂ (iterMean b bs) :=
      inCone_mono (min_le_right _ _) (le_max_right _ _) hcone₁
    have hstep := kuboMean_eq_step (headWeight_pos bs.length) (headWeight_lt_one bs.length)
      hα₂ hM₂ (h a (by simp)).1 hsa ha_cone hb_cone
    have hnonneg : 0 ≤ step (headWeight bs.length) a (iterMean b bs) :=
      conjSqrt_nonneg CFC.nnrpow_nonneg
    refine ⟨?_, ?_⟩
    · simp only [iterMean, geometric, ← heq, hstep]
    · simp only [iterMean, hstep]
      exact hnonneg.isSelfAdjoint

private lemma iterMean_one_eq_one :
    ∀ (as : List (H →L[ℂ] H)),
      iterMean (1 : H →L[ℂ] H) (as.map fun _ => (1 : H →L[ℂ] H)) = 1 := by
  intro as
  induction as with
  | nil => rfl
  | cons _ bs ih =>
    simp only [List.map_cons, List.length_map, iterMean, ih]
    exact kuboMean_one_one (headWeight_pos bs.length) (headWeight_lt_one bs.length)

/-- Clean open-set version of `hasDerivAt_iterMean` for affine families `z ↦ 1 + z • Vᵢ`. -/
private lemma hasDerivAt_iterMean_affine_open {φ α M : ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hα : 0 < α) (hM : 0 < M) :
    ∀ (V : H →L[ℂ] H) (Vs : List (H →L[ℂ] H)),
      (∀ W ∈ V :: Vs, ∀ z ∈ U, InCone φ α M (1 + z • W)) →
      ∃ (α' M' D' : ℝ) (G' : ℂ → (H →L[ℂ] H)),
        0 < α' ∧ 0 < M' ∧ 0 ≤ D' ∧
        (∀ z ∈ U, InCone φ α' M' (iterMean (1 + z • V) (Vs.map fun W => 1 + z • W))) ∧
        (∀ z ∈ U, HasDerivAt (fun w : ℂ => iterMean (1 + w • V) (Vs.map fun W => 1 + w • W)) (G' z) z ∧
          ‖G' z‖ ≤ D') := by
  intro V Vs
  induction Vs generalizing V with
  | nil =>
    intro hcone
    refine ⟨α, M, ‖V‖, fun _ => V, hα, hM, norm_nonneg V,
      fun z hz => hcone V (by simp) z hz, fun z _ => ?_⟩
    refine ⟨?_, le_rfl⟩
    have h1 : HasDerivAt (fun w : ℂ => (1 : H →L[ℂ] H) + w • V) ((1 : ℂ) • V) z :=
      ((hasDerivAt_id z).smul_const V).const_add 1
    simpa [iterMean, one_smul] using h1
  | cons W Ws ih =>
    intro hcone
    obtain ⟨α₁, M₁, D₁, G₁', hα₁, hM₁, hD₁, hcone₁, hderiv₁⟩ :=
      ih W (fun T hT z hz => hcone T (by simp [hT]) z hz)
    let α₂ := min α α₁
    let M₂ := max M M₁
    let D₂ := max ‖V‖ D₁
    have hα₂ : 0 < α₂ := lt_min hα hα₁
    have hM₂ : 0 < M₂ := lt_of_lt_of_le hM (le_max_left _ _)
    have hD₂ : 0 ≤ D₂ := le_trans (norm_nonneg V) (le_max_left _ _)
    let p := (headWeight Ws.length : ℝ)
    have hp0 : 0 < p := headWeight_pos Ws.length
    have hp1 : p < 1 := headWeight_lt_one Ws.length
    have hsin_pos : 0 < Real.sin (Real.pi * p) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    let X : ℂ → (H →L[ℂ] H) := fun w => 1 + w • V
    let G : ℂ → (H →L[ℂ] H) := fun w => iterMean (1 + w • W) (Ws.map fun T => 1 + w • T)
    let G' : ℂ → (H →L[ℂ] H) := fun z =>
      ((Real.sin (Real.pi * p) / Real.pi : ℝ) : ℂ) •
        ∫ s in Ioi (0 : ℝ), ((s ^ (p - 1) : ℝ) : ℂ) •
          (parSum s (X z) (G z) *
            (Ring.inverse (G z) * G₁' z * Ring.inverse (G z) +
             (s : ℂ) • (Ring.inverse (X z) * V * Ring.inverse (X z))) *
            parSum s (X z) (G z))
    have hX_c : ∀ z ∈ U, InCone φ α₂ M₂ (X z) := fun z hz =>
      inCone_mono (min_le_left _ _) (le_max_left _ _) (hcone V (by simp) z hz)
    have hG_c : ∀ z ∈ U, InCone φ α₂ M₂ (G z) := fun z hz =>
      inCone_mono (min_le_right _ _) (le_max_right _ _) (hcone₁ z hz)
    have hX_d : ∀ z ∈ U, HasDerivAt X V z := fun z _ => by
      simpa [X, one_smul] using ((hasDerivAt_id z).smul_const V).const_add (1 : H →L[ℂ] H)
    have hX_bd : ∀ z ∈ U, ‖V‖ ≤ D₂ := fun _ _ => le_max_left _ _
    have hG_d : ∀ z ∈ U, HasDerivAt G (G₁' z) z := fun z hz => (hderiv₁ z hz).1
    have hG_bd : ∀ z ∈ U, ‖G₁' z‖ ≤ D₂ := fun z hz => le_trans (hderiv₁ z hz).2 (le_max_right _ _)
    refine ⟨α₂ ^ 3 / M₂ ^ 2, M₂ ^ 2 / α₂, M₂ ^ 4 * D₂ / α₂ ^ 4, G',
      by positivity, by positivity, by positivity, ?_, ?_⟩
    · intro z hz
      simpa only [List.map_cons, List.length_map, iterMean] using
        kuboMean_inCone hp0 hp1 hα₂ hM₂ (hX_c z hz) (hG_c z hz)
    · intro z hz
      refine ⟨?_, ?_⟩
      · simpa only [List.map_cons, List.length_map, iterMean] using
          hasDerivAt_kuboMean hp0 hp1 hα₂ hM₂ hD₂ (hU.mem_nhds hz) hX_c hG_c hX_d hG_d hX_bd hG_bd
      · -- Bound `‖G' z‖ ≤ M₂ ^ 4 * D₂ / α₂ ^ 4`!
        have hc_pos : 0 < Real.sin (Real.pi * p) / Real.pi := by positivity
        unfold G'
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
        have hint_sc := integrableOn_Ioi_rpow_div_one_add hp0 hp1
        have hval := integral_Ioi_rpow_div_one_add hp0 hp1
        have hbd_pt : ∀ s ∈ Ioi (0 : ℝ),
            ‖((s ^ (p - 1) : ℝ) : ℂ) •
              (parSum s (X z) (G z) *
                (Ring.inverse (G z) * G₁' z * Ring.inverse (G z) +
                 (s : ℂ) • (Ring.inverse (X z) * V * Ring.inverse (X z))) *
                parSum s (X z) (G z))‖ ≤
              (M₂ ^ 4 * D₂ / α₂ ^ 4) * (s ^ (p - 1) / (1 + s)) := by
          intro s hs
          have hs0 : 0 < s := mem_Ioi.mp hs
          have h1s : 0 < 1 + s := by linarith
          have hps_n := (parSum_inCone hα₂ hM₂ hs0 (hX_c z hz) (hG_c z hz)).1
          have hXi_n := (isUnit_of_inCone hα₂ (hX_c z hz)).2
          have hGi_n := (isUnit_of_inCone hα₂ (hG_c z hz)).2
          have htermG : ‖Ring.inverse (G z) * G₁' z * Ring.inverse (G z)‖ ≤ D₂ / α₂ ^ 2 := by
            calc _ ≤ ‖Ring.inverse (G z)‖ * ‖G₁' z‖ * ‖Ring.inverse (G z)‖ :=
                  le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
              _ ≤ α₂⁻¹ * D₂ * α₂⁻¹ :=
                  mul_le_mul (mul_le_mul hGi_n (hG_bd z hz) (norm_nonneg _) (inv_nonneg.mpr hα₂.le))
                    hGi_n (norm_nonneg _) (by positivity)
              _ = D₂ / α₂ ^ 2 := by ring
          have htermX : ‖(s : ℂ) • (Ring.inverse (X z) * V * Ring.inverse (X z))‖ ≤ s * (D₂ / α₂ ^ 2) := by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
            refine mul_le_mul_of_nonneg_left ?_ hs0.le
            calc _ ≤ ‖Ring.inverse (X z)‖ * ‖V‖ * ‖Ring.inverse (X z)‖ :=
                  le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
              _ ≤ α₂⁻¹ * D₂ * α₂⁻¹ :=
                  mul_le_mul (mul_le_mul hXi_n (hX_bd z hz) (norm_nonneg _) (inv_nonneg.mpr hα₂.le))
                    hXi_n (norm_nonneg _) (by positivity)
              _ = D₂ / α₂ ^ 2 := by ring
          have hmid_n : ‖Ring.inverse (G z) * G₁' z * Ring.inverse (G z) +
              (s : ℂ) • (Ring.inverse (X z) * V * Ring.inverse (X z))‖ ≤ (1 + s) * (D₂ / α₂ ^ 2) := by
            calc _ ≤ _ + _ := norm_add_le _ _
              _ ≤ D₂ / α₂ ^ 2 + s * (D₂ / α₂ ^ 2) := add_le_add htermG htermX
              _ = (1 + s) * (D₂ / α₂ ^ 2) := by ring
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
          let M_mid : H →L[ℂ] H := Ring.inverse (G z) * G₁' z * Ring.inverse (G z) +
              (s : ℂ) • (Ring.inverse (X z) * V * Ring.inverse (X z))
          have hprod : ‖parSum s (X z) (G z) * M_mid * parSum s (X z) (G z)‖ ≤ (M₂ ^ 4 * D₂ / α₂ ^ 4) / (1 + s) := by
            calc _ ≤ ‖parSum s (X z) (G z)‖ * ‖M_mid‖ * ‖parSum s (X z) (G z)‖ :=
                  le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
              _ ≤ (M₂ ^ 2 / (α₂ * (1 + s))) * ((1 + s) * (D₂ / α₂ ^ 2)) * (M₂ ^ 2 / (α₂ * (1 + s))) :=
                  mul_le_mul (mul_le_mul hps_n hmid_n (norm_nonneg _) (by positivity))
                    hps_n (norm_nonneg _) (by positivity)
              _ = (M₂ ^ 4 * D₂ / α₂ ^ 4) / (1 + s) := by field_simp [hα₂.ne', h1s.ne']
          calc s ^ (p - 1) * ‖parSum s (X z) (G z) * M_mid * parSum s (X z) (G z)‖
              ≤ s ^ (p - 1) * ((M₂ ^ 4 * D₂ / α₂ ^ 4) / (1 + s)) :=
                  mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hs0.le _)
            _ = (M₂ ^ 4 * D₂ / α₂ ^ 4) * (s ^ (p - 1) / (1 + s)) := by ring
        have hint_integrand : IntegrableOn (fun s : ℝ => ((s ^ (p - 1) : ℝ) : ℂ) •
            (parSum s (X z) (G z) *
              (Ring.inverse (G z) * G₁' z * Ring.inverse (G z) +
               (s : ℂ) • (Ring.inverse (X z) * V * Ring.inverse (X z))) *
              parSum s (X z) (G z))) (Ioi 0) := by
          refine (hint_sc.const_mul (M₂ ^ 4 * D₂ / α₂ ^ 4)).mono' ?_ ?_
          · have hps := parSum_continuousOn_Ioi hα₂ hM₂ (hX_c z hz) (hG_c z hz)
            have hrp : ContinuousOn (fun s : ℝ => ((s ^ (p - 1) : ℝ) : ℂ)) (Ioi 0) :=
              Complex.continuous_ofReal.continuousOn.comp
                (continuousOn_id.rpow_const fun s hs => Or.inl (mem_Ioi.mp hs).ne') (mapsTo_univ _ _)
            have hmid : ContinuousOn (fun s : ℝ =>
                Ring.inverse (G z) * G₁' z * Ring.inverse (G z) +
                (s : ℂ) • (Ring.inverse (X z) * V * Ring.inverse (X z))) (Ioi 0) :=
              continuousOn_const.add
                ((Complex.continuous_ofReal.continuousOn).smul continuousOn_const)
            exact (hrp.smul ((hps.mul hmid).mul hps)).aestronglyMeasurable measurableSet_Ioi
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
            exact hbd_pt s hs
        have hnorm_le : ‖∫ s in Ioi (0 : ℝ), ((s ^ (p - 1) : ℝ) : ℂ) •
            (parSum s (X z) (G z) *
              (Ring.inverse (G z) * G₁' z * Ring.inverse (G z) +
               (s : ℂ) • (Ring.inverse (X z) * V * Ring.inverse (X z))) *
              parSum s (X z) (G z))‖ ≤
            (M₂ ^ 4 * D₂ / α₂ ^ 4) * (Real.pi / Real.sin (Real.pi * p)) := by
          calc _ ≤ ∫ s in Ioi (0 : ℝ), ‖((s ^ (p - 1) : ℝ) : ℂ) • _‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ s in Ioi (0 : ℝ), (M₂ ^ 4 * D₂ / α₂ ^ 4) * (s ^ (p - 1) / (1 + s)) :=
                MeasureTheory.setIntegral_mono_on hint_integrand.norm (hint_sc.const_mul _)
                  measurableSet_Ioi hbd_pt
            _ = (M₂ ^ 4 * D₂ / α₂ ^ 4) * (Real.pi / Real.sin (Real.pi * p)) := by
                rw [MeasureTheory.integral_const_mul, hval]
        calc (Real.sin (Real.pi * p) / Real.pi) * ‖∫ s in Ioi (0 : ℝ), _‖
            ≤ (Real.sin (Real.pi * p) / Real.pi) *
                ((M₂ ^ 4 * D₂ / α₂ ^ 4) * (Real.pi / Real.sin (Real.pi * p))) :=
                mul_le_mul_of_nonneg_left hnorm_le hc_pos.le
          _ = M₂ ^ 4 * D₂ / α₂ ^ 4 := by field_simp [Real.pi_pos.ne', hsin_pos.ne']

/-- At `z = 0`, the derivative of `w ↦ iterMean (1 + w • V) (Vs.map (1 + w • ·))` is `arithmetic V Vs`. -/
private lemma hasDerivAt_iterMean_affine_at_zero {α M : ℝ} {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (hα : 0 < α) (hM : 0 < M) :
    ∀ (V : H →L[ℂ] H) (Vs : List (H →L[ℂ] H)),
      (∀ W ∈ V :: Vs, ∀ z ∈ U, InCone 0 α M (1 + z • W)) →
      HasDerivAt (fun w : ℂ => iterMean (1 + w • V) (Vs.map fun W => 1 + w • W)) (arithmetic V Vs) 0 := by
  intro V Vs
  induction Vs generalizing V with
  | nil =>
    intro _
    have h1 : HasDerivAt (fun w : ℂ => (1 : H →L[ℂ] H) + w • V) ((1 : ℂ) • V) 0 :=
      ((hasDerivAt_id (0 : ℂ)).smul_const V).const_add 1
    simpa [iterMean, arithmetic, one_smul] using h1
  | cons W Ws ih =>
    intro hcone
    have hG0 := ih W (fun T hT z hz => hcone T (by simp [hT]) z hz)
    obtain ⟨α₁, M₁, D₁, G₁', hα₁, hM₁, hD₁, hcone₁, hderiv₁⟩ :=
      hasDerivAt_iterMean_affine_open hU hα hM W Ws (fun T hT z hz => hcone T (by simp [hT]) z hz)
    have hG₁'_0 : G₁' 0 = arithmetic W Ws := (hderiv₁ 0 h0).1.unique hG0
    let α₂ := min α α₁
    let M₂ := max M M₁
    let D₂ := max ‖V‖ D₁
    have hα₂ : 0 < α₂ := lt_min hα hα₁
    have hM₂ : 0 < M₂ := lt_of_lt_of_le hM (le_max_left _ _)
    have hD₂ : 0 ≤ D₂ := le_trans (norm_nonneg V) (le_max_left _ _)
    let p := (headWeight Ws.length : ℝ)
    have hp0 : 0 < p := headWeight_pos Ws.length
    have hp1 : p < 1 := headWeight_lt_one Ws.length
    have hX1 : (1 : H →L[ℂ] H) + (0 : ℂ) • V = 1 := by simp
    have hG1 : iterMean ((1 : H →L[ℂ] H) + (0 : ℂ) • W) (Ws.map fun T => 1 + (0 : ℂ) • T) = 1 := by
      simp only [zero_smul, add_zero]
      exact iterMean_one_eq_one Ws
    have hd := hasDerivAt_kuboMean_at_one hp0 hp1 hα₂ hM₂ hD₂ (hU.mem_nhds h0)
      (fun z hz => inCone_mono (min_le_left _ _) (le_max_left _ _) (hcone V (by simp) z hz))
      (fun z hz => inCone_mono (min_le_right _ _) (le_max_right _ _) (hcone₁ z hz))
      (fun z _ => by simpa [one_smul] using ((hasDerivAt_id z).smul_const V).const_add (1 : H →L[ℂ] H))
      (fun z hz => (hderiv₁ z hz).1)
      (fun _ _ => le_max_left _ _)
      (fun z hz => le_trans (hderiv₁ z hz).2 (le_max_right _ _))
      hX1 hG1
    rw [hG₁'_0] at hd
    have hsm : ∀ (c : ℝ) (T : H →L[ℂ] H), (c : ℂ) • T = c • T := fun _ _ => rfl
    simpa only [List.map_cons, List.length_map, iterMean, arithmetic, p, hsm] using hd

private lemma foldr_max_ge_one (L : List (H →L[ℂ] H)) :
    1 ≤ L.foldr (fun W acc => max ‖W‖ acc) 1 := by
  induction L with
  | nil => exact le_rfl
  | cons _ _ ih => exact le_trans ih (le_max_right _ _)

private lemma le_foldr_max {L : List (H →L[ℂ] H)} {W : H →L[ℂ] H} (hW : W ∈ L) :
    ‖W‖ ≤ L.foldr (fun T acc => max ‖T‖ acc) 1 := by
  induction L with
  | nil => simp at hW
  | cons T Ts ih =>
    simp only [List.mem_cons, List.foldr_cons] at hW ⊢
    rcases hW with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

private lemma alzer_strict_inner {W : H →L[ℂ] H} (hsa : IsSelfAdjoint W) (z : ℂ) (y : H) :
    ⟪y, ((1 : H →L[ℂ] H) + z • W) y⟫_ℂ = ((‖y‖ ^ 2 : ℝ) : ℂ) + z * (form W y : ℂ) := by
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa
  have hyy : ⟪W y, y⟫_ℂ = ⟪y, W y⟫_ℂ := hsym y y
  have hW_im0 : (⟪W y, y⟫_ℂ).im = 0 :=
    Complex.conj_eq_iff_im.mp (by rw [inner_conj_symm, ← hyy])
  have hW_real : ⟪y, W y⟫_ℂ = (form W y : ℂ) := by
    rw [← hyy]
    apply Complex.ext
    · simp [form]
    · simp [hW_im0]
  simp only [ContinuousLinearMap.coe_add', Pi.add_apply, ContinuousLinearMap.coe_smul',
    Pi.smul_apply, ContinuousLinearMap.one_apply, inner_add_right, inner_smul_right,
    inner_self_eq_complex_norm_sq, hW_real]

/-- Linear growth bound for `z ↦ ⟪x, iterMean (1 + z • V) (Vs.map (1 + z • ·)) x⟫_ℂ` on `ℂ₊`. -/
private lemma alzer_strict_growth {η r' : ℝ} (hη : 0 < η) (hr' : r' < 1) (hηr' : η ≤ r')
    (V : H →L[ℂ] H) (Vs : List (H →L[ℂ] H))
    (hV : ∀ W ∈ V :: Vs, IsSelfAdjoint W ∧ ∀ y : H, η * ‖y‖ ^ 2 ≤ form W y ∧ form W y ≤ r' * ‖y‖ ^ 2)
    (x : H) :
    ∃ C > 0, ∀ z : ℂ, 0 < z.im → 4 / η ≤ ‖z‖ →
      ‖⟪x, iterMean (1 + z • V) (Vs.map fun W => 1 + z • W) x⟫_ℂ‖ ≤ C * ‖z‖ := by
  let M_V : ℝ := (V :: Vs).foldr (fun W acc => max ‖W‖ acc) 1
  have hMV_ge1 : 1 ≤ M_V := foldr_max_ge_one (V :: Vs)
  have hMV_pos : 0 < M_V := by linarith
  have h1zW_norm : ∀ W ∈ V :: Vs, ∀ z : ℂ, ‖(1 : H →L[ℂ] H) + z • W‖ ≤ 1 + ‖z‖ * M_V := by
    intro W hW z
    calc ‖(1 : H →L[ℂ] H) + z • W‖ ≤ ‖(1 : H →L[ℂ] H)‖ + ‖z • W‖ := norm_add_le _ _
      _ ≤ 1 + ‖z‖ * ‖W‖ := by rw [norm_smul]; exact add_le_add opNorm_one_le le_rfl
      _ ≤ 1 + ‖z‖ * M_V := by gcongr; exact le_foldr_max hW
  obtain ⟨_, M_unif, _, hMunif_pos, hMunif⟩ :=
    iterMean_cone_bounds_uniform (H := H) Vs.length (by positivity : 0 < η / 4) (by positivity : 0 < 1 + M_V)
  refine ⟨M_unif * (‖x‖ ^ 2 + 1), by positivity, fun z hz hzn => ?_⟩
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hzn
  have h1_le_zn : 1 ≤ ‖z‖ := by
    have : 1 ≤ 4 / η := by rw [le_div_iff₀ hη]; linarith
    linarith
  have hrescaled_cone : ∃ φ : ℝ, ∀ W ∈ V :: Vs,
      InCone φ (η / 4) (1 + M_V) (((‖z‖⁻¹ : ℝ) : ℂ) • ((1 : H →L[ℂ] H) + z • W)) := by
    have hnorm_sc : ∀ W ∈ V :: Vs, ‖((‖z‖⁻¹ : ℝ) : ℂ) • ((1 : H →L[ℂ] H) + z • W)‖ ≤ 1 + M_V := by
      intro W hW
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le)]
      calc ‖z‖⁻¹ * ‖(1 : H →L[ℂ] H) + z • W‖ ≤ ‖z‖⁻¹ * (1 + ‖z‖ * M_V) :=
            mul_le_mul_of_nonneg_left (h1zW_norm W hW z) (inv_nonneg.mpr hz_pos.le)
        _ = ‖z‖⁻¹ + M_V := by field_simp [hz_pos.ne']
        _ ≤ 1 + M_V := by
            have : ‖z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1_le_zn
            linarith
    by_cases hre_pos : ‖z‖ / 2 ≤ z.re
    · refine ⟨0, fun W hW => ⟨hnorm_sc W hW, fun y => ?_⟩⟩
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
        ContinuousLinearMap.coe_smul', Pi.smul_apply, inner_smul_right,
        alzer_strict_inner (hV W hW).1 z y,
        Complex.re_ofReal_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      have hWy := ((hV W hW).2 y).1
      have hny : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _
      have h1 : (η / 2) * ‖y‖ ^ 2 ≤ ‖z‖⁻¹ * (z.re * form W y) := by
        rw [inv_mul_eq_div, le_div_iff₀ hz_pos]
        calc η / 2 * ‖y‖ ^ 2 * ‖z‖ = (‖z‖ / 2) * (η * ‖y‖ ^ 2) := by ring
          _ ≤ z.re * form W y := mul_le_mul hre_pos hWy (by positivity) (by linarith)
      have h2 : 0 ≤ ‖z‖⁻¹ * ‖y‖ ^ 2 := by positivity
      nlinarith
    · by_cases hre_neg : z.re ≤ -(‖z‖ / 2)
      · refine ⟨Real.pi, fun W hW => ⟨hnorm_sc W hW, fun y => ?_⟩⟩
        rw [Complex.exp_pi_mul_I]
        simp only [neg_mul, one_mul, Complex.neg_re, ContinuousLinearMap.coe_smul',
          Pi.smul_apply, inner_smul_right, alzer_strict_inner (hV W hW).1 z y,
          Complex.re_ofReal_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero]
        have hWy := ((hV W hW).2 y).1
        have hny : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _
        have hinv_le : ‖z‖⁻¹ ≤ η / 4 := by
          rw [inv_le_iff_one_le_mul₀ hz_pos]
          have := (div_le_iff₀ hη).mp hzn
          linarith
        have h1 : (η / 2) * ‖y‖ ^ 2 ≤ ‖z‖⁻¹ * ((-z.re) * form W y) := by
          rw [inv_mul_eq_div, le_div_iff₀ hz_pos]
          calc η / 2 * ‖y‖ ^ 2 * ‖z‖ = (‖z‖ / 2) * (η * ‖y‖ ^ 2) := by ring
            _ ≤ (-z.re) * form W y := mul_le_mul (by linarith) hWy (by positivity) (by linarith)
        have h2 : ‖z‖⁻¹ * ‖y‖ ^ 2 ≤ (η / 4) * ‖y‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hinv_le hny
        nlinarith
      · push Not at hre_pos hre_neg
        refine ⟨-(Real.pi / 2), fun W hW => ⟨hnorm_sc W hW, fun y => ?_⟩⟩
        have hexp : Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * I) = -I := by
          rw [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat, neg_mul,
            Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
        rw [hexp]
        simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          zero_mul, one_mul, zero_sub, neg_neg, ContinuousLinearMap.coe_smul', Pi.smul_apply,
          inner_smul_right, alzer_strict_inner (hV W hW).1 z y, Complex.im_ofReal_mul,
          Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          add_zero, zero_add]
        have him_ge : ‖z‖ / 2 ≤ z.im := by
          have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; ring
          have hre_sq : z.re ^ 2 < (‖z‖ / 2) ^ 2 := by nlinarith
          nlinarith
        have hWy := ((hV W hW).2 y).1
        have hny : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _
        have h1 : (η / 2) * ‖y‖ ^ 2 ≤ ‖z‖⁻¹ * (z.im * form W y) := by
          rw [inv_mul_eq_div, le_div_iff₀ hz_pos]
          calc η / 2 * ‖y‖ ^ 2 * ‖z‖ = (‖z‖ / 2) * (η * ‖y‖ ^ 2) := by ring
            _ ≤ z.im * form W y := mul_le_mul him_ge hWy (by positivity) hz.le
        nlinarith
  obtain ⟨φ, hφ_cone⟩ := hrescaled_cone
  have hcone_unif := hMunif φ (((‖z‖⁻¹ : ℝ) : ℂ) • (1 + z • V))
    (Vs.map fun W => ((‖z‖⁻¹ : ℝ) : ℂ) • (1 + z • W)) (by simp) (by
      intro c hc
      simp only [List.mem_cons, List.mem_map] at hc
      rcases hc with rfl | ⟨W, hW, rfl⟩
      · exact hφ_cone V (by simp)
      · exact hφ_cone W (by simp [hW]))
  have hG_eq : iterMean (1 + z • V) (Vs.map fun W => 1 + z • W) = ((‖z‖ : ℝ) : ℂ) •
      iterMean (((‖z‖⁻¹ : ℝ) : ℂ) • (1 + z • V))
        (Vs.map fun W => ((‖z‖⁻¹ : ℝ) : ℂ) • (1 + z • W)) := by
    have hsc := iterMean_smul_pos hz_pos (by positivity : 0 < η / 4) (by positivity : 0 < 1 + M_V)
      (((‖z‖⁻¹ : ℝ) : ℂ) • (1 + z • V)) (Vs.map fun W => ((‖z‖⁻¹ : ℝ) : ℂ) • (1 + z • W)) (by
        intro c hc
        simp only [List.mem_cons, List.mem_map] at hc
        rcases hc with rfl | ⟨W, hW, rfl⟩
        · exact hφ_cone V (by simp)
        · exact hφ_cone W (by simp [hW]))
    rw [← hsc]
    have hcancel : ∀ T : H →L[ℂ] H, ((‖z‖ : ℝ) : ℂ) • (((‖z‖⁻¹ : ℝ) : ℂ) • T) = T := fun T => by
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hz_pos.ne', Complex.ofReal_one, one_smul]
    simp only [hcancel, List.map_map, Function.comp_def]
  have hG_norm : ‖iterMean (1 + z • V) (Vs.map fun W => 1 + z • W)‖ ≤ M_unif * ‖z‖ := by
    rw [hG_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hz_pos.le]
    calc ‖z‖ * ‖iterMean _ _‖ ≤ ‖z‖ * M_unif := mul_le_mul_of_nonneg_left hcone_unif.1 hz_pos.le
      _ = M_unif * ‖z‖ := mul_comm _ _
  calc ‖⟪x, iterMean (1 + z • V) (Vs.map fun W => 1 + z • W) x⟫_ℂ‖
      ≤ ‖x‖ * ‖iterMean (1 + z • V) (Vs.map fun W => 1 + z • W) x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖iterMean (1 + z • V) (Vs.map fun W => 1 + z • W)‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ x) (norm_nonneg x)
    _ = ‖iterMean (1 + z • V) (Vs.map fun W => 1 + z • W)‖ * ‖x‖ ^ 2 := by ring
    _ ≤ (M_unif * ‖z‖) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hG_norm (sq_nonneg _)
    _ ≤ (M_unif * (‖x‖ ^ 2 + 1)) * ‖z‖ := by nlinarith [hMunif_pos, hz_pos]

/-- Main strictly-positive bounded Alzer theorem:
for self-adjoint `V_i` with `η ‖x‖² ≤ form V_i x ≤ r' ‖x‖²` (`0 < η ≤ r' < 1`),
`form (geometric (1 + V₀) ...) x - form (geometric (1 - V₀) ...) x ≥ 2 * form (arithmetic V₀ ...) x`. -/
private theorem alzer_strict_bound {η r' : ℝ} (hη : 0 < η) (hr' : r' < 1) (hηr' : η ≤ r')
    (V : H →L[ℂ] H) (Vs : List (H →L[ℂ] H))
    (hV : ∀ W ∈ V :: Vs, IsSelfAdjoint W ∧ ∀ y : H, η * ‖y‖ ^ 2 ≤ form W y ∧ form W y ≤ r' * ‖y‖ ^ 2)
    (x : H) :
    2 * form (arithmetic V Vs) x ≤
      form (geometric (1 + V) (Vs.map fun W => 1 + W)) x -
        form (geometric (1 - V) (Vs.map fun W => 1 - W)) x := by
  have hr'_pos : 0 < r' := lt_of_lt_of_le hη hηr'
  let M_V : ℝ := (V :: Vs).foldr (fun W acc => max ‖W‖ acc) 1
  have hMV_ge1 : 1 ≤ M_V := foldr_max_ge_one (V :: Vs)
  have hMV_pos : 0 < M_V := by linarith
  have h1zW_norm : ∀ W ∈ V :: Vs, ∀ z : ℂ, ‖(1 : H →L[ℂ] H) + z • W‖ ≤ 1 + ‖z‖ * M_V := by
    intro W hW z
    calc ‖(1 : H →L[ℂ] H) + z • W‖ ≤ ‖(1 : H →L[ℂ] H)‖ + ‖z • W‖ := norm_add_le _ _
      _ ≤ 1 + ‖z‖ * ‖W‖ := by rw [norm_smul]; exact add_le_add opNorm_one_le le_rfl
      _ ≤ 1 + ‖z‖ * M_V := by gcongr; exact le_foldr_max hW
  let Lx : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H x)
  let G : ℂ → (H →L[ℂ] H) := fun z => iterMean (1 + z • V) (Vs.map fun W => 1 + z • W)
  let f : ℂ → ℂ := fun z => Lx (G z)
  set ρ : ℝ := (1 / r' - 1) / 4
  have hρ : 0 < ρ := by
    have h1 : 1 < 1 / r' := (one_lt_div hr'_pos).mpr hr'
    dsimp only [ρ]; linarith
  have h12rho : (1 + 2 * ρ) * r' = (1 + r') / 2 := by
    dsimp only [ρ]; field_simp [hr'_pos.ne']; ring
  -- 1. `hf_uhp`: differentiable on `{z | 0 < z.im}`
  have hf_uhp : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ f z := by
    intro z hz
    set U : Set ℂ := {w : ℂ | z.im / 2 < w.im ∧ ‖w‖ < ‖z‖ + 1}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt continuous_norm continuous_const)
    have hz_U : z ∈ U := ⟨by linarith, by linarith⟩
    have hU_cone : ∀ W ∈ V :: Vs, ∀ w ∈ U,
        InCone (-(Real.pi / 2)) (η * (z.im / 2)) (1 + (‖z‖ + 1) * M_V) (1 + w • W) := by
      intro W hW w hw
      refine ⟨le_trans (h1zW_norm W hW w) (by gcongr; exact hw.2.le), fun y => ?_⟩
      rw [alzer_strict_inner (hV W hW).1 w y]
      have hexp : Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * I) = -I := by
        rw [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat, neg_mul,
          Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
      rw [hexp]
      simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_im, zero_mul, one_mul, zero_sub, neg_neg, mul_zero, add_zero, zero_add]
      have h1 := ((hV W hW).2 y).1
      have h2 : z.im / 2 < w.im := hw.1
      have hny : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _
      have hWy0 : 0 ≤ form W y := by nlinarith
      have hw0 : 0 < w.im := by linarith
      nlinarith
    obtain ⟨_, _, _, G', _, _, _, _, hderiv⟩ :=
      hasDerivAt_iterMean_affine_open hU_open (by positivity : 0 < η * (z.im / 2))
        (by positivity : 0 < 1 + (‖z‖ + 1) * M_V) V Vs hU_cone
    exact (Lx.hasFDerivAt.comp_hasDerivAt z (hderiv z hz_U).1).differentiableAt
  -- 2. `hf_right`: differentiable on `{z | -(1 + 2 * ρ) < z.re}` and `deriv f 0 = Lx (arithmetic V Vs)`
  have hG_right_cone : ∀ (z : ℂ), -(1 + 2 * ρ) < z.re →
      ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧
        ∃ α M : ℝ, 0 < α ∧ 0 < M ∧ ∀ W ∈ V :: Vs, ∀ w ∈ U, InCone 0 α M (1 + w • W) := by
    intro z hz
    set U : Set ℂ := {w : ℂ | -(1 + 2 * ρ) < w.re ∧ ‖w‖ < ‖z‖ + 1}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt continuous_norm continuous_const)
    have hz_U : z ∈ U := ⟨hz, by linarith⟩
    refine ⟨U, hU_open, hz_U, (1 - r') / 2, 1 + (‖z‖ + 1) * M_V, by linarith, by positivity, ?_⟩
    intro W hW w hw
    refine ⟨le_trans (h1zW_norm W hW w) (by gcongr; exact hw.2.le), fun y => ?_⟩
    rw [alzer_strict_inner (hV W hW).1 w y]
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hWy := (hV W hW).2 y
    have hny : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _
    have hWy_nonneg : 0 ≤ form W y := by nlinarith
    by_cases hre0 : 0 ≤ w.re
    · have : 0 ≤ w.re * form W y := mul_nonneg hre0 hWy_nonneg
      nlinarith
    · push Not at hre0
      have hw1 : -(1 + 2 * ρ) < w.re := hw.1
      have hprod : -(1 + 2 * ρ) * (r' * ‖y‖ ^ 2) ≤ w.re * form W y := by
        have h1 : w.re * (r' * ‖y‖ ^ 2) ≤ w.re * form W y :=
          mul_le_mul_of_nonpos_left hWy.2 hre0.le
        have h2 : -(1 + 2 * ρ) * (r' * ‖y‖ ^ 2) ≤ w.re * (r' * ‖y‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hw1.le (by positivity)
        linarith
      have h12 : (1 + 2 * ρ) * r' = (1 + r') / 2 := h12rho
      nlinarith
  have hf_right : ∀ z : ℂ, -(1 + 2 * ρ) < z.re → DifferentiableAt ℂ f z := by
    intro z hz
    obtain ⟨U, hU_open, hz_U, α, M, hα, hM, hU_cone⟩ := hG_right_cone z hz
    obtain ⟨_, _, _, G', _, _, _, _, hderiv⟩ := hasDerivAt_iterMean_affine_open hU_open hα hM V Vs hU_cone
    exact (Lx.hasFDerivAt.comp_hasDerivAt z (hderiv z hz_U).1).differentiableAt
  have hf_deriv0 : deriv f 0 = Lx (arithmetic V Vs) := by
    obtain ⟨U, hU_open, h0_U, α, M, hα, hM, hU_cone⟩ := hG_right_cone 0 (by simp; linarith)
    have hG0 := hasDerivAt_iterMean_affine_at_zero hU_open h0_U hα hM V Vs hU_cone
    exact (Lx.hasFDerivAt.comp_hasDerivAt 0 hG0).deriv
  -- 3. `hf_im_nonneg`: for `0 < z.im`, `0 ≤ (f z).im`
  have hf_im_nonneg : ∀ z : ℂ, 0 < z.im → 0 ≤ (f z).im := by
    intro z hz
    have hcone : ∀ W ∈ V :: Vs, InCone (-(Real.pi / 2)) (η * z.im) (1 + ‖z‖ * M_V) (1 + z • W) := by
      intro W hW
      refine ⟨h1zW_norm W hW z, fun y => ?_⟩
      rw [alzer_strict_inner (hV W hW).1 z y]
      have hexp : Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * I) = -I := by
        rw [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat, neg_mul,
          Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
      rw [hexp]
      simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_im, zero_mul, one_mul, zero_sub, neg_neg, mul_zero, add_zero, zero_add]
      have h1 := ((hV W hW).2 y).1
      nlinarith
    obtain ⟨α', M', hα', hM', hGcone⟩ :=
      iterMean_inCone (by positivity : 0 < η * z.im) (by positivity : 0 < 1 + ‖z‖ * M_V)
        (1 + z • V) (Vs.map fun W => 1 + z • W) (by
          intro c hc
          simp only [List.mem_cons, List.mem_map] at hc
          rcases hc with rfl | ⟨W, hW, rfl⟩
          · exact hcone V (by simp)
          · exact hcone W (by simp [hW]))
    have h2 := hGcone.2 x
    have hexp : Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * I) = -I := by
      rw [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat, neg_mul,
        Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
    rw [hexp] at h2
    simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, neg_neg] at h2
    exact le_trans (by positivity) h2
  -- 4. `hf_real_im` and values at `±1`
  have hG_real_eq : ∀ t : ℝ, -(1 + ρ) ≤ t → t ≤ 1 + ρ →
      G (t : ℂ) = geometric (1 + t • V) (Vs.map fun W => 1 + t • W) ∧ IsSelfAdjoint (G (t : ℂ)) := by
    intro t ht1 ht2
    have hsa_cone : ∀ W ∈ V :: Vs,
        IsSelfAdjoint ((1 : H →L[ℂ] H) + (t : ℂ) • W) ∧
        InCone 0 ((1 - r') / 2) (1 + (1 + ρ) * M_V) ((1 : H →L[ℂ] H) + (t : ℂ) • W) := by
      intro W hW
      constructor
      · have hsmul : ((t : ℂ) • W) = (t : ℝ) • W := rfl
        rw [hsmul]
        exact IsSelfAdjoint.add (IsSelfAdjoint.one _) (isSelfAdjoint_smul_real t (hV W hW).1)
      · have htn : ‖(t : ℂ)‖ ≤ 1 + ρ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ⟨ht1, ht2⟩
        refine ⟨le_trans (h1zW_norm W hW (t : ℂ)) (by gcongr), fun y => ?_⟩
        rw [alzer_strict_inner (hV W hW).1 (t : ℂ) y]
        simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
          Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        have hWy := (hV W hW).2 y
        have hny : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _
        have hWy_nonneg : 0 ≤ form W y := by nlinarith
        by_cases ht0 : 0 ≤ t
        · have : 0 ≤ t * form W y := mul_nonneg ht0 hWy_nonneg
          nlinarith
        · push Not at ht0
          have hprod : -(1 + 2 * ρ) * (r' * ‖y‖ ^ 2) ≤ t * form W y := by
            have h1 : t * (r' * ‖y‖ ^ 2) ≤ t * form W y :=
              mul_le_mul_of_nonpos_left hWy.2 ht0.le
            have h2 : -(1 + 2 * ρ) * (r' * ‖y‖ ^ 2) ≤ t * (r' * ‖y‖ ^ 2) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            linarith
          have h12 : (1 + 2 * ρ) * r' = (1 + r') / 2 := h12rho
          nlinarith
    have heq := iterMean_eq_geometric (by linarith : 0 < (1 - r') / 2)
      (by positivity : 0 < 1 + (1 + ρ) * M_V)
      (1 + (t : ℂ) • V) (Vs.map fun W => 1 + (t : ℂ) • W) (by
        intro d hd
        simp only [List.mem_cons, List.mem_map] at hd
        rcases hd with rfl | ⟨W, hW, rfl⟩
        · exact hsa_cone V (by simp)
        · exact hsa_cone W (by simp [hW]))
    have hsm : ∀ (T : H →L[ℂ] H), (t : ℂ) • T = t • T := fun _ => rfl
    simpa only [G, hsm] using heq
  have hf_real_im : ∀ t : ℝ, -(1 + ρ) ≤ t → t ≤ 1 + ρ → (f (t : ℂ)).im = 0 := by
    intro t ht1 ht2
    have hsa := (hG_real_eq t ht1 ht2).2
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa
    have hxx : ⟪G (t : ℂ) x, x⟫_ℂ = ⟪x, G (t : ℂ) x⟫_ℂ := hsym x x
    change (⟪x, G (t : ℂ) x⟫_ℂ).im = 0
    exact Complex.conj_eq_iff_im.mp (by rw [inner_conj_symm, hxx])
  -- 5. Linear growth via `alzer_strict_growth`
  obtain ⟨C, hC_pos, hf_growth⟩ := alzer_strict_growth hη hr' hηr' V Vs hV x
  -- 6. Apply `pick_alzer_ineq` to `f`
  have hineq := pick_alzer_ineq hρ hC_pos hf_uhp hf_right hf_im_nonneg hf_real_im hf_growth
  have hform_eq : ∀ T : H →L[ℂ] H, (Lx T).re = form T x := fun T => by
    change (⟪x, T x⟫_ℂ).re = (⟪T x, x⟫_ℂ).re
    rw [← inner_conj_symm, Complex.conj_re]
  rw [hf_deriv0, hform_eq] at hineq
  have h1_eq : (f 1).re = form (geometric (1 + V) (Vs.map fun W => 1 + W)) x := by
    have h := (hG_real_eq 1 (by linarith) (by linarith)).1
    simp only [Complex.ofReal_one, one_smul] at h
    change (Lx (G 1)).re = _
    rw [h, hform_eq]
  have hm1_eq : (f (-1)).re = form (geometric (1 - V) (Vs.map fun W => 1 - W)) x := by
    have h := (hG_real_eq (-1) (by linarith) (by linarith)).1
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul] at h
    have hsub : ∀ T : H →L[ℂ] H, (1 : H →L[ℂ] H) + -T = 1 - T := fun T => (sub_eq_add_neg 1 T).symm
    simp only [hsub] at h
    change (Lx (G (-1))).re = _
    rw [h, hform_eq]
  rw [h1_eq, hm1_eq] at hineq
  exact hineq

/-- Holomorphicity of shifted iterated Kubo-Ando mean `z ↦ iterMean (A + z • 1) (As.map (· + z • 1))`. -/
private lemma hasDerivAt_iterMean_shift_open {α M : ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hα : 0 < α) (hM : 0 < M) :
    ∀ (A : H →L[ℂ] H) (As : List (H →L[ℂ] H)),
      (∀ C ∈ A :: As, ∀ z ∈ U, InCone 0 α M (C + z • (1 : H →L[ℂ] H))) →
      ∃ (α' M' D' : ℝ) (G' : ℂ → (H →L[ℂ] H)),
        0 < α' ∧ 0 < M' ∧ 0 ≤ D' ∧
        (∀ z ∈ U, InCone 0 α' M' (iterMean (A + z • 1) (As.map fun C => C + z • 1))) ∧
        (∀ z ∈ U, HasDerivAt (fun w : ℂ => iterMean (A + w • 1) (As.map fun C => C + w • 1)) (G' z) z ∧
          ‖G' z‖ ≤ D') := by
  intro A As
  induction As generalizing A with
  | nil =>
    intro hcone
    refine ⟨α, M, 1, fun _ => (1 : H →L[ℂ] H), hα, hM, zero_le_one,
      fun z hz => hcone A (by simp) z hz, fun z _ => ?_⟩
    refine ⟨?_, opNorm_one_le⟩
    have h1 : HasDerivAt (fun w : ℂ => A + w • (1 : H →L[ℂ] H)) ((1 : ℂ) • (1 : H →L[ℂ] H)) z :=
      ((hasDerivAt_id z).smul_const (1 : H →L[ℂ] H)).const_add A
    simpa [iterMean, one_smul] using h1
  | cons B Bs ih =>
    intro hcone
    obtain ⟨α₁, M₁, D₁, G₁', hα₁, hM₁, hD₁, hcone₁, hderiv₁⟩ :=
      ih B (fun C hC z hz => hcone C (by simp [hC]) z hz)
    let α₂ := min α α₁
    let M₂ := max M M₁
    let D₂ := max 1 D₁
    have hα₂ : 0 < α₂ := lt_min hα hα₁
    have hM₂ : 0 < M₂ := lt_of_lt_of_le hM (le_max_left _ _)
    have hD₂ : 0 ≤ D₂ := le_trans zero_le_one (le_max_left _ _)
    let p := (headWeight Bs.length : ℝ)
    have hp0 : 0 < p := headWeight_pos Bs.length
    have hp1 : p < 1 := headWeight_lt_one Bs.length
    have hsin_pos : 0 < Real.sin (Real.pi * p) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    let X : ℂ → (H →L[ℂ] H) := fun w => A + w • 1
    let G : ℂ → (H →L[ℂ] H) := fun w => iterMean (B + w • 1) (Bs.map fun C => C + w • 1)
    let G' : ℂ → (H →L[ℂ] H) := fun z =>
      ((Real.sin (Real.pi * p) / Real.pi : ℝ) : ℂ) •
        ∫ s in Ioi (0 : ℝ), ((s ^ (p - 1) : ℝ) : ℂ) •
          (parSum s (X z) (G z) *
            (Ring.inverse (G z) * G₁' z * Ring.inverse (G z) +
             (s : ℂ) • (Ring.inverse (X z) * (1 : H →L[ℂ] H) * Ring.inverse (X z))) *
            parSum s (X z) (G z))
    have hX_c : ∀ z ∈ U, InCone 0 α₂ M₂ (X z) := fun z hz =>
      inCone_mono (min_le_left _ _) (le_max_left _ _) (hcone A (by simp) z hz)
    have hG_c : ∀ z ∈ U, InCone 0 α₂ M₂ (G z) := fun z hz =>
      inCone_mono (min_le_right _ _) (le_max_right _ _) (hcone₁ z hz)
    have hX_d : ∀ z ∈ U, HasDerivAt X (1 : H →L[ℂ] H) z := fun z _ => by
      simpa [X, one_smul] using ((hasDerivAt_id z).smul_const (1 : H →L[ℂ] H)).const_add A
    have hX_bd : ∀ z ∈ U, ‖(1 : H →L[ℂ] H)‖ ≤ D₂ := fun _ _ => le_trans opNorm_one_le (le_max_left _ _)
    have hG_d : ∀ z ∈ U, HasDerivAt G (G₁' z) z := fun z hz => (hderiv₁ z hz).1
    have hG_bd : ∀ z ∈ U, ‖G₁' z‖ ≤ D₂ := fun z hz => le_trans (hderiv₁ z hz).2 (le_max_right _ _)
    refine ⟨α₂ ^ 3 / M₂ ^ 2, M₂ ^ 2 / α₂, M₂ ^ 4 * D₂ / α₂ ^ 4, G',
      by positivity, by positivity, by positivity, ?_, ?_⟩
    · intro z hz
      simpa only [List.map_cons, List.length_map, iterMean] using
        kuboMean_inCone hp0 hp1 hα₂ hM₂ (hX_c z hz) (hG_c z hz)
    · intro z hz
      refine ⟨?_, ?_⟩
      · simpa only [List.map_cons, List.length_map, iterMean] using
          hasDerivAt_kuboMean hp0 hp1 hα₂ hM₂ hD₂ (hU.mem_nhds hz) hX_c hG_c hX_d hG_d hX_bd hG_bd
      · have hc_pos : 0 < Real.sin (Real.pi * p) / Real.pi := by positivity
        unfold G'
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
        have hint_sc := integrableOn_Ioi_rpow_div_one_add hp0 hp1
        have hval := integral_Ioi_rpow_div_one_add hp0 hp1
        have hbd_pt : ∀ s ∈ Ioi (0 : ℝ),
            ‖((s ^ (p - 1) : ℝ) : ℂ) •
              (parSum s (X z) (G z) *
                (Ring.inverse (G z) * G₁' z * Ring.inverse (G z) +
                 (s : ℂ) • (Ring.inverse (X z) * (1 : H →L[ℂ] H) * Ring.inverse (X z))) *
                parSum s (X z) (G z))‖ ≤
              (M₂ ^ 4 * D₂ / α₂ ^ 4) * (s ^ (p - 1) / (1 + s)) := by
          intro s hs
          have hs0 : 0 < s := mem_Ioi.mp hs
          have h1s : 0 < 1 + s := by linarith
          have hps_n := (parSum_inCone hα₂ hM₂ hs0 (hX_c z hz) (hG_c z hz)).1
          have hXi_n := (isUnit_of_inCone hα₂ (hX_c z hz)).2
          have hGi_n := (isUnit_of_inCone hα₂ (hG_c z hz)).2
          have htermG : ‖Ring.inverse (G z) * G₁' z * Ring.inverse (G z)‖ ≤ D₂ / α₂ ^ 2 := by
            calc _ ≤ ‖Ring.inverse (G z)‖ * ‖G₁' z‖ * ‖Ring.inverse (G z)‖ :=
                  le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
              _ ≤ α₂⁻¹ * D₂ * α₂⁻¹ :=
                  mul_le_mul (mul_le_mul hGi_n (hG_bd z hz) (norm_nonneg _) (inv_nonneg.mpr hα₂.le))
                    hGi_n (norm_nonneg _) (by positivity)
              _ = D₂ / α₂ ^ 2 := by ring
          have htermX : ‖(s : ℂ) • (Ring.inverse (X z) * (1 : H →L[ℂ] H) * Ring.inverse (X z))‖ ≤
              s * (D₂ / α₂ ^ 2) := by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
            refine mul_le_mul_of_nonneg_left ?_ hs0.le
            calc _ ≤ ‖Ring.inverse (X z)‖ * ‖(1 : H →L[ℂ] H)‖ * ‖Ring.inverse (X z)‖ :=
                  le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
              _ ≤ α₂⁻¹ * D₂ * α₂⁻¹ :=
                  mul_le_mul (mul_le_mul hXi_n (hX_bd z hz) (norm_nonneg _) (inv_nonneg.mpr hα₂.le))
                    hXi_n (norm_nonneg _) (by positivity)
              _ = D₂ / α₂ ^ 2 := by ring
          have hmid_n : ‖Ring.inverse (G z) * G₁' z * Ring.inverse (G z) +
              (s : ℂ) • (Ring.inverse (X z) * (1 : H →L[ℂ] H) * Ring.inverse (X z))‖ ≤
              (1 + s) * (D₂ / α₂ ^ 2) := by
            calc _ ≤ _ + _ := norm_add_le _ _
              _ ≤ D₂ / α₂ ^ 2 + s * (D₂ / α₂ ^ 2) := add_le_add htermG htermX
              _ = (1 + s) * (D₂ / α₂ ^ 2) := by ring
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
          let M_mid : H →L[ℂ] H := Ring.inverse (G z) * G₁' z * Ring.inverse (G z) +
              (s : ℂ) • (Ring.inverse (X z) * (1 : H →L[ℂ] H) * Ring.inverse (X z))
          have hprod : ‖parSum s (X z) (G z) * M_mid * parSum s (X z) (G z)‖ ≤ (M₂ ^ 4 * D₂ / α₂ ^ 4) / (1 + s) := by
            calc _ ≤ ‖parSum s (X z) (G z)‖ * ‖M_mid‖ * ‖parSum s (X z) (G z)‖ :=
                  le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
              _ ≤ (M₂ ^ 2 / (α₂ * (1 + s))) * ((1 + s) * (D₂ / α₂ ^ 2)) * (M₂ ^ 2 / (α₂ * (1 + s))) :=
                  mul_le_mul (mul_le_mul hps_n hmid_n (norm_nonneg _) (by positivity))
                    hps_n (norm_nonneg _) (by positivity)
              _ = (M₂ ^ 4 * D₂ / α₂ ^ 4) / (1 + s) := by field_simp [hα₂.ne', h1s.ne']
          calc s ^ (p - 1) * ‖parSum s (X z) (G z) * M_mid * parSum s (X z) (G z)‖
              ≤ s ^ (p - 1) * ((M₂ ^ 4 * D₂ / α₂ ^ 4) / (1 + s)) :=
                  mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hs0.le _)
            _ = (M₂ ^ 4 * D₂ / α₂ ^ 4) * (s ^ (p - 1) / (1 + s)) := by ring
        have hint_integrand : IntegrableOn (fun s : ℝ => ((s ^ (p - 1) : ℝ) : ℂ) •
            (parSum s (X z) (G z) *
              (Ring.inverse (G z) * G₁' z * Ring.inverse (G z) +
               (s : ℂ) • (Ring.inverse (X z) * (1 : H →L[ℂ] H) * Ring.inverse (X z))) *
              parSum s (X z) (G z))) (Ioi 0) := by
          refine (hint_sc.const_mul (M₂ ^ 4 * D₂ / α₂ ^ 4)).mono' ?_ ?_
          · have hps := parSum_continuousOn_Ioi hα₂ hM₂ (hX_c z hz) (hG_c z hz)
            have hrp : ContinuousOn (fun s : ℝ => ((s ^ (p - 1) : ℝ) : ℂ)) (Ioi 0) :=
              Complex.continuous_ofReal.continuousOn.comp
                (continuousOn_id.rpow_const fun s hs => Or.inl (mem_Ioi.mp hs).ne') (mapsTo_univ _ _)
            have hmid : ContinuousOn (fun s : ℝ =>
                Ring.inverse (G z) * G₁' z * Ring.inverse (G z) +
                (s : ℂ) • (Ring.inverse (X z) * (1 : H →L[ℂ] H) * Ring.inverse (X z))) (Ioi 0) :=
              continuousOn_const.add
                ((Complex.continuous_ofReal.continuousOn).smul continuousOn_const)
            exact (hrp.smul ((hps.mul hmid).mul hps)).aestronglyMeasurable measurableSet_Ioi
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
            exact hbd_pt s hs
        have hnorm_le : ‖∫ s in Ioi (0 : ℝ), ((s ^ (p - 1) : ℝ) : ℂ) •
            (parSum s (X z) (G z) *
              (Ring.inverse (G z) * G₁' z * Ring.inverse (G z) +
               (s : ℂ) • (Ring.inverse (X z) * (1 : H →L[ℂ] H) * Ring.inverse (X z))) *
              parSum s (X z) (G z))‖ ≤
            (M₂ ^ 4 * D₂ / α₂ ^ 4) * (Real.pi / Real.sin (Real.pi * p)) := by
          calc _ ≤ ∫ s in Ioi (0 : ℝ), ‖((s ^ (p - 1) : ℝ) : ℂ) • _‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ s in Ioi (0 : ℝ), (M₂ ^ 4 * D₂ / α₂ ^ 4) * (s ^ (p - 1) / (1 + s)) :=
                MeasureTheory.setIntegral_mono_on hint_integrand.norm (hint_sc.const_mul _)
                  measurableSet_Ioi hbd_pt
            _ = (M₂ ^ 4 * D₂ / α₂ ^ 4) * (Real.pi / Real.sin (Real.pi * p)) := by
                rw [MeasureTheory.integral_const_mul, hval]
        calc (Real.sin (Real.pi * p) / Real.pi) * ‖∫ s in Ioi (0 : ℝ), _‖
            ≤ (Real.sin (Real.pi * p) / Real.pi) *
                ((M₂ ^ 4 * D₂ / α₂ ^ 4) * (Real.pi / Real.sin (Real.pi * p))) :=
                mul_le_mul_of_nonneg_left hnorm_le hc_pos.le
          _ = M₂ ^ 4 * D₂ / α₂ ^ 4 := by field_simp [Real.pi_pos.ne', hsin_pos.ne']

/-- Continuity at `η = 0` of `η ↦ geometric (A + η • 1) (As.map (· + η • 1))`
for strictly positive self-adjoint operators, proved directly via holomorphic `iterMean`! -/
private lemma continuousAt_geometric_add_const {α M : ℝ} (hα : 0 < α) (hM : 0 < M)
    (A : H →L[ℂ] H) (As : List (H →L[ℂ] H))
    (hA : ∀ C ∈ A :: As, IsSelfAdjoint C ∧ InCone 0 α M C) :
    ContinuousAt (fun η : ℝ => geometric (A + η • (1 : H →L[ℂ] H))
      (As.map fun C => C + η • (1 : H →L[ℂ] H))) 0 := by
  set δ : ℝ := min (α / 2) 1
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  set U : Set ℂ := Metric.ball (0 : ℂ) δ
  have hU_open : IsOpen U := Metric.isOpen_ball
  have h0U : (0 : ℂ) ∈ U := Metric.mem_ball_self hδ
  have hU_cone : ∀ C ∈ A :: As, ∀ z ∈ U, InCone 0 (α / 2) (M + 1) (C + z • (1 : H →L[ℂ] H)) := by
    intro C hC z hz
    have hzn : ‖z‖ < δ := by simpa [U, Metric.mem_ball] using hz
    have hzn1 : ‖z‖ ≤ 1 := le_trans hzn.le (min_le_right _ _)
    have hzre : -(α / 2) ≤ z.re := by
      have habs : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
      have : |z.re| ≤ α / 2 := le_trans habs (le_trans hzn.le (min_le_left _ _))
      linarith [(abs_le.mp this).1]
    refine ⟨?_, fun y => ?_⟩
    · calc ‖C + z • (1 : H →L[ℂ] H)‖ ≤ ‖C‖ + ‖z • (1 : H →L[ℂ] H)‖ := norm_add_le _ _
        _ ≤ M + ‖z‖ * 1 := by
            rw [norm_smul]
            exact add_le_add (hA C hC).2.1 (mul_le_mul_of_nonneg_left opNorm_one_le (norm_nonneg z))
        _ ≤ M + 1 := by linarith
    · simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
        ContinuousLinearMap.coe_add', Pi.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
        ContinuousLinearMap.one_apply, inner_add_right, inner_smul_right,
        inner_self_eq_complex_norm_sq, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      have hCy := (hA C hC).2.2 y
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at hCy
      have hny : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _
      nlinarith
  obtain ⟨_, _, _, G', _, _, _, _, hderiv⟩ :=
    hasDerivAt_iterMean_shift_open hU_open (by positivity : 0 < α / 2) (by positivity : 0 < M + 1) A As hU_cone
  have hcont_c : ContinuousAt (fun z : ℂ => iterMean (A + z • 1) (As.map fun C => C + z • 1)) 0 :=
    (hderiv 0 h0U).1.continuousAt
  have hcont_r : ContinuousAt (fun η : ℝ =>
      iterMean (A + (η : ℂ) • 1) (As.map fun C => C + (η : ℂ) • 1)) 0 :=
    ContinuousAt.comp (f := (Complex.ofReal : ℝ → ℂ)) hcont_c Complex.continuous_ofReal.continuousAt
  refine hcont_r.congr ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with η hη
  have hηU : (η : ℂ) ∈ U := by
    simp only [U, Metric.mem_ball, dist_zero_right, Complex.norm_real]
    simpa [Metric.mem_ball, dist_zero_right] using hη
  have heq := (iterMean_eq_geometric (by positivity : 0 < α / 2) (by positivity : 0 < M + 1)
    (A + (η : ℂ) • 1) (As.map fun C => C + (η : ℂ) • 1) (by
      intro d hd
      simp only [List.mem_cons, List.mem_map] at hd
      rcases hd with rfl | ⟨C, hC, rfl⟩
      · exact ⟨(hA A (by simp)).1.add (isSelfAdjoint_smul_real η (IsSelfAdjoint.one _)),
          hU_cone A (by simp) (η : ℂ) hηU⟩
      · exact ⟨(hA C (by simp [hC])).1.add (isSelfAdjoint_smul_real η (IsSelfAdjoint.one _)),
          hU_cone C (by simp [hC]) (η : ℂ) hηU⟩)).1
  exact heq

private lemma arithmetic_add_const (c : ℝ) :
    ∀ (U : H →L[ℂ] H) (Us : List (H →L[ℂ] H)),
      arithmetic (U + c • (1 : H →L[ℂ] H)) (Us.map fun W => W + c • (1 : H →L[ℂ] H)) =
        arithmetic U Us + c • (1 : H →L[ℂ] H) := by
  intro U Us
  induction Us generalizing U with
  | nil => rfl
  | cons W Ws ih =>
    simp only [List.map_cons, List.length_map, arithmetic, ih W, smul_add]
    have hsum : ((headWeight Ws.length : ℝ) • (c • (1 : H →L[ℂ] H))) +
        ((1 - (headWeight Ws.length : ℝ)) • (c • (1 : H →L[ℂ] H))) = c • (1 : H →L[ℂ] H) := by
      rw [← add_smul, add_sub_cancel, one_smul]
    calc (headWeight Ws.length : ℝ) • U + (headWeight Ws.length : ℝ) • (c • 1) +
          ((1 - (headWeight Ws.length : ℝ)) • arithmetic W Ws +
            (1 - (headWeight Ws.length : ℝ)) • (c • 1))
        = (headWeight Ws.length : ℝ) • U + (1 - (headWeight Ws.length : ℝ)) • arithmetic W Ws +
          ((headWeight Ws.length : ℝ) • (c • 1) + (1 - (headWeight Ws.length : ℝ)) • (c • 1)) := by abel
      _ = (headWeight Ws.length : ℝ) • U + (1 - (headWeight Ws.length : ℝ)) • arithmetic W Ws +
          c • 1 := by rw [hsum]

private lemma arithmetic_sub_one_sub :
    ∀ (a : H →L[ℂ] H) (as : List (H →L[ℂ] H)),
      arithmetic (1 - a) (as.map fun b => 1 - b) - arithmetic a as =
        arithmetic (1 - (2 : ℝ) • a) (as.map fun b => 1 - (2 : ℝ) • b) := by
  intro a as
  induction as generalizing a with
  | nil =>
    simp only [List.map_nil, arithmetic, two_smul]; abel
  | cons b bs ih =>
    simp only [List.map_cons, List.length_map, arithmetic, ← ih b, smul_sub]
    rw [two_smul, smul_add]
    abel

private lemma arithmetic_smul (c : ℝ) :
    ∀ (a : H →L[ℂ] H) (as : List (H →L[ℂ] H)),
      arithmetic (c • a) (as.map fun b => c • b) = c • arithmetic a as := by
  intro a as
  induction as generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.length_map, arithmetic, ih b, smul_add]
    rw [smul_comm c (headWeight bs.length : ℝ), smul_comm c (1 - (headWeight bs.length : ℝ))]

private lemma geometric_smul_pos {c α M : ℝ} (hc : 0 < c) (hα : 0 < α) (hM : 0 < M) :
    ∀ (a : H →L[ℂ] H) (as : List (H →L[ℂ] H)),
      (∀ d ∈ a :: as, IsSelfAdjoint d ∧ InCone 0 α M d) →
      geometric (c • a) (as.map fun d => c • d) = c • geometric a as := by
  intro a as h
  have h1 := (iterMean_eq_geometric hα hM a as h).1
  have hsc_cone : ∀ d ∈ (c • a) :: (as.map fun d => c • d), IsSelfAdjoint d ∧ InCone 0 (c * α) (c * M) d := by
    intro d hd
    simp only [List.mem_cons, List.mem_map] at hd
    rcases hd with rfl | ⟨e, he, rfl⟩
    · exact ⟨isSelfAdjoint_smul_real c (h a (by simp)).1, smul_pos_inCone hc (h a (by simp)).2⟩
    · exact ⟨isSelfAdjoint_smul_real c (h e (by simp [he])).1, smul_pos_inCone hc (h e (by simp [he])).2⟩
  have h2 := (iterMean_eq_geometric (by positivity : 0 < c * α) (by positivity : 0 < c * M)
    (c • a) (as.map fun d => c • d) hsc_cone).1
  have h3 := iterMean_smul_pos hc hα hM a as (fun d hd => (h d hd).2)
  change geometric ((c : ℂ) • a) (as.map fun d => (c : ℂ) • d) = (c : ℂ) • geometric a as
  rw [← h1, ← h3]
  exact h2.symm

/-- Non-strict version (letting `η → 0⁺` via continuity of `geometric`). -/
private theorem alzer_nonneg_bound {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (U : H →L[ℂ] H) (Us : List (H →L[ℂ] H))
    (hU : ∀ W ∈ U :: Us, IsSelfAdjoint W ∧ ∀ y : H, 0 ≤ form W y ∧ form W y ≤ r * ‖y‖ ^ 2)
    (x : H) :
    2 * form (arithmetic U Us) x ≤
      form (geometric (1 + U) (Us.map fun W => 1 + W)) x -
        form (geometric (1 - U) (Us.map fun W => 1 - W)) x := by
  let M_U : ℝ := (U :: Us).foldr (fun W acc => max ‖W‖ acc) 1
  have hMU_pos : 0 < M_U := lt_of_lt_of_le zero_lt_one (foldr_max_ge_one (U :: Us))
  have hW_cone_plus : ∀ W ∈ U :: Us, InCone 0 1 (1 + M_U) (1 + W) := by
    intro W hW
    refine ⟨le_trans (norm_add_le _ _) (add_le_add opNorm_one_le (le_foldr_max hW)), fun y => ?_⟩
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
      ContinuousLinearMap.coe_add', Pi.add_apply, ContinuousLinearMap.one_apply,
      inner_add_right, inner_self_eq_complex_norm_sq, Complex.add_re, Complex.ofReal_re]
    have h1 : (⟪y, W y⟫_ℂ).re = form W y := by
      rw [← inner_conj_symm, Complex.conj_re]; rfl
    rw [h1]
    linarith [((hU W hW).2 y).1]
  have hW_cone_minus : ∀ W ∈ U :: Us, InCone 0 (1 - r) (1 + M_U) (1 - W) := by
    intro W hW
    refine ⟨le_trans (norm_sub_le _ _) (add_le_add opNorm_one_le (le_foldr_max hW)), fun y => ?_⟩
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
      ContinuousLinearMap.coe_sub', Pi.sub_apply, ContinuousLinearMap.one_apply,
      inner_sub_right, inner_self_eq_complex_norm_sq, Complex.sub_re, Complex.ofReal_re]
    have h1 : (⟪y, W y⟫_ℂ).re = form W y := by
      rw [← inner_conj_symm, Complex.conj_re]; rfl
    rw [h1]
    linarith [((hU W hW).2 y).2]
  -- Continuity at `η = 0` via `continuousAt_geometric_add_const`!
  have hcont_plus : ContinuousAt (fun η : ℝ =>
      geometric ((1 : H →L[ℂ] H) + (U + η • (1 : H →L[ℂ] H)))
        (Us.map fun W => (1 : H →L[ℂ] H) + (W + η • (1 : H →L[ℂ] H)))) 0 := by
    have h := continuousAt_geometric_add_const zero_lt_one (by positivity : 0 < 1 + M_U)
      (1 + U) (Us.map fun W => 1 + W) (by
        intro C hC
        simp only [List.mem_cons, List.mem_map] at hC
        rcases hC with rfl | ⟨W, hW, rfl⟩
        · exact ⟨IsSelfAdjoint.add (IsSelfAdjoint.one _) (hU U (by simp)).1, hW_cone_plus U (by simp)⟩
        · exact ⟨IsSelfAdjoint.add (IsSelfAdjoint.one _) (hU W (by simp [hW])).1, hW_cone_plus W (by simp [hW])⟩)
    refine h.congr (Filter.Eventually.of_forall fun η => ?_)
    have hadd : ∀ W : H →L[ℂ] H, (1 : H →L[ℂ] H) + W + η • 1 = 1 + (W + η • 1) := fun W => add_assoc _ _ _
    simp only [List.map_map, Function.comp_def, hadd]
  have hcont_minus : ContinuousAt (fun η : ℝ =>
      geometric ((1 : H →L[ℂ] H) - (U + η • (1 : H →L[ℂ] H)))
        (Us.map fun W => (1 : H →L[ℂ] H) - (W + η • (1 : H →L[ℂ] H)))) 0 := by
    have h := continuousAt_geometric_add_const (by linarith : 0 < 1 - r) (by positivity : 0 < 1 + M_U)
      (1 - U) (Us.map fun W => 1 - W) (by
        intro C hC
        simp only [List.mem_cons, List.mem_map] at hC
        rcases hC with rfl | ⟨W, hW, rfl⟩
        · exact ⟨IsSelfAdjoint.sub (IsSelfAdjoint.one _) (hU U (by simp)).1, hW_cone_minus U (by simp)⟩
        · exact ⟨IsSelfAdjoint.sub (IsSelfAdjoint.one _) (hU W (by simp [hW])).1, hW_cone_minus W (by simp [hW])⟩)
    have hneg : ContinuousAt (fun η : ℝ =>
        geometric ((1 - U) + (-η) • (1 : H →L[ℂ] H))
          ((Us.map fun W => 1 - W).map fun C => C + (-η) • (1 : H →L[ℂ] H))) 0 :=
      ContinuousAt.comp
        (g := fun η : ℝ => geometric ((1 - U) + η • (1 : H →L[ℂ] H))
          ((Us.map fun W => 1 - W).map fun C => C + η • (1 : H →L[ℂ] H)))
        (f := fun η : ℝ => -η) (by rw [neg_zero]; exact h) continuous_neg.continuousAt
    refine hneg.congr (Filter.Eventually.of_forall fun η => ?_)
    have hsub : ∀ W : H →L[ℂ] H, (1 : H →L[ℂ] H) - W + (-η) • 1 = 1 - (W + η • 1) := fun W => by
      rw [neg_smul]; abel
    simp only [List.map_map, Function.comp_def, hsub]
  have hform_cont : Continuous (fun T : H →L[ℂ] H => form T x) := by
    unfold form
    exact Complex.continuous_re.comp
      ((continuous_inner.comp ((ContinuousLinearMap.apply ℂ H x).continuous.prodMk continuous_const)))
  have hLHS_lim : Tendsto (fun η : ℝ =>
      2 * form (arithmetic (U + η • (1 : H →L[ℂ] H)) (Us.map fun W => W + η • (1 : H →L[ℂ] H))) x)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * form (arithmetic U Us) x)) := by
    have hc : ContinuousAt (fun η : ℝ => 2 * form (arithmetic U Us + η • (1 : H →L[ℂ] H)) x) 0 :=
      continuousAt_const.mul (hform_cont.continuousAt.comp (by fun_prop))
    have heq : (fun η : ℝ => 2 * form (arithmetic (U + η • (1 : H →L[ℂ] H))
        (Us.map fun W => W + η • (1 : H →L[ℂ] H))) x) =
        fun η => 2 * form (arithmetic U Us + η • (1 : H →L[ℂ] H)) x := by
      ext η; rw [arithmetic_add_const]
    rw [heq]
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hRHS_lim : Tendsto (fun η : ℝ =>
      form (geometric (1 + (U + η • (1 : H →L[ℂ] H)))
        (Us.map fun W => 1 + (W + η • (1 : H →L[ℂ] H)))) x -
      form (geometric (1 - (U + η • (1 : H →L[ℂ] H)))
        (Us.map fun W => 1 - (W + η • (1 : H →L[ℂ] H)))) x)
      (𝓝[>] (0 : ℝ))
      (𝓝 (form (geometric (1 + U) (Us.map fun W => 1 + W)) x -
        form (geometric (1 - U) (Us.map fun W => 1 - W)) x)) := by
    have hc1 := (ContinuousAt.comp (g := fun T => form T x) hform_cont.continuousAt hcont_plus).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hc2 := (ContinuousAt.comp (g := fun T => form T x) hform_cont.continuousAt hcont_minus).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [Function.comp_apply, zero_smul, add_zero] using hc1.sub hc2
  have hle_ev : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
      2 * form (arithmetic (U + η • (1 : H →L[ℂ] H)) (Us.map fun W => W + η • (1 : H →L[ℂ] H))) x ≤
      form (geometric (1 + (U + η • (1 : H →L[ℂ] H)))
        (Us.map fun W => 1 + (W + η • (1 : H →L[ℂ] H)))) x -
      form (geometric (1 - (U + η • (1 : H →L[ℂ] H)))
        (Us.map fun W => 1 - (W + η • (1 : H →L[ℂ] H)))) x := by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < (1 - r) / 2 by linarith)] with η hη
    have hstr := alzer_strict_bound hη.1 (by linarith [hη.2] : r + η < 1) (by linarith : η ≤ r + η)
      (U + η • 1) (Us.map fun W => W + η • 1) (by
        intro W hW
        simp only [List.mem_cons, List.mem_map] at hW
        rcases hW with rfl | ⟨T, hT, rfl⟩
        · refine ⟨(hU U (by simp)).1.add (isSelfAdjoint_smul_real η (IsSelfAdjoint.one _)), fun y => ?_⟩
          have h1 := (hU U (by simp)).2 y
          simp only [form, ContinuousLinearMap.coe_add', Pi.add_apply,
            ContinuousLinearMap.coe_smul', Pi.smul_apply, ContinuousLinearMap.one_apply,
            inner_add_left, inner_real_smul_left, inner_self_eq_complex_norm_sq,
            Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re] at h1 ⊢
          constructor <;> nlinarith
        · refine ⟨(hU T (by simp [hT])).1.add (isSelfAdjoint_smul_real η (IsSelfAdjoint.one _)), fun y => ?_⟩
          have h1 := (hU T (by simp [hT])).2 y
          simp only [form, ContinuousLinearMap.coe_add', Pi.add_apply,
            ContinuousLinearMap.coe_smul', Pi.smul_apply, ContinuousLinearMap.one_apply,
            inner_add_left, inner_real_smul_left, inner_self_eq_complex_norm_sq,
            Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re] at h1 ⊢
          constructor <;> nlinarith) x
    simpa only [List.map_map, Function.comp_def] using hstr
  exact le_of_tendsto_of_tendsto hLHS_lim hRHS_lim hle_ev

/-- Fixed-`ε > 0` regularized Alzer inequality. -/
private theorem alzer_eps (a b : H →L[ℂ] H) (as : List (H →L[ℂ] H))
    (hc : ∀ c ∈ a :: b :: as, positiveForm c ∧ c ≤ (1 / 2 : ℝ) • (1 : H →L[ℂ] H))
    (ε : ℝ) (hε : 0 < ε) (x : H) :
    form (arithmetic (1 - a) ((b :: as).map fun c => 1 - c)) x -
      form (arithmetic a (b :: as)) x ≤
    form (geometric ((1 - a) + ε • (1 : H →L[ℂ] H))
      (((b :: as).map fun c => 1 - c).map fun d => d + ε • (1 : H →L[ℂ] H))) x -
    form (geometric (a + ε • (1 : H →L[ℂ] H)) ((b :: as).map fun d => d + ε • (1 : H →L[ℂ] H))) x := by
  set lam : ℝ := 1 / 2 + ε
  have hlam : 0 < lam := by dsimp only [lam]; linarith
  set r : ℝ := 1 / (1 + 2 * ε)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let mkU : (H →L[ℂ] H) → (H →L[ℂ] H) := fun c => r • (1 - (2 : ℝ) • c)
  have hc_bounds : ∀ c ∈ a :: b :: as,
      IsSelfAdjoint (mkU c) ∧ ∀ y : H, 0 ≤ form (mkU c) y ∧ form (mkU c) y ≤ r * ‖y‖ ^ 2 := by
    intro c hcm
    have hpc := (hc c hcm).1
    have hle := (hc c hcm).2
    have h0le : 0 ≤ (1 / 2 : ℝ) • (1 : H →L[ℂ] H) - c := sub_nonneg.mpr hle
    have hpos := (ContinuousLinearMap.isPositive_iff _).mp
      ((ContinuousLinearMap.nonneg_iff_isPositive _).mp h0le)
    refine ⟨isSelfAdjoint_smul_real r (IsSelfAdjoint.sub (IsSelfAdjoint.one _) (isSelfAdjoint_smul_real 2 hpc.1)), fun y => ?_⟩
    have hcy_nonneg : 0 ≤ form c y := by
      by_cases hy : y = 0
      · subst hy; simp [form]
      · exact (hpc.2 y hy).le
    have hcy_le : form c y ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
      have h1 := hpos.2 y
      rw [Complex.le_def] at h1
      have hre := h1.1
      simp only [ContinuousLinearMap.coe_sub', Pi.sub_apply, ContinuousLinearMap.coe_smul',
        Pi.smul_apply, ContinuousLinearMap.one_apply, inner_sub_left, inner_real_smul_left,
        inner_self_eq_complex_norm_sq, Complex.sub_re, Complex.re_ofReal_mul,
        Complex.ofReal_re, Complex.zero_re] at hre
      change (⟪c y, y⟫_ℂ).re ≤ _
      linarith
    have hmkU_form : form (mkU c) y = r * (‖y‖ ^ 2 - 2 * form c y) := by
      simp only [mkU, form, ContinuousLinearMap.coe_smul', Pi.smul_apply,
        ContinuousLinearMap.coe_sub', Pi.sub_apply, ContinuousLinearMap.one_apply,
        inner_real_smul_left, inner_sub_left, inner_self_eq_complex_norm_sq,
        Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re]
    rw [hmkU_form]
    constructor
    · exact mul_nonneg hr0 (by linarith)
    · have : ‖y‖ ^ 2 - 2 * form c y ≤ ‖y‖ ^ 2 := by linarith
      exact mul_le_mul_of_nonneg_left this hr0
  have hmain := alzer_nonneg_bound hr0 hr1 (mkU a) ((b :: as).map mkU) (by
    intro W hW
    simp only [List.mem_cons, List.mem_map] at hW
    rcases hW with rfl | ⟨c, hc_mem, rfl⟩
    · exact hc_bounds a (by simp)
    · exact hc_bounds c (by simp [hc_mem])) x
  have hmul := mul_le_mul_of_nonneg_left hmain hlam.le
  have hlr : lam * r = 1 / 2 := by
    dsimp only [lam, r]; field_simp [(by linarith : (1 + 2 * ε : ℝ) ≠ 0)]
  have hlr2 : lam * (r * 2) = 1 := by linarith [hlr]
  have hsc_plus : ∀ c : H →L[ℂ] H, lam • ((1 : H →L[ℂ] H) + mkU c) = (1 - c) + ε • (1 : H →L[ℂ] H) := by
    intro c
    simp only [mkU, smul_add, smul_sub, smul_smul, hlr, hlr2, one_smul]
    have h1 : lam • (1 : H →L[ℂ] H) + (1 / 2 : ℝ) • (1 : H →L[ℂ] H) = (1 : H →L[ℂ] H) + ε • (1 : H →L[ℂ] H) := by
      rw [← add_smul, show lam + 1 / 2 = 1 + ε by dsimp only [lam]; ring, add_smul, one_smul]
    calc lam • (1 : H →L[ℂ] H) + ((1 / 2 : ℝ) • 1 - c)
        = (lam • (1 : H →L[ℂ] H) + (1 / 2 : ℝ) • 1) - c := by abel
      _ = (1 + ε • (1 : H →L[ℂ] H)) - c := by rw [h1]
      _ = (1 - c) + ε • (1 : H →L[ℂ] H) := by abel
  have hsc_minus : ∀ c : H →L[ℂ] H, lam • ((1 : H →L[ℂ] H) - mkU c) = c + ε • (1 : H →L[ℂ] H) := by
    intro c
    simp only [mkU, smul_sub, smul_smul, hlr, hlr2, one_smul]
    have h1 : lam • (1 : H →L[ℂ] H) - (1 / 2 : ℝ) • (1 : H →L[ℂ] H) = ε • (1 : H →L[ℂ] H) := by
      rw [← sub_smul, show lam - 1 / 2 = ε by dsimp only [lam]; ring]
    calc lam • (1 : H →L[ℂ] H) - ((1 / 2 : ℝ) • 1 - c)
        = c + (lam • (1 : H →L[ℂ] H) - (1 / 2 : ℝ) • 1) := by abel
      _ = c + ε • (1 : H →L[ℂ] H) := by rw [h1]
  let M_U : ℝ := ((mkU a) :: ((b :: as).map mkU)).foldr (fun W acc => max ‖W‖ acc) 1
  have hMU_pos : 0 < M_U := lt_of_lt_of_le zero_lt_one (foldr_max_ge_one _)
  have hW_norm : ∀ c ∈ a :: b :: as, ‖mkU c‖ ≤ M_U := by
    intro c hcm
    have hmem : mkU c ∈ (mkU a) :: ((b :: as).map mkU) := by
      simp only [List.mem_cons, List.mem_map] at hcm ⊢
      rcases hcm with rfl | hmem'
      · exact Or.inl rfl
      · exact Or.inr ⟨c, hmem', rfl⟩
    exact le_foldr_max hmem
  have hgeom_plus : lam • geometric (1 + mkU a) (((b :: as).map mkU).map fun W => 1 + W) =
      geometric ((1 - a) + ε • 1) (((b :: as).map fun c => 1 - c).map fun d => d + ε • 1) := by
    have h := geometric_smul_pos hlam zero_lt_one (by positivity : 0 < 1 + M_U)
      (1 + mkU a) (((b :: as).map mkU).map fun W => 1 + W) (by
        intro d hd
        simp only [List.mem_cons, List.mem_map] at hd
        rcases hd with rfl | ⟨_, ⟨c, hcm, rfl⟩, rfl⟩
        · refine ⟨IsSelfAdjoint.add (IsSelfAdjoint.one _) (hc_bounds a (by simp)).1,
            le_trans (norm_add_le _ _) (add_le_add opNorm_one_le (hW_norm a (by simp))),
            fun y => ?_⟩
          simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
            ContinuousLinearMap.coe_add', Pi.add_apply, ContinuousLinearMap.one_apply,
            inner_add_right, inner_self_eq_complex_norm_sq, Complex.add_re, Complex.ofReal_re]
          have h1 : (⟪y, mkU a y⟫_ℂ).re = form (mkU a) y := by
            rw [← inner_conj_symm, Complex.conj_re]; rfl
          rw [h1]; linarith [((hc_bounds a (by simp)).2 y).1]
        · refine ⟨IsSelfAdjoint.add (IsSelfAdjoint.one _) (hc_bounds c (by simp [hcm])).1,
            le_trans (norm_add_le _ _) (add_le_add opNorm_one_le (hW_norm c (by simp [hcm]))),
            fun y => ?_⟩
          simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
            ContinuousLinearMap.coe_add', Pi.add_apply, ContinuousLinearMap.one_apply,
            inner_add_right, inner_self_eq_complex_norm_sq, Complex.add_re, Complex.ofReal_re]
          have h1 : (⟪y, mkU c y⟫_ℂ).re = form (mkU c) y := by
            rw [← inner_conj_symm, Complex.conj_re]; rfl
          rw [h1]; linarith [((hc_bounds c (by simp [hcm])).2 y).1])
    rw [← h, hsc_plus a]
    congr 1
    simp only [List.map_map, Function.comp_def, hsc_plus]
  have hgeom_minus : lam • geometric (1 - mkU a) (((b :: as).map mkU).map fun W => 1 - W) =
      geometric (a + ε • 1) ((b :: as).map fun d => d + ε • 1) := by
    have h := geometric_smul_pos hlam (by linarith : 0 < 1 - r) (by positivity : 0 < 1 + M_U)
      (1 - mkU a) (((b :: as).map mkU).map fun W => 1 - W) (by
        intro d hd
        simp only [List.mem_cons, List.mem_map] at hd
        rcases hd with rfl | ⟨_, ⟨c, hcm, rfl⟩, rfl⟩
        · refine ⟨IsSelfAdjoint.sub (IsSelfAdjoint.one _) (hc_bounds a (by simp)).1,
            le_trans (norm_sub_le _ _) (add_le_add opNorm_one_le (hW_norm a (by simp))),
            fun y => ?_⟩
          simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
            ContinuousLinearMap.coe_sub', Pi.sub_apply, ContinuousLinearMap.one_apply,
            inner_sub_right, inner_self_eq_complex_norm_sq, Complex.sub_re, Complex.ofReal_re]
          have h1 : (⟪y, mkU a y⟫_ℂ).re = form (mkU a) y := by
            rw [← inner_conj_symm, Complex.conj_re]; rfl
          rw [h1]; linarith [((hc_bounds a (by simp)).2 y).2]
        · refine ⟨IsSelfAdjoint.sub (IsSelfAdjoint.one _) (hc_bounds c (by simp [hcm])).1,
            le_trans (norm_sub_le _ _) (add_le_add opNorm_one_le (hW_norm c (by simp [hcm]))),
            fun y => ?_⟩
          simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
            ContinuousLinearMap.coe_sub', Pi.sub_apply, ContinuousLinearMap.one_apply,
            inner_sub_right, inner_self_eq_complex_norm_sq, Complex.sub_re, Complex.ofReal_re]
          have h1 : (⟪y, mkU c y⟫_ℂ).re = form (mkU c) y := by
            rw [← inner_conj_symm, Complex.conj_re]; rfl
          rw [h1]; linarith [((hc_bounds c (by simp [hcm])).2 y).2])
    rw [← h, hsc_minus a]
    congr 1
    simp only [List.map_map, Function.comp_def, hsc_minus]
  have hform_smul : ∀ (s : ℝ) (T : H →L[ℂ] H), form (s • T) x = s * form T x := fun s T => by
    simp only [form, ContinuousLinearMap.coe_smul', Pi.smul_apply, inner_real_smul_left,
      Complex.re_ofReal_mul]
  have hform_sub : ∀ (T₁ T₂ : H →L[ℂ] H), form (T₁ - T₂) x = form T₁ x - form T₂ x := fun T₁ T₂ => by
    simp only [form, ContinuousLinearMap.coe_sub', Pi.sub_apply, inner_sub_left, Complex.sub_re]
  have hlhs_eq : lam * (2 * form (arithmetic (mkU a) ((b :: as).map mkU)) x) =
      form (arithmetic (1 - a) ((b :: as).map fun c => 1 - c)) x - form (arithmetic a (b :: as)) x := by
    have ha_smul : arithmetic (mkU a) ((b :: as).map mkU) =
        r • arithmetic (1 - (2 : ℝ) • a) ((b :: as).map fun c => 1 - (2 : ℝ) • c) := by
      have h := arithmetic_smul r (1 - (2 : ℝ) • a) ((b :: as).map fun c => 1 - (2 : ℝ) • c)
      simpa only [mkU, List.map_map, Function.comp_def] using h
    rw [ha_smul, hform_smul, ← arithmetic_sub_one_sub, hform_sub]
    have h2lr : lam * (2 * r) = 1 := by
      dsimp only [lam, r]; field_simp [(by linarith : (1 + 2 * ε : ℝ) ≠ 0)]
    calc lam * (2 * (r * (form (arithmetic (1 - a) ((b :: as).map fun c => 1 - c)) x -
            form (arithmetic a (b :: as)) x)))
        = (lam * (2 * r)) * (form (arithmetic (1 - a) ((b :: as).map fun c => 1 - c)) x -
            form (arithmetic a (b :: as)) x) := by ring
      _ = _ := by rw [h2lr, one_mul]
  have hrhs_eq : lam * (form (geometric (1 + mkU a) (((b :: as).map mkU).map fun W => 1 + W)) x -
      form (geometric (1 - mkU a) (((b :: as).map mkU).map fun W => 1 - W)) x) =
      form (geometric ((1 - a) + ε • (1 : H →L[ℂ] H))
        (((b :: as).map fun c => 1 - c).map fun d => d + ε • (1 : H →L[ℂ] H))) x -
      form (geometric (a + ε • (1 : H →L[ℂ] H))
        ((b :: as).map fun d => d + ε • (1 : H →L[ℂ] H))) x := by
    rw [mul_sub, ← hform_smul, ← hform_smul, hgeom_plus, hgeom_minus]
  rw [hlhs_eq, hrhs_eq] at hmul
  exact hmul

private lemma geometric_nonneg : ∀ (a : H →L[ℂ] H) (as : List (H →L[ℂ] H)),
    0 ≤ a → (∀ b ∈ as, 0 ≤ b) → 0 ≤ geometric a as := by
  intro a as ha has
  induction as generalizing a with
  | nil => exact ha
  | cons b bs _ =>
    simp only [geometric, step]
    exact conjSqrt_nonneg CFC.nnrpow_nonneg

private lemma form_nonneg_of_nonneg {T : H →L[ℂ] H} (hT : 0 ≤ T) (x : H) : 0 ≤ form T x := by
  have hpos := (ContinuousLinearMap.isPositive_iff T).mp
    ((ContinuousLinearMap.nonneg_iff_isPositive T).mp hT)
  have hle := hpos.2 x
  rw [Complex.le_def] at hle
  simpa [form] using hle.1

end OperatorCones

end OMA.P_arxiv_1806_10806

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_10806.main := by
  intro H _ _ _ a b as hc x
  open OMA.S_arxiv_1806_10806 OMA.P_arxiv_1806_10806 in
  have hnonneg_all : ∀ c ∈ a :: b :: as, 0 ≤ c := by
    intro c hcm
    have hpc := (hc c hcm).1
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hpc.1
    refine ⟨hsym, fun y => ?_⟩
    have hyy : ⟪c y, y⟫_ℂ = ⟪y, c y⟫_ℂ := hsym y y
    have him : (⟪c y, y⟫_ℂ).im = 0 :=
      Complex.conj_eq_iff_im.mp (by rw [inner_conj_symm, ← hyy])
    have hre : 0 ≤ (⟪c y, y⟫_ℂ).re := by
      by_cases hy : y = 0
      · subst hy; simp
      · exact (hpc.2 y hy).le
    rw [Complex.le_def]
    exact ⟨by simpa using hre, by simpa using him.symm⟩
  have hbdd : BddBelow (Set.range fun ε : {ε : ℝ // 0 < ε} =>
      form (geometric (a + (ε : ℝ) • 1) ((b :: as).map fun d => d + (ε : ℝ) • 1)) x) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨⟨ε, hε⟩, rfl⟩
    refine form_nonneg_of_nonneg (geometric_nonneg _ _ ?_ ?_) x
    · exact add_nonneg (hnonneg_all a (by simp)) (smul_nonneg hε.le zero_le_one)
    · intro d hd
      simp only [List.mem_map] at hd
      rcases hd with ⟨c, hcm, rfl⟩
      exact add_nonneg (hnonneg_all c (by simp [hcm])) (smul_nonneg hε.le zero_le_one)
  have hne : (Set.range fun ε : {ε : ℝ // 0 < ε} =>
      form (geometric ((1 - a) + (ε : ℝ) • 1)
        (((b :: as).map fun c => 1 - c).map fun d => d + (ε : ℝ) • 1)) x).Nonempty :=
    ⟨_, ⟨⟨1, zero_lt_one⟩, rfl⟩⟩
  have hinf_le : geometricForm a (b :: as) x +
      (form (arithmetic (1 - a) ((b :: as).map fun c => 1 - c)) x -
       form (arithmetic a (b :: as)) x) ≤
      geometricForm (1 - a) ((b :: as).map fun c => 1 - c) x := by
    unfold geometricForm
    refine le_csInf hne ?_
    rintro _ ⟨⟨ε, hε⟩, rfl⟩
    have hcs : sInf (Set.range fun δ : {δ : ℝ // 0 < δ} =>
        form (geometric (a + (δ : ℝ) • 1) ((b :: as).map fun d => d + (δ : ℝ) • 1)) x) ≤
        form (geometric (a + ε • 1) ((b :: as).map fun d => d + ε • 1)) x :=
      csInf_le hbdd ⟨⟨ε, hε⟩, rfl⟩
    have heps := alzer_eps a b as hc ε hε x
    linarith
  linarith

