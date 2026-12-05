import OMAReductions.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1_H1_R1_H1_R1

open scoped ContDiff

namespace Fold

noncomputable def f (z : ℂ) : ℂ := z^2 / ((Real.sqrt 2 : ℂ) * (‖z‖ : ℂ))

lemma smooth (z : ℂ) (hz : z ≠ 0) : ContDiffAt ℝ ∞ f z := by
  unfold f
  have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => z ^ 2) z := contDiffAt_id.pow 2
  have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => (Real.sqrt 2 : ℂ) * (‖z‖ : ℂ)) z := by
    refine contDiffAt_const.mul ?_
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_norm ℝ hz)
  refine h1.mul (h2.inv ?_)
  refine mul_ne_zero ?_ ?_
  · exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  · exact_mod_cast norm_ne_zero_iff.mpr hz

noncomputable def D (z h : ℂ) : ℂ :=
  (2 * z * h * (‖z‖ : ℂ) - z^2 * (((z.re * h.re + z.im * h.im) / ‖z‖ : ℝ) : ℂ))
    / ((Real.sqrt 2 : ℂ) * (‖z‖ : ℂ)^2)

lemma line (z h : ℂ) (hz : z ≠ 0) : HasDerivAt (fun t : ℝ => f (z + t * h)) (D z h) 0 := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
  have hl : HasDerivAt (fun t : ℝ => z + t * h) h 0 := by
    simpa using (hid.mul_const h).const_add z
  have hsq : HasDerivAt (fun t : ℝ => (z + t * h) ^ 2) (2 * z * h) 0 := by
    simpa using hl.fun_pow 2
  have hid' : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id 0
  have hre : HasDerivAt (fun t : ℝ => z.re + t * h.re) h.re 0 := by
    simpa using (hid'.mul_const h.re).const_add z.re
  have him : HasDerivAt (fun t : ℝ => z.im + t * h.im) h.im 0 := by
    simpa using (hid'.mul_const h.im).const_add z.im
  have hQ : HasDerivAt (fun t : ℝ => (z.re + t * h.re) ^ 2 + (z.im + t * h.im) ^ 2)
      (2 * (z.re * h.re + z.im * h.im)) 0 := by
    have := (hre.fun_pow 2).fun_add (him.fun_pow 2)
    refine this.congr_deriv ?_
    simp
    ring
  have hnorm : ∀ w : ℂ, ‖w‖ = Real.sqrt (w.re ^ 2 + w.im ^ 2) := by
    intro w
    rw [Complex.norm_def, Complex.normSq_apply]
    ring_nf
  have hQ0 : (z.re + (0 : ℝ) * h.re) ^ 2 + (z.im + (0 : ℝ) * h.im) ^ 2 ≠ 0 := by
    simp only [zero_mul, add_zero]
    intro e
    apply hn
    rw [hnorm, e, Real.sqrt_zero]
  have hN : HasDerivAt (fun t : ℝ => ‖z + t * h‖) ((z.re * h.re + z.im * h.im) / ‖z‖) 0 := by
    have h1 := hQ.sqrt hQ0
    have e : (fun t : ℝ => ‖z + t * h‖)
        = fun t : ℝ => Real.sqrt ((z.re + t * h.re) ^ 2 + (z.im + t * h.im) ^ 2) := by
      funext t
      rw [hnorm]
      simp
    rw [e]
    refine h1.congr_deriv ?_
    simp only [zero_mul, add_zero]
    rw [← hnorm z]
    field_simp
  have hNc : HasDerivAt (fun t : ℝ => (‖z + t * h‖ : ℂ))
      (((z.re * h.re + z.im * h.im) / ‖z‖ : ℝ) : ℂ) 0 := hN.ofReal_comp
  have hden := hNc.const_mul (Real.sqrt 2 : ℂ)
  have hd0 : (Real.sqrt 2 : ℂ) * (‖z + (0 : ℝ) * h‖ : ℂ) ≠ 0 := by
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    exact mul_ne_zero hs (by exact_mod_cast hn)
  have := hsq.fun_div hden hd0
  refine this.congr_deriv ?_
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  unfold D
  have hnc : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hn
  field_simp

lemma fderiv_eq (z h : ℂ) (hz : z ≠ 0) : fderiv ℝ f z h = D z h := by
  have hd : DifferentiableAt ℝ f z := (smooth z hz).differentiableAt (by simp)
  have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
  have hl : HasDerivAt (fun t : ℝ => z + t * h) h 0 := by
    simpa using (hid.mul_const h).const_add z
  have h0 : z + ((0 : ℝ) : ℂ) * h = z := by simp
  have hf : HasFDerivAt f (fderiv ℝ f z) (z + ((0 : ℝ) : ℂ) * h) := by
    rw [h0]
    exact hd.hasFDerivAt
  have := hf.comp_hasDerivAt (0 : ℝ) hl
  exact this.unique (line z h hz)

lemma area (z a b : ℂ) (hz : z ≠ 0) :
    (starRingEnd ℂ (D z a) * D z b).im = (starRingEnd ℂ a * b).im := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  set r := ‖z‖ with hr
  set s := Real.sqrt 2 with hsdef
  have key : ∀ h : ℂ, D z h = ((((s * r ^ 3)⁻¹ : ℝ)) : ℂ) *
      (2 * z * h * ((r ^ 2 : ℝ) : ℂ) - z ^ 2 * ((z.re * h.re + z.im * h.im : ℝ) : ℂ)) := by
    intro h
    unfold D
    rw [← hr, ← hsdef]
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hn
    have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs
    simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div]
    field_simp
  have expand : ∀ p q : ℂ, ∀ c : ℝ, (starRingEnd ℂ ((c : ℂ) * p) * ((c : ℂ) * q)).im
      = c ^ 2 * (p.re * q.im - p.im * q.re) := by
    intro p q c
    simp only [map_mul, Complex.conj_ofReal, Complex.mul_im, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [key a, key b, expand]
  have rhs : (starRingEnd ℂ a * b).im = a.re * b.im - a.im * b.re := by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [rhs]
  have main : ((2 * z * a * ((r ^ 2 : ℝ) : ℂ) - z ^ 2 * ((z.re * a.re + z.im * a.im : ℝ) : ℂ)).re *
        (2 * z * b * ((r ^ 2 : ℝ) : ℂ) - z ^ 2 * ((z.re * b.re + z.im * b.im : ℝ) : ℂ)).im -
      (2 * z * a * ((r ^ 2 : ℝ) : ℂ) - z ^ 2 * ((z.re * a.re + z.im * a.im : ℝ) : ℂ)).im *
        (2 * z * b * ((r ^ 2 : ℝ) : ℂ) - z ^ 2 * ((z.re * b.re + z.im * b.im : ℝ) : ℂ)).re)
      = 2 * r ^ 6 * (a.re * b.im - a.im * b.re) := by
    have e6 : r ^ 6 = (z.re ^ 2 + z.im ^ 2) ^ 3 := by
      rw [← hn2]
      ring
    rw [e6, hn2]
    simp only [pow_two z, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [main, inv_pow, mul_pow, hs2]
  field_simp

end Fold

theorem OMA.solution :
    OMA.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1_H1_R1_H1_R1.H2 := by
  intro z hz
  refine ⟨Fold.smooth z hz, fun a b => ?_⟩
  show (starRingEnd ℂ (fderiv ℝ Fold.f z a) * fderiv ℝ Fold.f z b).im = _
  rw [Fold.fderiv_eq z a hz, Fold.fderiv_eq z b hz]
  exact Fold.area z a b hz
