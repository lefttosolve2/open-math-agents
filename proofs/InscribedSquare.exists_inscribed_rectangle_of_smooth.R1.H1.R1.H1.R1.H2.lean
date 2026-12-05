import OMAReductions.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1_H1_R1_H1_R1
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.Basic

/-!
Proof of `InscribedSquare.exists_inscribed_rectangle_of_smooth.R1.H1.R1.H1.R1.H2`:
The radial angle-doubling map `f(z) = z^2 / (√2 * ‖z‖)` is `C^∞` on `ℂ \ {0}` and preserves the
standard symplectic area form `Im(conj(a) * b)`.
-/

namespace OMA.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1_H1_R1_H1_R1.ProofH2

open ContDiff

private lemma norm_eq_sqrt_re_im (w : ℂ) : ‖w‖ = Real.sqrt (w.re ^ 2 + w.im ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  ring_nf

private lemma re_im_sq_pos {z : ℂ} (hz : z ≠ 0) : 0 < z.re ^ 2 + z.im ^ 2 := by
  have h : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  rw [Complex.normSq_apply] at h
  linarith

private lemma fold_eq_smul (w : ℂ) :
    w ^ 2 / ((Real.sqrt 2 : ℂ) * (‖w‖ : ℂ)) = ((Real.sqrt 2 * ‖w‖)⁻¹ : ℝ) • w ^ 2 := by
  rw [Complex.real_smul, div_eq_inv_mul]
  push_cast
  ring

private lemma hasFDerivAt_norm_complex {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ => ‖w‖)
      ((1 / (2 * Real.sqrt (z.re ^ 2 + z.im ^ 2))) •
        ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM)) z := by
  have hre : HasFDerivAt (fun w : ℂ => w.re ^ 2) ((2 * z.re) • Complex.reCLM) z := by
    have h := (Complex.reCLM.hasFDerivAt (x := z)).pow 2
    simpa [pow_one, mul_comm] using h
  have him : HasFDerivAt (fun w : ℂ => w.im ^ 2) ((2 * z.im) • Complex.imCLM) z := by
    have h := (Complex.imCLM.hasFDerivAt (x := z)).pow 2
    simpa [pow_one, mul_comm] using h
  have hsum : HasFDerivAt (fun w : ℂ => w.re ^ 2 + w.im ^ 2)
      ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) z :=
    hre.add him
  have hsqrt := (Real.hasDerivAt_sqrt (re_im_sq_pos hz).ne').comp_hasFDerivAt z hsum
  have hfun : (fun w : ℂ => ‖w‖) = (fun x => Real.sqrt x) ∘ (fun w : ℂ => w.re ^ 2 + w.im ^ 2) := by
    ext w; exact norm_eq_sqrt_re_im w
  rw [hfun]
  exact hsqrt

private lemma fold_contDiffAt {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : ℂ => w ^ 2 / ((Real.sqrt 2 : ℂ) * (‖w‖ : ℂ))) z := by
  have hfun : (fun w : ℂ => w ^ 2 / ((Real.sqrt 2 : ℂ) * (‖w‖ : ℂ))) =
      (fun w : ℂ => ((Real.sqrt 2 * ‖w‖)⁻¹ : ℝ) • w ^ 2) := by
    ext w; exact fold_eq_smul w
  rw [hfun]
  have hid : ContDiffAt ℝ ∞ (fun w : ℂ => w) z := contDiffAt_id
  have hnum : ContDiffAt ℝ ∞ (fun w : ℂ => w ^ 2) z := hid.pow 2
  have hnorm : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) z := hid.norm ℝ hz
  have hden : ContDiffAt ℝ ∞ (fun w : ℂ => Real.sqrt 2 * ‖w‖) z :=
    contDiffAt_const.mul hnorm
  have hden_ne : Real.sqrt 2 * ‖z‖ ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne' (norm_ne_zero_iff.mpr hz)
  exact (hden.inv hden_ne).smul hnum

private lemma fold_fderiv_apply {z : ℂ} (hz : z ≠ 0) (a : ℂ) :
    fderiv ℝ (fun w : ℂ => w ^ 2 / ((Real.sqrt 2 : ℂ) * (‖w‖ : ℂ))) z a =
      (2 * z * a * (‖z‖ : ℂ) - z ^ 2 * (((z.re * a.re + z.im * a.im) / ‖z‖ : ℝ) : ℂ)) /
        ((Real.sqrt 2 : ℂ) * (‖z‖ : ℂ) ^ 2) := by
  have hfun : (fun w : ℂ => w ^ 2 / ((Real.sqrt 2 : ℂ) * (‖w‖ : ℂ))) =
      (fun w : ℂ => ((Real.sqrt 2 * ‖w‖)⁻¹ : ℝ) • (w * w)) := by
    ext w; rw [fold_eq_smul w, sq]
  rw [hfun]
  have hnum := (hasFDerivAt_id (𝕜 := ℝ) z).mul (hasFDerivAt_id (𝕜 := ℝ) z)
  have hnormR := hasFDerivAt_norm_complex hz
  have hden := hnormR.const_mul (Real.sqrt 2)
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hden_ne : Real.sqrt 2 * ‖z‖ ≠ 0 := mul_ne_zero hs hnz
  have hinv := (hasDerivAt_inv hden_ne).comp_hasFDerivAt z hden
  have hsmul := hinv.smul hnum
  have hf_eq : (fun w : ℂ => (Real.sqrt 2 * ‖w‖)⁻¹ • (w * w)) =
      (((fun y : ℝ => y⁻¹) ∘ fun y : ℂ => Real.sqrt 2 * ‖y‖) • ((id : ℂ → ℂ) * (id : ℂ → ℂ))) := rfl
  rw [hf_eq, hsmul.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    smul_eq_mul, Complex.real_smul, Pi.mul_apply, id_eq, Function.comp_apply]
  rw [← norm_eq_sqrt_re_im z]
  have hsC : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast hs
  have hnzC : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hnz
  push_cast
  field_simp [hsC, hnzC]
  ring

private lemma fold_preserves_area {z : ℂ} (hz : z ≠ 0) (a b : ℂ) :
    (starRingEnd ℂ (fderiv ℝ (fun w : ℂ => w ^ 2 / ((Real.sqrt 2 : ℂ) * (‖w‖ : ℂ))) z a) *
      fderiv ℝ (fun w : ℂ => w ^ 2 / ((Real.sqrt 2 : ℂ) * (‖w‖ : ℂ))) z b).im =
      (starRingEnd ℂ a * b).im := by
  rw [fold_fderiv_apply hz a, fold_fderiv_apply hz b]
  set r : ℝ := ‖z‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hz
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hr2 : r ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    have := norm_eq_sqrt_re_im z
    have hnn : 0 ≤ z.re ^ 2 + z.im ^ 2 := by positivity
    calc r ^ 2 = (Real.sqrt (z.re ^ 2 + z.im ^ 2)) ^ 2 := by rw [← this]
      _ = z.re ^ 2 + z.im ^ 2 := Real.sq_sqrt hnn
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  -- Pull out real denominator (√2 * r^2)
  set D : ℝ := Real.sqrt 2 * r ^ 2
  have hD_ne : D ≠ 0 := mul_ne_zero hs_ne (pow_ne_zero 2 hr_ne)
  have hD_cast : (Real.sqrt 2 : ℂ) * (r : ℂ) ^ 2 = (D : ℂ) := by
    dsimp [D]; push_cast; ring
  rw [hD_cast]
  set A : ℂ := 2 * z * a * (r : ℂ) - z ^ 2 * (((z.re * a.re + z.im * a.im) / r : ℝ) : ℂ)
  set B : ℂ := 2 * z * b * (r : ℂ) - z ^ 2 * (((z.re * b.re + z.im * b.im) / r : ℝ) : ℂ)
  have hquot : starRingEnd ℂ (A / (D : ℂ)) * (B / (D : ℂ)) =
      (starRingEnd ℂ A * B) / ((D ^ 2 : ℝ) : ℂ) := by
    rw [map_div₀, Complex.conj_ofReal]
    push_cast
    ring
  rw [hquot, Complex.div_ofReal_im]
  have hAB : (starRingEnd ℂ A * B).im = D ^ 2 * (starRingEnd ℂ a * b).im := by
    have hD2 : D ^ 2 = 2 * r ^ 4 := by
      dsimp [D]
      calc (Real.sqrt 2 * r ^ 2) ^ 2 = Real.sqrt 2 ^ 2 * r ^ 4 := by ring
        _ = 2 * r ^ 4 := by rw [hs2]
    rw [hD2]
    have hAr : (r : ℂ) * A = 2 * z * a * ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) -
        z ^ 2 * ((z.re * a.re + z.im * a.im : ℝ) : ℂ) := by
      dsimp [A]
      have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr_ne
      have hr2C : (r : ℂ) ^ 2 = (z.re : ℂ) ^ 2 + (z.im : ℂ) ^ 2 := by
        have h : ((r ^ 2 : ℝ) : ℂ) = ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by exact_mod_cast hr2
        push_cast at h; exact h
      push_cast
      field_simp [hrC]
      rw [hr2C]
      ring
    have hBr : (r : ℂ) * B = 2 * z * b * ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) -
        z ^ 2 * ((z.re * b.re + z.im * b.im : ℝ) : ℂ) := by
      dsimp [B]
      have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr_ne
      have hr2C : (r : ℂ) ^ 2 = (z.re : ℂ) ^ 2 + (z.im : ℂ) ^ 2 := by
        have h : ((r ^ 2 : ℝ) : ℂ) = ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by exact_mod_cast hr2
        push_cast at h; exact h
      push_cast
      field_simp [hrC]
      rw [hr2C]
      ring
    have hmul : r ^ 2 * (starRingEnd ℂ A * B).im =
        (starRingEnd ℂ ((r : ℂ) * A) * ((r : ℂ) * B)).im := by
      have h1 : starRingEnd ℂ ((r : ℂ) * A) * ((r : ℂ) * B) =
          ((r ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ A * B) := by
        rw [map_mul, Complex.conj_ofReal]; push_cast; ring
      rw [h1]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hpoly : (starRingEnd ℂ ((r : ℂ) * A) * ((r : ℂ) * B)).im =
        2 * (z.re ^ 2 + z.im ^ 2) ^ 3 * (starRingEnd ℂ a * b).im := by
      rw [hAr, hBr]
      simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
        sq, Complex.re_ofNat, Complex.im_ofNat]
      ring
    have hr6 : (z.re ^ 2 + z.im ^ 2) ^ 3 = r ^ 6 := by rw [← hr2]; ring
    have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_ne
    have hfin : r ^ 2 * (starRingEnd ℂ A * B).im = r ^ 2 * (2 * r ^ 4 * (starRingEnd ℂ a * b).im) := by
      rw [hmul, hpoly, hr6]; ring
    exact mul_left_cancel₀ hr2_ne hfin
  rw [hAB]
  field_simp [hD_ne]

end OMA.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1_H1_R1_H1_R1.ProofH2

theorem OMA.solution :
    OMA.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1_H1_R1_H1_R1.H2 := by
  intro z hz
  exact ⟨
    OMA.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1_H1_R1_H1_R1.ProofH2.fold_contDiffAt hz,
    OMA.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R1_H1_R1_H1_R1.ProofH2.fold_preserves_area hz⟩
