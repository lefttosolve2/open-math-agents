import OMAStatements.S_arxiv_2407_03464
import Mathlib

namespace OMA.S_arxiv_2407_03464

private lemma arg_mem_Ioo_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    Complex.arg z ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hz
    exact lt_irrefl _ hz
  have hcos_pos : 0 < Real.cos (Complex.arg z) := by
    rw [Complex.cos_arg hz0]
    exact div_pos hz (norm_pos_iff.mpr hz0)
  have hmem := Complex.arg_mem_Ioc z
  constructor
  · by_contra hle
    push Not at hle
    have hneg_ge : Real.pi / 2 ≤ -Complex.arg z := by linarith
    have hneg_le : -Complex.arg z ≤ Real.pi + Real.pi / 2 := by linarith [hmem.1, Real.pi_pos]
    have hcos_le : Real.cos (-Complex.arg z) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hneg_ge hneg_le
    rw [Real.cos_neg] at hcos_le
    linarith
  · by_contra hge
    push Not at hge
    have hcos_le : Real.cos (Complex.arg z) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [hmem.2, Real.pi_pos])
    linarith

private lemma sinh_re_im (z : ℂ) :
    (Complex.sinh z).re = Real.sinh z.re * Real.cos z.im ∧
    (Complex.sinh z).im = Real.cosh z.re * Real.sin z.im := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have hneg : -z = ((-z.re : ℝ) : ℂ) + ((-z.im : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination -hz
  have hexp1 : Complex.exp z = ((Real.exp z.re : ℝ) : ℂ) *
      ((Real.cos z.im : ℝ) + (Real.sin z.im : ℝ) * Complex.I) := by
    conv_lhs => rw [hz]
    rw [Complex.exp_add, Complex.ofReal_exp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp2 : Complex.exp (-z) = ((Real.exp (-z.re) : ℝ) : ℂ) *
      ((Real.cos z.im : ℝ) - (Real.sin z.im : ℝ) * Complex.I) := by
    conv_lhs => rw [hneg]
    rw [Complex.exp_add, Complex.ofReal_exp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [Complex.sinh, hexp1, hexp2, Real.sinh_eq, Real.cosh_eq]
  constructor
  · simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.mul_re, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.mul_im, Complex.add_im, Complex.sub_im]
    ring
  · simp only [Complex.div_ofNat_im, Complex.sub_im, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.mul_re, Complex.add_re, Complex.sub_re]
    ring

private lemma cosh_re_im (z : ℂ) :
    (Complex.cosh z).re = Real.cosh z.re * Real.cos z.im ∧
    (Complex.cosh z).im = Real.sinh z.re * Real.sin z.im := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have hneg : -z = ((-z.re : ℝ) : ℂ) + ((-z.im : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination -hz
  have hexp1 : Complex.exp z = ((Real.exp z.re : ℝ) : ℂ) *
      ((Real.cos z.im : ℝ) + (Real.sin z.im : ℝ) * Complex.I) := by
    conv_lhs => rw [hz]
    rw [Complex.exp_add, Complex.ofReal_exp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp2 : Complex.exp (-z) = ((Real.exp (-z.re) : ℝ) : ℂ) *
      ((Real.cos z.im : ℝ) - (Real.sin z.im : ℝ) * Complex.I) := by
    conv_lhs => rw [hneg]
    rw [Complex.exp_add, Complex.ofReal_exp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [Complex.cosh, hexp1, hexp2, Real.sinh_eq, Real.cosh_eq]
  constructor
  · simp only [Complex.div_ofNat_re, Complex.add_re, Complex.mul_re, Complex.sub_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.mul_im, Complex.add_im, Complex.sub_im]
    ring
  · simp only [Complex.div_ofNat_im, Complex.add_im, Complex.mul_im, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.mul_re, Complex.add_re, Complex.sub_re]
    ring

private lemma fppM_re_neg (ζ : ℝ) (t : ℂ) (hlo : -1 / 2 < t.im) (hhi : t.im < 0) :
    (fppM ζ t).re < 0 := by
  unfold fppM
  set w : ℂ := Complex.sinh ((Real.pi : ℂ) * t) * Complex.cosh ((Real.pi : ℂ) * (t - ζ))
  have hnum : (Real.pi : ℂ) * Complex.I * Complex.cosh ((Real.pi : ℂ) * ζ) =
      ((Real.pi * Real.cosh (Real.pi * ζ) : ℝ) : ℂ) * Complex.I := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh]
    push_cast
    ring
  rw [hnum]
  set c : ℝ := Real.pi * Real.cosh (Real.pi * ζ)
  have hc_pos : 0 < c := mul_pos Real.pi_pos (Real.cosh_pos _)
  have hw_im : w.im < 0 := by
    set z1 : ℂ := (Real.pi : ℂ) * t
    set z2 : ℂ := (Real.pi : ℂ) * (t - ζ)
    have hz1_im : z1.im = Real.pi * t.im := by simp [z1]
    have hz2_im : z2.im = Real.pi * t.im := by simp [z2]
    have hs := sinh_re_im z1
    have hc := cosh_re_im z2
    have him : w.im = Real.sin (Real.pi * t.im) * Real.cos (Real.pi * t.im) *
        Real.cosh (z1.re + z2.re) := by
      change (Complex.sinh z1 * Complex.cosh z2).im = _
      rw [Complex.mul_im, hs.1, hs.2, hc.1, hc.2, hz1_im, hz2_im, Real.cosh_add]
      ring
    rw [him]
    set b : ℝ := Real.pi * t.im
    have hb_lo : -(Real.pi / 2) < b := by nlinarith [Real.pi_pos]
    have hb_hi : b < 0 := by nlinarith [Real.pi_pos]
    have hsin_neg : Real.sin b < 0 := by
      have hpos : 0 < Real.sin (-b) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
      rw [Real.sin_neg] at hpos
      linarith
    have hcos_pos : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨hb_lo, by linarith [Real.pi_pos]⟩
    have hcosh_pos : 0 < Real.cosh (z1.re + z2.re) := Real.cosh_pos _
    nlinarith [mul_neg_of_neg_of_pos hsin_neg hcos_pos]
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, Complex.zero_im] at hw_im
    exact lt_irrefl _ hw_im
  have hns_pos : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw0
  have hre : (((c : ℂ) * Complex.I) / w).re = c * w.im / Complex.normSq w := by
    rw [Complex.div_re]
    simp
  rw [hre]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc_pos hw_im) hns_pos

private lemma fppQ_re_neg (σ : ℝ) (t : ℂ) (hlo : -1 / 2 < t.im) (hhi : t.im < -1 / 4) :
    (fppQ σ t).re < 0 := by
  unfold fppQ
  set z : ℂ := 2 * (Real.pi : ℂ) * t
  set A : ℝ := Real.cosh (2 * Real.pi * σ)
  set u : ℂ := Complex.sinh z
  set v : ℂ := (A : ℂ) + Complex.cosh z
  have hcoshA : Complex.cosh (2 * (Real.pi : ℂ) * σ) = (A : ℂ) := by
    have harg : (2 : ℂ) * (Real.pi : ℂ) * (σ : ℂ) = ((2 * Real.pi * σ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [harg, ← Complex.ofReal_cosh]
  rw [hcoshA]
  have hre_eq : (-2 * Complex.I * (Real.pi : ℂ) * (u / v + 1)).re =
      2 * Real.pi * (u / v).im := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre_eq]
  have hnum_neg : u.im * v.re - u.re * v.im < 0 := by
    have hs := sinh_re_im z
    have hc := cosh_re_im z
    have hv_re : v.re = A + Real.cosh z.re * Real.cos z.im := by
      simp [v, hc.1]
    have hv_im : v.im = Real.sinh z.re * Real.sin z.im := by
      simp [v, hc.2]
    have hcalc : u.im * v.re - u.re * v.im =
        Real.sin z.im * (A * Real.cosh z.re + Real.cos z.im) := by
      rw [hs.1, hs.2, hv_re, hv_im]
      have hcs : Real.cosh z.re ^ 2 - Real.sinh z.re ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq z.re
      linear_combination (Real.sin z.im * Real.cos z.im) * hcs
    rw [hcalc]
    have hzim : z.im = 2 * Real.pi * t.im := by simp [z]
    set b : ℝ := z.im
    have hb_lo : -Real.pi < b := by rw [hzim]; nlinarith [Real.pi_pos]
    have hb_hi : b < -(Real.pi / 2) := by rw [hzim]; nlinarith [Real.pi_pos]
    have hsin_neg : Real.sin b < 0 := by
      have hpos : 0 < Real.sin (-b) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith)
      rw [Real.sin_neg] at hpos
      linarith
    have hA_ge : 1 ≤ A := Real.one_le_cosh _
    have hcosh_ge : 1 ≤ Real.cosh z.re := Real.one_le_cosh _
    have hcos_gt : -1 < Real.cos b := by
      have hne : Real.cos b ≠ -1 := by
        intro h
        have hneg : Real.cos (-b) = -1 := by rwa [Real.cos_neg]
        have hlt : Real.cos Real.pi < Real.cos (-b) :=
          Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith⟩
            ⟨by linarith [Real.pi_pos], le_rfl⟩ (by linarith)
        rw [Real.cos_pi] at hlt
        linarith
      have hge := Real.neg_one_le_cos b
      exact lt_of_le_of_ne hge (Ne.symm hne)
    have hpos : 0 < A * Real.cosh z.re + Real.cos b := by nlinarith
    exact mul_neg_of_neg_of_pos hsin_neg hpos
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, Complex.zero_re, Complex.zero_im] at hnum_neg
    linarith
  have hns_pos : 0 < Complex.normSq v := Complex.normSq_pos.mpr hv0
  have him_div : (u / v).im = (u.im * v.re - u.re * v.im) / Complex.normSq v := by
    rw [Complex.div_im]
    ring
  rw [him_div]
  exact mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos hnum_neg hns_pos)

private lemma solution_aux : type_of% @OMA.S_arxiv_2407_03464.main := by
  constructor
  · intro ζ t hlo hhi
    have hre := fppM_re_neg ζ t hlo hhi
    exact ⟨hre, arg_mem_Ioo_of_re_pos (by simp [hre])⟩
  · intro σ t hlo hhi
    have hre := fppQ_re_neg σ t hlo hhi
    exact ⟨hre, arg_mem_Ioo_of_re_pos (by simp [hre])⟩

end OMA.S_arxiv_2407_03464

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_03464.main :=
  OMA.S_arxiv_2407_03464.solution_aux
