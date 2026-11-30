import OMAStatements.S_arxiv_2407_03464
import Mathlib

open OMA.S_arxiv_2407_03464

namespace OMA.P_arxiv_2407_03464

lemma sinh_im (x y : ℝ) : (Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)).im = Real.cosh x * Real.sin y := by
  rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
  simp [Complex.sin_ofReal_re, Complex.cos_ofReal_re, Complex.sinh_ofReal_re, Complex.cosh_ofReal_re,
    Complex.sin_ofReal_im, Complex.cos_ofReal_im, Complex.sinh_ofReal_im, Complex.cosh_ofReal_im]

lemma sinh_re (x y : ℝ) : (Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)).re = Real.sinh x * Real.cos y := by
  rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
  simp [Complex.sin_ofReal_re, Complex.cos_ofReal_re, Complex.sinh_ofReal_re, Complex.cosh_ofReal_re,
    Complex.sin_ofReal_im, Complex.cos_ofReal_im, Complex.sinh_ofReal_im, Complex.cosh_ofReal_im]

lemma cosh_re (x y : ℝ) : (Complex.cosh ((x : ℂ) + (y : ℂ) * Complex.I)).re = Real.cosh x * Real.cos y := by
  rw [Complex.cosh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
  simp [Complex.sin_ofReal_re, Complex.cos_ofReal_re, Complex.sinh_ofReal_re, Complex.cosh_ofReal_re,
    Complex.sin_ofReal_im, Complex.cos_ofReal_im, Complex.sinh_ofReal_im, Complex.cosh_ofReal_im]

lemma cosh_im (x y : ℝ) : (Complex.cosh ((x : ℂ) + (y : ℂ) * Complex.I)).im = Real.sinh x * Real.sin y := by
  rw [Complex.cosh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
  simp [Complex.sin_ofReal_re, Complex.cos_ofReal_re, Complex.sinh_ofReal_re, Complex.cosh_ofReal_re,
    Complex.sin_ofReal_im, Complex.cos_ofReal_im, Complex.sinh_ofReal_im, Complex.cosh_ofReal_im]

lemma arg_mem_of_re_pos (z : ℂ) (h : 0 < z.re) :
    Complex.arg z ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have := (Complex.abs_arg_lt_pi_div_two_iff (z := z)).mpr (Or.inl h)
  rw [abs_lt] at this
  exact ⟨this.1, this.2⟩

lemma normSq_pos_of_im_ne {w : ℂ} (h : w.im ≠ 0) : 0 < Complex.normSq w := by
  rw [Complex.normSq_pos]
  intro hw; apply h; rw [hw]; simp

lemma partM (ζ : ℝ) (t : ℂ) (h1 : -1 / 2 < t.im) (h2 : t.im < 0) : (fppM ζ t).re < 0 := by
  set x := t.re
  set y := t.im
  have ht : t = (x : ℂ) + (y : ℂ) * Complex.I := (Complex.re_add_im t).symm
  have e1 : (Real.pi : ℂ) * t = ((Real.pi * x : ℝ) : ℂ) + ((Real.pi * y : ℝ) : ℂ) * Complex.I := by
    rw [ht]; push_cast; ring
  have e2 : (Real.pi : ℂ) * (t - ζ) =
      ((Real.pi * (x - ζ) : ℝ) : ℂ) + ((Real.pi * y : ℝ) : ℂ) * Complex.I := by
    rw [ht]; push_cast; ring
  have e3 : Complex.cosh ((Real.pi : ℂ) * ζ) = ((Real.cosh (Real.pi * ζ) : ℝ) : ℂ) := by
    push_cast; rfl
  set w := Complex.sinh ((Real.pi : ℂ) * t) * Complex.cosh ((Real.pi : ℂ) * (t - ζ)) with hw
  have hwim : w.im = Real.sin (Real.pi * y) * Real.cos (Real.pi * y) *
      Real.cosh (Real.pi * x + Real.pi * (x - ζ)) := by
    rw [hw, Complex.mul_im, e1, e2, sinh_im, sinh_re, cosh_re, cosh_im, Real.cosh_add]
    ring
  have hs : Real.sin (Real.pi * y) < 0 := by
    apply Real.sin_neg_of_neg_of_neg_pi_lt
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  have hc : 0 < Real.cos (Real.pi * y) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [Real.pi_pos]
  have hch := Real.cosh_pos (Real.pi * x + Real.pi * (x - ζ))
  have hwneg : w.im < 0 := by
    rw [hwim]
    have := mul_neg_of_neg_of_pos hs hc
    exact mul_neg_of_neg_of_pos this hch
  have hn := normSq_pos_of_im_ne hwneg.ne
  unfold fppM
  rw [← hw, e3, Complex.div_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  have hcz := Real.cosh_pos (Real.pi * ζ)
  have : Real.pi * Real.cosh (Real.pi * ζ) * w.im / Complex.normSq w < 0 := by
    apply div_neg_of_neg_of_pos _ hn
    exact mul_neg_of_pos_of_neg (mul_pos Real.pi_pos hcz) hwneg
  have e4 : (Real.pi * 0 - 0 * 1) * Real.cosh (Real.pi * ζ) -
        (Real.pi * 1 + 0 * 0) * 0 = 0 := by ring
  rw [e4]
  convert this using 1
  ring

lemma partQ (σ : ℝ) (t : ℂ) (h1 : -1 / 2 < t.im) (h2 : t.im < -1 / 4) : (fppQ σ t).re < 0 := by
  set x := t.re
  set y := t.im
  have ht : t = (x : ℂ) + (y : ℂ) * Complex.I := (Complex.re_add_im t).symm
  have e1 : 2 * (Real.pi : ℂ) * t =
      ((2 * Real.pi * x : ℝ) : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I := by
    rw [ht]; push_cast; ring
  have e3 : Complex.cosh (2 * (Real.pi : ℂ) * σ) = ((Real.cosh (2 * Real.pi * σ) : ℝ) : ℂ) := by
    push_cast; rfl
  set a := 2 * Real.pi * x
  set b := 2 * Real.pi * y
  set C := Real.cosh (2 * Real.pi * σ)
  set s := Complex.sinh (2 * (Real.pi : ℂ) * t) with hs
  set d := Complex.cosh (2 * (Real.pi : ℂ) * σ) + Complex.cosh (2 * (Real.pi : ℂ) * t) with hd
  have hsre : s.re = Real.sinh a * Real.cos b := by rw [hs, e1, sinh_re]
  have hsim : s.im = Real.cosh a * Real.sin b := by rw [hs, e1, sinh_im]
  have hdre : d.re = C + Real.cosh a * Real.cos b := by
    rw [hd, e3, e1, Complex.add_re, cosh_re, Complex.ofReal_re]
  have hdim : d.im = Real.sinh a * Real.sin b := by
    rw [hd, e3, e1, Complex.add_im, cosh_im, Complex.ofReal_im]; ring
  have hN : s.im * d.re - s.re * d.im = Real.sin b * (C * Real.cosh a + Real.cos b) := by
    rw [hsre, hsim, hdre, hdim]
    have := Real.cosh_sq_sub_sinh_sq a
    linear_combination Real.sin b * Real.cos b * this
  have hsb : Real.sin b < 0 := by
    apply Real.sin_neg_of_neg_of_neg_pi_lt
    · simp only [b]; nlinarith [Real.pi_pos]
    · simp only [b]; nlinarith [Real.pi_pos]
  have hcb : -1 < Real.cos b := by
    have hb1 : -Real.pi < b := by simp only [b]; nlinarith [Real.pi_pos]
    have hb2 : b < 0 := by simp only [b]; nlinarith [Real.pi_pos]
    have hcb' : Real.cos b ≠ -1 := by
      intro hc
      rw [Real.cos_eq_neg_one_iff] at hc
      obtain ⟨k, hk⟩ := hc
      have hk1 : (-1 : ℝ) < 2 * k + 1 := by
        have : -Real.pi < Real.pi + k * (2 * Real.pi) := by rw [hk]; exact hb1
        nlinarith [Real.pi_pos]
      have hk2 : (2 * k + 1 : ℝ) < 0 := by
        have : Real.pi + k * (2 * Real.pi) < 0 := by rw [hk]; exact hb2
        nlinarith [Real.pi_pos]
      have hk1' : (-1 : ℤ) < 2 * k + 1 := by exact_mod_cast hk1
      have hk2' : (2 * k + 1 : ℤ) < 0 := by exact_mod_cast hk2
      omega
    exact lt_of_le_of_ne (Real.neg_one_le_cos b) (Ne.symm hcb')
  have hC1 : 1 ≤ C := Real.one_le_cosh _
  have ha1 : 1 ≤ Real.cosh a := Real.one_le_cosh _
  have hpos : 0 < C * Real.cosh a + Real.cos b := by nlinarith
  have hNneg : s.im * d.re - s.re * d.im < 0 := by
    rw [hN]; exact mul_neg_of_neg_of_pos hsb hpos
  have hn : 0 < Complex.normSq d := by
    rw [Complex.normSq_pos]
    intro h0
    rw [h0] at hNneg
    simp at hNneg
  have hwim : (s / d).im < 0 := by
    rw [Complex.div_im]
    have : s.im * d.re / Complex.normSq d - s.re * d.im / Complex.normSq d =
        (s.im * d.re - s.re * d.im) / Complex.normSq d := by ring
    rw [this]
    exact div_neg_of_neg_of_pos hNneg hn
  unfold fppQ
  rw [← hs, ← hd]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im]
  norm_num
  nlinarith [Real.pi_pos]

end OMA.P_arxiv_2407_03464

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_03464.main := by
  refine ⟨fun ζ t h1 h2 => ?_, fun σ t h1 h2 => ?_⟩
  · have h := OMA.P_arxiv_2407_03464.partM ζ t h1 h2
    refine ⟨h, OMA.P_arxiv_2407_03464.arg_mem_of_re_pos _ ?_⟩
    rw [Complex.neg_re]; linarith
  · have h := OMA.P_arxiv_2407_03464.partQ σ t h1 h2
    refine ⟨h, OMA.P_arxiv_2407_03464.arg_mem_of_re_pos _ ?_⟩
    rw [Complex.neg_re]; linarith
