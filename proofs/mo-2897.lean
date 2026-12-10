import OMAStatements.S_mo_2897
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_2897.main := by
  set t : ℝ := Real.sqrt 3 / 3 with ht
  have ht2 : t ^ 2 = 1 / 3 := by
    rw [ht, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have ht1 : t < 1 := by nlinarith [Real.sqrt_nonneg 3]
  have htp : 0 ≤ t := by positivity
  set α : ℝ := Real.sqrt ((1 + t) / 2) with hα
  set γ : ℝ := Real.sqrt ((1 - t) / 4) with hγ
  have hα2 : α ^ 2 = (1 + t) / 2 := Real.sq_sqrt (by linarith)
  have hγ2 : γ ^ 2 = (1 - t) / 4 := Real.sq_sqrt (by linarith)
  have hαγ : α ^ 2 * γ ^ 2 = 1 / 12 := by rw [hα2, hγ2]; nlinarith
  refine ⟨(α : ℂ), ⟨γ, γ⟩, ?_, ?_, ?_, ?_⟩
  · simp only [Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith
  · simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]
    nlinarith
  · simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]
    nlinarith
  · simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]
    nlinarith
