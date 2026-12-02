import OMAStatements.S_mo_2897
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_2897.main := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3n : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have h3le : Real.sqrt 3 ≤ 3 := by nlinarith
  have hr : Real.sqrt ((3 + Real.sqrt 3)/6) * Real.sqrt ((3 + Real.sqrt 3)/6)
      = (3 + Real.sqrt 3)/6 := Real.mul_self_sqrt (by positivity)
  have ht : Real.sqrt ((3 - Real.sqrt 3)/12) * Real.sqrt ((3 - Real.sqrt 3)/12)
      = (3 - Real.sqrt 3)/12 := Real.mul_self_sqrt (by linarith)
  generalize Real.sqrt ((3 + Real.sqrt 3)/6) = r at hr
  generalize Real.sqrt ((3 - Real.sqrt 3)/12) = t at ht
  generalize Real.sqrt 3 = s at h3 hr ht
  refine ⟨⟨r, 0⟩, ⟨t, t⟩, ?_, ?_, ?_, ?_⟩
  · simp only [Complex.normSq_mk]
    linarith
  · simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    linear_combination (4*t*t) * hr + (4*(3+s)/6) * ht - (1/18) * h3
  · simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    linear_combination (r*r - 2*t*t + s/3) * hr - 2*(r*r - 2*t*t + s/3) * ht + (1/9) * h3
  · simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    linear_combination (4*t*t) * hr + (4*(3+s)/6) * ht - (1/18) * h3
