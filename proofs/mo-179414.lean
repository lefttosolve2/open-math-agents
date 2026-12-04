import OMAStatements.S_mo_179414
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_179414.main := by
  intro b c d h
  have q1 : (OMA.S_mo_179414.q b c d).re = 0 := rfl
  have q2 : (OMA.S_mo_179414.q b c d).imI = b := rfl
  have q3 : (OMA.S_mo_179414.q b c d).imJ = c := rfl
  have q4 : (OMA.S_mo_179414.q b c d).imK = d := rfl
  have e1 : ∀ z : ℂ, (OMA.S_mo_179414.φ b c d z).re = z.re := by
    intro z
    simp [OMA.S_mo_179414.φ, q1]
  have e2 : ∀ z : ℂ, (OMA.S_mo_179414.φ b c d z).imI = z.im * b := by
    intro z
    simp [OMA.S_mo_179414.φ, q2]
  have e3 : ∀ z : ℂ, (OMA.S_mo_179414.φ b c d z).imJ = z.im * c := by
    intro z
    simp [OMA.S_mo_179414.φ, q3]
  have e4 : ∀ z : ℂ, (OMA.S_mo_179414.φ b c d z).imK = z.im * d := by
    intro z
    simp [OMA.S_mo_179414.φ, q4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Quaternion.ext
    · simp only [Quaternion.re_mul, Quaternion.re_neg, Quaternion.re_one, q1, q2, q3, q4]
      linear_combination -h
    · simp only [Quaternion.imI_mul, Quaternion.imI_neg, Quaternion.imI_one, q1, q2, q3, q4]
      ring
    · simp only [Quaternion.imJ_mul, Quaternion.imJ_neg, Quaternion.imJ_one, q1, q2, q3, q4]
      ring
    · simp only [Quaternion.imK_mul, Quaternion.imK_neg, Quaternion.imK_one, q1, q2, q3, q4]
      ring
  · intro z w
    apply Quaternion.ext
    · simp only [Quaternion.re_mul, e1, e2, e3, e4, Complex.mul_re]
      linear_combination (z.im * w.im) * h
    · simp only [Quaternion.imI_mul, e1, e2, e3, e4, Complex.mul_im]
      ring
    · simp only [Quaternion.imJ_mul, e1, e2, e3, e4, Complex.mul_im]
      ring
    · simp only [Quaternion.imK_mul, e1, e2, e3, e4, Complex.mul_im]
      ring
  · apply Quaternion.ext
    · simp [e1, Quaternion.re_one]
    · simp [e2, Quaternion.imI_one]
    · simp [e3, Quaternion.imJ_one]
    · simp [e4, Quaternion.imK_one]
  · intro z hz
    have hz2 : z.re * z.re + z.im * z.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz]
      norm_num
    rw [Quaternion.normSq_def', e1, e2, e3, e4]
    linear_combination hz2 + (z.im ^ 2) * h
