import OMAStatements.S_mo_179414
import Mathlib

open OMA.S_mo_179414

theorem OMA.comp179414 (b c d : ℝ) (z : ℂ) :
    (φ b c d z).re = z.re ∧ (φ b c d z).imI = z.im * b ∧ (φ b c d z).imJ = z.im * c
      ∧ (φ b c d z).imK = z.im * d := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show z.re + z.im * 0 = z.re
    ring
  · show (0 : ℝ) + z.im * b = z.im * b
    ring
  · show (0 : ℝ) + z.im * c = z.im * c
    ring
  · show (0 : ℝ) + z.im * d = z.im * d
    ring

theorem OMA.solution : type_of% @OMA.S_mo_179414.main := by
  intro b c d h
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Quaternion.ext
    · rw [Quaternion.re_mul]
      show (0 : ℝ) * 0 - b * b - c * c - d * d = (-1 : Quaternion ℝ).re
      rw [Quaternion.re_neg, Quaternion.re_one]
      linear_combination (-1 : ℝ) * h
    · rw [Quaternion.imI_mul]
      show (0 : ℝ) * b + b * 0 + c * d - d * c = (-1 : Quaternion ℝ).imI
      rw [Quaternion.imI_neg, Quaternion.imI_one]
      ring
    · rw [Quaternion.imJ_mul]
      show (0 : ℝ) * c - b * d + c * 0 + d * b = (-1 : Quaternion ℝ).imJ
      rw [Quaternion.imJ_neg, Quaternion.imJ_one]
      ring
    · rw [Quaternion.imK_mul]
      show (0 : ℝ) * d + b * c - c * b + d * 0 = (-1 : Quaternion ℝ).imK
      rw [Quaternion.imK_neg, Quaternion.imK_one]
      ring
  · intro z w
    obtain ⟨z1, z2, z3, z4⟩ := OMA.comp179414 b c d z
    obtain ⟨w1, w2, w3, w4⟩ := OMA.comp179414 b c d w
    obtain ⟨p1, p2, p3, p4⟩ := OMA.comp179414 b c d (z * w)
    apply Quaternion.ext
    · rw [Quaternion.re_mul, p1, z1, z2, z3, z4, w1, w2, w3, w4, Complex.mul_re]
      linear_combination (z.im * w.im) * h
    · rw [Quaternion.imI_mul, p2, z1, z2, z3, z4, w1, w2, w3, w4, Complex.mul_im]
      ring
    · rw [Quaternion.imJ_mul, p3, z1, z2, z3, z4, w1, w2, w3, w4, Complex.mul_im]
      ring
    · rw [Quaternion.imK_mul, p4, z1, z2, z3, z4, w1, w2, w3, w4, Complex.mul_im]
      ring
  · obtain ⟨p1, p2, p3, p4⟩ := OMA.comp179414 b c d 1
    apply Quaternion.ext
    · rw [p1, Quaternion.re_one, Complex.one_re]
    · rw [p2, Quaternion.imI_one, Complex.one_im, zero_mul]
    · rw [p3, Quaternion.imJ_one, Complex.one_im, zero_mul]
    · rw [p4, Quaternion.imK_one, Complex.one_im, zero_mul]
  · intro z hz
    obtain ⟨p1, p2, p3, p4⟩ := OMA.comp179414 b c d z
    have h1 : z.re * z.re + z.im * z.im = 1 := by
      have h2 := Complex.sq_norm z
      rw [hz, Complex.normSq_apply] at h2
      linarith
    rw [Quaternion.normSq_def']
    show (φ b c d z).re ^ 2 + (φ b c d z).imI ^ 2 + (φ b c d z).imJ ^ 2 + (φ b c d z).imK ^ 2 = 1
    rw [p1, p2, p3, p4]
    linear_combination (z.im ^ 2) * h + h1
