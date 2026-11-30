import OMAStatements.S_mo_179414
import Mathlib.Tactic.LinearCombination

-- Componentwise computation: q² has real part -(b² + c² + d²) and zero imaginary part, and
-- (x + yq)(x' + y'q) = (xx' - yy') + (xy' + x'y) q.

namespace OMA.P179414

open OMA.S_mo_179414 Quaternion

theorem q_re (b c d : ℝ) : (q b c d).re = 0 := rfl
theorem q_imI (b c d : ℝ) : (q b c d).imI = b := rfl
theorem q_imJ (b c d : ℝ) : (q b c d).imJ = c := rfl
theorem q_imK (b c d : ℝ) : (q b c d).imK = d := rfl

theorem phi_re (b c d : ℝ) (z : ℂ) : (φ b c d z).re = z.re := by
  simp only [φ, Quaternion.re_add, Quaternion.re_coe, Quaternion.re_smul, q_re, smul_eq_mul]
  ring
theorem phi_imI (b c d : ℝ) (z : ℂ) : (φ b c d z).imI = z.im * b := by
  simp only [φ, Quaternion.imI_add, Quaternion.imI_coe, Quaternion.imI_smul, q_imI, smul_eq_mul]
  ring
theorem phi_imJ (b c d : ℝ) (z : ℂ) : (φ b c d z).imJ = z.im * c := by
  simp only [φ, Quaternion.imJ_add, Quaternion.imJ_coe, Quaternion.imJ_smul, q_imJ, smul_eq_mul]
  ring
theorem phi_imK (b c d : ℝ) (z : ℂ) : (φ b c d z).imK = z.im * d := by
  simp only [φ, Quaternion.imK_add, Quaternion.imK_coe, Quaternion.imK_smul, q_imK, smul_eq_mul]
  ring

end OMA.P179414

open OMA.S_mo_179414 OMA.P179414 Quaternion in
theorem OMA.solution : type_of% @OMA.S_mo_179414.main := by
  intro b c d h
  refine ⟨?_, fun z w => ?_, ?_, fun z hz => ?_⟩
  · ext
    · simp only [Quaternion.re_mul, q_re, q_imI, q_imJ, q_imK, Quaternion.re_neg,
        Quaternion.re_one]
      linear_combination -h
    · simp only [Quaternion.imI_mul, q_re, q_imI, q_imJ, q_imK, Quaternion.imI_neg,
        Quaternion.imI_one]
      ring
    · simp only [Quaternion.imJ_mul, q_re, q_imI, q_imJ, q_imK, Quaternion.imJ_neg,
        Quaternion.imJ_one]
      ring
    · simp only [Quaternion.imK_mul, q_re, q_imI, q_imJ, q_imK, Quaternion.imK_neg,
        Quaternion.imK_one]
      ring
  · ext
    · simp only [phi_re, Quaternion.re_mul, phi_imI, phi_imJ, phi_imK, Complex.mul_re]
      linear_combination (z.im * w.im) * h
    · simp only [phi_imI, Quaternion.imI_mul, phi_re, phi_imJ, phi_imK, Complex.mul_im]
      ring
    · simp only [phi_imJ, Quaternion.imJ_mul, phi_re, phi_imI, phi_imK, Complex.mul_im]
      ring
    · simp only [phi_imK, Quaternion.imK_mul, phi_re, phi_imI, phi_imJ, Complex.mul_im]
      ring
  · ext
    · rw [phi_re, Quaternion.re_one, Complex.one_re]
    · rw [phi_imI, Quaternion.imI_one, Complex.one_im, zero_mul]
    · rw [phi_imJ, Quaternion.imJ_one, Complex.one_im, zero_mul]
    · rw [phi_imK, Quaternion.imK_one, Complex.one_im, zero_mul]
  · rw [Quaternion.normSq_def', phi_re, phi_imI, phi_imJ, phi_imK]
    have h1 : Complex.normSq z = 1 := by
      rw [Complex.normSq_eq_norm_sq, hz]; norm_num
    rw [Complex.normSq_apply] at h1
    linear_combination (z.im * z.im) * h + h1
