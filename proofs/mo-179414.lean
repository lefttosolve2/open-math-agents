import OMAStatements.S_mo_179414

/-!
# Proof for MathOverflow 179414

Proves `OMA.S_mo_179414.main`: for any `b, c, d : ℝ` satisfying `b ^ 2 + c ^ 2 + d ^ 2 = 1`,
the pure imaginary unit quaternion `q = b i + c j + d k` satisfies `q * q = -1`, and the map
`φ(x + i y) = x + y q` from `ℂ` to `Quaternion ℝ` is multiplicative, unital, and sends `S¹`
into `S³`. Each identity reduces directly to quaternion coordinate algebra and `b² + c² + d² = 1`.
-/

namespace OMA.P_mo_179414

open OMA.S_mo_179414

private lemma re_q (b c d : ℝ) : (q b c d).re = 0 := rfl
private lemma imI_q (b c d : ℝ) : (q b c d).imI = b := rfl
private lemma imJ_q (b c d : ℝ) : (q b c d).imJ = c := rfl
private lemma imK_q (b c d : ℝ) : (q b c d).imK = d := rfl

private lemma re_phi (b c d : ℝ) (z : ℂ) : (φ b c d z).re = z.re := by
  change (z.re : Quaternion ℝ).re + (z.im • q b c d).re = z.re
  rw [Quaternion.re_coe, Quaternion.re_smul, re_q, smul_eq_mul, mul_zero, add_zero]

private lemma imI_phi (b c d : ℝ) (z : ℂ) : (φ b c d z).imI = z.im * b := by
  change (z.re : Quaternion ℝ).imI + (z.im • q b c d).imI = z.im * b
  rw [Quaternion.imI_coe, Quaternion.imI_smul, imI_q, smul_eq_mul, zero_add]

private lemma imJ_phi (b c d : ℝ) (z : ℂ) : (φ b c d z).imJ = z.im * c := by
  change (z.re : Quaternion ℝ).imJ + (z.im • q b c d).imJ = z.im * c
  rw [Quaternion.imJ_coe, Quaternion.imJ_smul, imJ_q, smul_eq_mul, zero_add]

private lemma imK_phi (b c d : ℝ) (z : ℂ) : (φ b c d z).imK = z.im * d := by
  change (z.re : Quaternion ℝ).imK + (z.im • q b c d).imK = z.im * d
  rw [Quaternion.imK_coe, Quaternion.imK_smul, imK_q, smul_eq_mul, zero_add]

/-- Pure imaginary unit quaternions square to `-1` and embed `ℂ` into `Quaternion ℝ`
multiplicatively, unitally, and isometrically on `S¹`. -/
theorem unit_imag_hom (b c d : ℝ) (hbcd : b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    q b c d * q b c d = -1 ∧
      (∀ z w : ℂ, φ b c d (z * w) = φ b c d z * φ b c d w) ∧
      φ b c d 1 = 1 ∧
      ∀ z : ℂ, ‖z‖ = 1 → Quaternion.normSq (φ b c d z) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext
    · rw [Quaternion.re_mul, Quaternion.re_neg, Quaternion.re_one, re_q, imI_q, imJ_q, imK_q]
      linear_combination -hbcd
    · rw [Quaternion.imI_mul, Quaternion.imI_neg, Quaternion.imI_one, re_q, imI_q, imJ_q, imK_q]
      ring
    · rw [Quaternion.imJ_mul, Quaternion.imJ_neg, Quaternion.imJ_one, re_q, imI_q, imJ_q, imK_q]
      ring
    · rw [Quaternion.imK_mul, Quaternion.imK_neg, Quaternion.imK_one, re_q, imI_q, imJ_q, imK_q]
      ring
  · intro z w
    ext
    · rw [re_phi, Quaternion.re_mul, re_phi, re_phi, imI_phi, imI_phi, imJ_phi, imJ_phi,
        imK_phi, imK_phi, Complex.mul_re]
      linear_combination z.im * w.im * hbcd
    · rw [imI_phi, Quaternion.imI_mul, re_phi, re_phi, imI_phi, imI_phi, imJ_phi, imJ_phi,
        imK_phi, imK_phi, Complex.mul_im]
      ring
    · rw [imJ_phi, Quaternion.imJ_mul, re_phi, re_phi, imI_phi, imI_phi, imJ_phi, imJ_phi,
        imK_phi, imK_phi, Complex.mul_im]
      ring
    · rw [imK_phi, Quaternion.imK_mul, re_phi, re_phi, imI_phi, imI_phi, imJ_phi, imJ_phi,
        imK_phi, imK_phi, Complex.mul_im]
      ring
  · ext
    · rw [re_phi, Quaternion.re_one, Complex.one_re]
    · rw [imI_phi, Quaternion.imI_one, Complex.one_im, zero_mul]
    · rw [imJ_phi, Quaternion.imJ_one, Complex.one_im, zero_mul]
    · rw [imK_phi, Quaternion.imK_one, Complex.one_im, zero_mul]
  · intro z hz
    have hz2 : z.re ^ 2 + z.im ^ 2 = 1 := by
      have h1 : ‖z‖ ^ 2 = 1 := by rw [hz, one_pow]
      rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at h1
    rw [Quaternion.normSq_def', re_phi, imI_phi, imJ_phi, imK_phi]
    linear_combination hz2 + z.im ^ 2 * hbcd

end OMA.P_mo_179414

/-- Proves `OMA.S_mo_179414.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_179414.main :=
  OMA.P_mo_179414.unit_imag_hom
