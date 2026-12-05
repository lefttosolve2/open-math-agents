import OMAStatements.S_arxiv_2611_25844
import Mathlib

lemma OMA.aux (R z : ℝ) (hR : 0 < R) :
    (∫ ξ in -R..R, Complex.exp ((z * ξ : ℝ) * Complex.I)) / (2 * (R : ℂ)) =
      (Real.sinc (z * R) : ℂ) := by
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  by_cases hz : z = 0
  · subst hz
    have h0 : ∀ ξ : ℝ, Complex.exp ((0 * ξ : ℝ) * Complex.I) = 1 := by intro ξ; simp
    simp_rw [h0]
    rw [intervalIntegral.integral_const, zero_mul, Real.sinc_zero, Complex.real_smul]
    push_cast
    field_simp
    ring
  · have hz' : (z : ℂ) ≠ 0 := by exact_mod_cast hz
    have hc : (z : ℂ) * Complex.I ≠ 0 := mul_ne_zero hz' Complex.I_ne_zero
    have h1 : ∀ ξ : ℝ, Complex.exp ((z * ξ : ℝ) * Complex.I) =
        Complex.exp ((z * Complex.I) * ξ) := by
      intro ξ; congr 1; push_cast; ring
    simp_rw [h1]
    rw [integral_exp_mul_complex hc]
    have e1 : (z : ℂ) * Complex.I * (R : ℝ) = ((z * R : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have e2 : (z : ℂ) * Complex.I * ((-R : ℝ) : ℂ) = ((-(z * R) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e1, e2, Complex.exp_mul_I, Complex.exp_mul_I,
      Real.sinc_of_ne_zero (mul_ne_zero hz hR.ne')]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    have hI := Complex.I_ne_zero
    field_simp
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_25844.main := by
  intro x z hx
  have hpos : 0 < 1 - x ^ 2 := by
    have h1 := hx.1
    have h2 := hx.2
    nlinarith
  have hs : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.2 hpos
  have hR : 0 < OMA.S_arxiv_2611_25844.radius x := by
    unfold OMA.S_arxiv_2611_25844.radius
    exact one_div_pos.2 hs
  have h := OMA.aux (OMA.S_arxiv_2611_25844.radius x) z hR
  rw [h]
  congr 2
  unfold OMA.S_arxiv_2611_25844.radius
  ring
