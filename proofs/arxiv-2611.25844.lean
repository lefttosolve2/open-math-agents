import OMAStatements.S_arxiv_2611_25844
import Mathlib

-- Problem: Polynomial spaces are locally Paley-Wiener: local spectral geometry, sampling, and interpolation
-- Upstream: formal-conjectures statements/arxiv-2611.25844.lean:0 (declaration OMA.S_arxiv_2611_25844.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_25844.main := by
  intro x z hx
  have hx2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsq : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hx2
  set R : ℝ := OMA.S_arxiv_2611_25844.radius x with hRdef
  have hR : 0 < R := by rw [hRdef]; unfold OMA.S_arxiv_2611_25844.radius; positivity
  have hzR : z / Real.sqrt (1 - x ^ 2) = z * R := by
    rw [hRdef]; unfold OMA.S_arxiv_2611_25844.radius; field_simp
  rw [hzR]
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  by_cases hz : z = 0
  · subst hz
    simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, intervalIntegral.integral_const,
      mul_one, Real.sinc_zero, Complex.ofReal_one, Complex.real_smul]
    push_cast
    field_simp
    ring
  · have hint : (∫ ξ in -R..R, Complex.exp ((z * ξ : ℝ) * Complex.I)) =
        ∫ ξ in -R..R, Complex.exp ((z * Complex.I) * (ξ : ℂ)) := by
      congr 1
      funext ξ
      push_cast
      ring_nf
    have hc : (z : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hz) Complex.I_ne_zero
    rw [hint, integral_exp_mul_complex hc, Real.sinc_of_ne_zero (mul_ne_zero hz hR.ne')]
    have e1 : Complex.exp ((z : ℂ) * Complex.I * (R : ℂ)) =
        Complex.cos ((z * R : ℝ) : ℂ) + Complex.sin ((z * R : ℝ) : ℂ) * Complex.I := by
      rw [← Complex.exp_mul_I]; push_cast; ring_nf
    have e2 : Complex.exp ((z : ℂ) * Complex.I * ((-R : ℝ) : ℂ)) =
        Complex.cos ((z * R : ℝ) : ℂ) - Complex.sin ((z * R : ℝ) : ℂ) * Complex.I := by
      have : (z : ℂ) * Complex.I * ((-R : ℝ) : ℂ) = (-((z * R : ℝ) : ℂ)) * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring
    rw [e1, e2]
    have hz' : (z : ℂ) ≠ 0 := by exact_mod_cast hz
    push_cast
    rw [← Complex.ofReal_sin] at *
    field_simp
    ring_nf

