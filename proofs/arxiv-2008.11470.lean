import OMAStatements.S_arxiv_2008_11470
import Mathlib

/-!
`∫_{-1}^{1} e^{i π z r} dr = 2 sin(π z) / (π z)` for `z ≠ 0` (and `= 2` for `z = 0`).

With `c = i π z ≠ 0`, the antiderivative of `e^{c r}` is `e^{c r}/c`, so the integral is
`(e^{c} - e^{-c})/c = (e^{iπz} - e^{-iπz})/(iπz) = 2 sin(πz)/(πz)`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_11470.main := by
  intro z
  by_cases hz : z = 0
  · -- The integrand is identically `1`.
    subst hz; simp
  · rw [if_neg hz]
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hc : Complex.I * (Real.pi : ℂ) * z ≠ 0 := by
      simp [Complex.I_ne_zero, hpi, hz]
    -- Evaluate the integral with the exponential antiderivative.
    rw [integral_exp_mul_complex hc]
    push_cast
    -- `e^{iw} - e^{-iw} = 2 i sin w`.
    have hsin : Complex.exp (Complex.I * (Real.pi : ℂ) * z * 1) -
        Complex.exp (Complex.I * (Real.pi : ℂ) * z * -1) =
        2 * Complex.I * Complex.sin ((Real.pi : ℂ) * z) := by
      rw [Complex.sin]
      have e1 : Complex.I * (Real.pi : ℂ) * z * 1 = (Real.pi : ℂ) * z * Complex.I := by ring
      have e2 : Complex.I * (Real.pi : ℂ) * z * -1 = -((Real.pi : ℂ) * z) * Complex.I := by ring
      rw [e1, e2]
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hsin]
    field_simp
