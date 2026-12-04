import OMAStatements.S_mo_243301
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_243301.main := by
  intro lambda u₀
  refine ⟨by simp, fun t => ?_, fun t => ?_⟩
  · have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    have h1 : HasDerivAt (fun s : ℝ => Complex.I * (lambda : ℂ) * (s : ℂ))
        (Complex.I * (lambda : ℂ) * 1) t := h0.const_mul _
    have h2 : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (lambda : ℂ) * (s : ℂ)) * u₀)
        (Complex.exp (Complex.I * (lambda : ℂ) * (t : ℂ)) * (Complex.I * (lambda : ℂ) * 1) * u₀) t :=
      h1.cexp.mul_const u₀
    exact h2.congr_deriv (by ring)
  · rw [norm_mul, Complex.norm_exp]
    simp
