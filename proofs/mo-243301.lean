import OMAStatements.S_mo_243301
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_243301.main := by
  intro lam u₀
  refine ⟨by simp, ?_, ?_⟩
  · intro t
    have h1 : HasDerivAt (fun s : ℝ => Complex.I * lam * (s : ℂ)) (Complex.I * lam * 1) t := by
      exact (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul _ |>.congr_deriv (by simp)
    have h2 := (h1.cexp).mul_const u₀
    rw [show Complex.I * lam * (Complex.exp (Complex.I * lam * t) * u₀) =
      Complex.exp (Complex.I * lam * t) * (Complex.I * lam * 1) * u₀ by ring]
    exact h2
  · intro t
    have : Complex.I * lam * (t : ℂ) = ((lam * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [norm_mul, this, Complex.norm_exp_ofReal_mul_I, one_mul]
