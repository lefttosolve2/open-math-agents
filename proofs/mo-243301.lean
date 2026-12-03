import OMAStatements.S_mo_243301

namespace OMA.P_mo_243301

theorem solution : type_of% @OMA.S_mo_243301.main := by
  intro lambda u₀
  refine ⟨by simp, fun t => ?_, fun t => ?_⟩
  · have hlin : HasDerivAt (fun s : ℝ => Complex.I * (lambda : ℂ) * (s : ℂ))
        (Complex.I * (lambda : ℂ)) t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa using h1.const_mul (Complex.I * (lambda : ℂ))
    have hexp : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (lambda : ℂ) * (s : ℂ)))
        (Complex.exp (Complex.I * (lambda : ℂ) * (t : ℂ)) * (Complex.I * (lambda : ℂ))) t :=
      hlin.cexp
    have hmul := hexp.mul_const u₀
    rwa [show Complex.exp (Complex.I * (lambda : ℂ) * (t : ℂ)) * (Complex.I * (lambda : ℂ)) * u₀ =
        Complex.I * (lambda : ℂ) * (Complex.exp (Complex.I * (lambda : ℂ) * (t : ℂ)) * u₀) by ring] at hmul
  · rw [norm_mul]
    have h1 : ‖Complex.exp (Complex.I * (lambda : ℂ) * (t : ℂ))‖ = 1 := by
      rw [show Complex.I * (lambda : ℂ) * (t : ℂ) = ((lambda * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I (lambda * t)
    rw [h1, one_mul]

end OMA.P_mo_243301

theorem OMA.solution : type_of% @OMA.S_mo_243301.main :=
  OMA.P_mo_243301.solution
