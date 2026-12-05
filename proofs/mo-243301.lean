import OMAStatements.S_mo_243301
open OMA.S_mo_243301
namespace OMAAux_S_mo_243301

theorem main_aux : ∀ (lambda : ℝ) (u₀ : ℂ),
    Complex.exp (Complex.I * lambda * (0 : ℂ)) * u₀ = u₀ ∧
    (∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * lambda * s) * u₀)
      (Complex.I * lambda * (Complex.exp (Complex.I * lambda * t) * u₀)) t) ∧
    (∀ t : ℝ, ‖Complex.exp (Complex.I * lambda * t) * u₀‖ = ‖u₀‖)  := by
  intro l u
  refine ⟨by simp, fun t => ?_, fun t => ?_⟩
  · have h1 : HasDerivAt (fun s : ℝ => Complex.I * (l:ℂ) * (s:ℂ)) (Complex.I * l) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_mul (Complex.I * (l:ℂ))
    have h2 := (h1.cexp).mul_const u
    exact h2.congr_deriv (by ring)
  · rw [norm_mul]
    have : Complex.I * (l:ℂ) * (t:ℂ) = ((l * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I, one_mul]
end OMAAux_S_mo_243301

theorem OMA.solution : type_of% @OMA.S_mo_243301.main := by exact @OMAAux_S_mo_243301.main_aux
