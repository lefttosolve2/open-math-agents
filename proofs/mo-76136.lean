import OMAStatements.S_mo_76136

namespace OMA.P_mo_76136

open OMA.S_mo_76136

theorem solution : ∀ ω : ℝ,
    (∫ t : ℝ, Complex.exp (Complex.I*(ω:ℂ)*t) * Complex.exp (-(1:ℂ)*t^2)) =
      ((Real.pi:ℂ)/(1:ℂ))^(1/2:ℂ) * Complex.exp (-(ω:ℂ)^2/(4*(1:ℂ))) := by
  intro ω
  have heq : (fun t : ℝ => Complex.exp (Complex.I * (ω : ℂ) * t) * Complex.exp (-(1 : ℂ) * t ^ 2)) =
      fun t : ℝ => Complex.exp ((-1 : ℂ) * (t : ℂ) ^ 2 + (Complex.I * (ω : ℂ)) * (t : ℂ) + 0) := by
    ext t
    rw [← Complex.exp_add]
    congr 1; ring
  rw [heq, integral_cexp_quadratic (by norm_num : (-1 : ℂ).re < 0) (Complex.I * (ω : ℂ)) 0]
  congr 1
  · simp
  · congr 1
    rw [mul_pow, Complex.I_sq]
    ring

end OMA.P_mo_76136

theorem OMA.solution : type_of% @OMA.S_mo_76136.main := OMA.P_mo_76136.solution
