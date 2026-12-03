import OMAStatements.S_mo_253544

namespace OMA.P_mo_253544

open MeasureTheory

theorem solution : type_of% @OMA.S_mo_253544.main := by
  intro a
  have hfun : (fun t : ℝ => Complex.exp (Complex.I * (a : ℂ) * t) * Complex.exp (-(t : ℂ) ^ 2)) =
      fun t : ℝ => Complex.exp ((-1 : ℂ) * (t : ℂ) ^ 2 + (Complex.I * (a : ℂ)) * (t : ℂ) + 0) := by
    funext t
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hfun, integral_cexp_quadratic (by norm_num : (-1 : ℂ).re < 0)]
  simp only [neg_neg, div_one, zero_sub]
  congr 2
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [mul_pow, hI2]
  ring

end OMA.P_mo_253544

theorem OMA.solution : type_of% @OMA.S_mo_253544.main :=
  OMA.P_mo_253544.solution
