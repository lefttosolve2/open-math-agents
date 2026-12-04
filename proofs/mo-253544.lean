import OMAStatements.S_mo_253544
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_253544.main := by
  intro a
  have hfun : (fun t : ℝ => Complex.exp (Complex.I * (a : ℂ) * t) * Complex.exp (-(t : ℂ) ^ 2)) =
      fun t : ℝ => Complex.exp ((-1 : ℂ) * (t : ℂ) ^ 2 + (Complex.I * (a : ℂ)) * t + 0) := by
    ext t
    rw [← Complex.exp_add]
    congr 1; ring
  rw [hfun]
  have h := integral_cexp_quadratic (b := (-1 : ℂ)) (c := Complex.I * (a : ℂ)) (d := 0) (by norm_num)
  have h1 : (Real.pi : ℂ) / -(-1 : ℂ) = (Real.pi : ℂ) := by norm_num
  have h2 : (0 : ℂ) - (Complex.I * (a : ℂ)) ^ 2 / (4 * (-1 : ℂ)) = -(a : ℂ) ^ 2 / 4 := by
    rw [mul_pow, Complex.I_sq]; ring
  rw [h1, h2] at h
  simpa using h
