import OMAStatements.S_mo_76136
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_76136.main := by
  intro ω
  have hre : (0 : ℝ) < (1 : ℂ).re := by norm_num
  have hquad := integral_cexp_quadratic hre (c := Complex.I * (ω : ℂ)) (d := 0)
  have hlhs : (fun t : ℝ => Complex.exp (Complex.I * (ω : ℂ) * t) * Complex.exp (-(1 : ℂ) * t ^ 2)) =
      (fun t : ℝ => Complex.exp (-(1 : ℂ) * (t : ℂ) ^ 2 + Complex.I * (ω : ℂ) * (t : ℂ) + 0)) := by
    ext t
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hlhs, hquad]
  congr 1
  congr 1
  have hI : (Complex.I * (ω : ℂ)) ^ 2 = -((ω : ℂ) ^ 2) := by
    rw [mul_pow, Complex.I_sq]
    ring
  rw [hI, add_zero]
  ring
