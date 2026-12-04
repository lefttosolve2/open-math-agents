import OMAStatements.S_mo_419667
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_419667.main := by
  intro u v h1 h4
  have hs : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [hs] at h4
  rw [Real.sqrt_one] at h1
  have hu : u^2 = 0 := by nlinarith
  have hu0 : u = 0 := by simpa using hu
  subst hu0
  constructor <;> linarith
