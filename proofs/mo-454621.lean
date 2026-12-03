import OMAStatements.S_mo_454621

namespace OMA.P_mo_454621
open OMA.S_mo_454621

theorem solution : let t : ℝ := Real.sqrt 2 - 1
  0 < t ∧ t < 1 ∧ t = 1/(2+t) ∧ 1+t = Real.sqrt 2 := by
  dsimp only
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hgt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt : Real.sqrt 2 < 2 := by
    have : (2 : ℝ) = Real.sqrt 4 := by norm_num
    rw [this]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨by linarith, by linarith, ?_, by ring⟩
  have hne : 2 + (Real.sqrt 2 - 1) ≠ 0 := by linarith
  rw [eq_div_iff hne]
  nlinarith [hsq]

end OMA.P_mo_454621

theorem OMA.solution : type_of% @OMA.S_mo_454621.main := OMA.P_mo_454621.solution
