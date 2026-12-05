import OMAStatements.S_mo_83084

namespace OMA.P_mo_83084

theorem solution : type_of% @OMA.S_mo_83084.main := by
  intro a b c ha hc hle
  have hden_pos : 0 < Real.sqrt a * Real.sqrt c := mul_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hc)
  have hden_sq : (Real.sqrt a * Real.sqrt c) ^ 2 = a * c := by
    rw [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hc.le]
  have hsq_le : (b / (Real.sqrt a * Real.sqrt c)) ^ 2 ≤ 1 := by
    rw [div_pow, hden_sq, div_le_one (mul_pos ha hc)]
    exact hle
  refine ⟨?_, by linarith⟩
  have habs_sq : |b / (Real.sqrt a * Real.sqrt c)| ^ 2 ≤ 1 := by
    rwa [sq_abs]
  nlinarith [abs_nonneg (b / (Real.sqrt a * Real.sqrt c))]

end OMA.P_mo_83084

theorem OMA.solution : type_of% @OMA.S_mo_83084.main :=
  OMA.P_mo_83084.solution
