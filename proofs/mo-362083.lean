import OMAStatements.S_mo_362083

namespace OMA.P_mo_362083

theorem solution : type_of% @OMA.S_mo_362083.main := by
  have h1 : Real.exp (-Real.log 2) = (1 : ℝ) / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have h2 : Real.exp (-(2 : ℝ) * (Real.exp (-Real.log 2) - 1)) = Real.exp 1 := by
    rw [h1]
    congr 1
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h2, ← Real.exp_add]
  exact Real.exp_injective.ne (by norm_num)

end OMA.P_mo_362083

theorem OMA.solution : type_of% @OMA.S_mo_362083.main :=
  OMA.P_mo_362083.solution
