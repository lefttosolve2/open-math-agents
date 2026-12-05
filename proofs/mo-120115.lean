import OMAStatements.S_mo_120115

namespace OMA.P_mo_120115

open MeasureTheory Set

theorem solution : type_of% @OMA.S_mo_120115.main := by
  constructor
  · simp [Real.volume_Ioc]
  · have h := integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := (1 : ℝ)) (by norm_num) (by norm_num)
    have hfun' : EqOn (fun t : ℝ => (1 : ℝ) / t ^ 2) (fun t => t ^ (-2 : ℝ)) (Ioi 1) := by
      intro t ht
      dsimp only
      rw [one_div, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (le_trans zero_le_one (le_of_lt ht)), Real.rpow_natCast]
    rw [setIntegral_congr_fun measurableSet_Ioi hfun', h]
    norm_num

end OMA.P_mo_120115

theorem OMA.solution : type_of% @OMA.S_mo_120115.main :=
  OMA.P_mo_120115.solution
