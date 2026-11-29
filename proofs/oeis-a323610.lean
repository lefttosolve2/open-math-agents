import OMAStatements.S_oeis_a323610

namespace OMA.P_oeis_a323610

open OMA.S_oeis_a323610

theorem boyd : IsPowerful 5 48 := by
  refine ⟨{1, 2, 7, 10, 11, 12, 13, 14, 16, 17, 21, 22, 27, 28, 32, 33, 35, 36, 37, 38, 39,
    42, 47, 48}, by decide, ?_⟩
  intro j hj
  interval_cases j <;> decide

end OMA.P_oeis_a323610

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a323610.main) := fun h =>
  h.2 48 (by norm_num) (by norm_num) OMA.P_oeis_a323610.boyd
