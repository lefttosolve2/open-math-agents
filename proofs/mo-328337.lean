import OMAStatements.S_mo_328337

namespace OMA.P_mo_328337

open OMA.S_mo_328337

theorem solution : type_of% @OMA.S_mo_328337.main := by
  intro R _ σ a x y
  refine ⟨?_, ?_, ?_⟩
  · simp only [D, map_add, mul_add, add_mul]
    abel
  · simp only [D, map_mul, mul_sub, sub_mul, mul_assoc]
    abel
  · simp [D]

end OMA.P_mo_328337

theorem OMA.solution : type_of% @OMA.S_mo_328337.main :=
  OMA.P_mo_328337.solution
