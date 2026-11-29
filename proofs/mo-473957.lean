import OMAStatements.S_mo_473957

open OMA.S_mo_473957

theorem OMA.solution : type_of% @OMA.S_mo_473957.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i
    all_goals
      refine ⟨?_, ?_, ?_, ?_⟩
      · norm_num [normal]
      · norm_num [normal, vertex, signedDistance]
      · norm_num [normal, vertex, signedDistance, Fin.val_add]
      · intro j
        fin_cases j <;> norm_num [normal, vertex, signedDistance]
  · norm_num [lengthSq, vertex]
  · intro i p
    rcases p with ⟨x,y⟩
    fin_cases i <;> norm_num [onBisector, signedDistance, normal, Fin.val_add] <;>
      constructor <;> rintro ⟨hx,hy⟩ <;> constructor <;> linarith