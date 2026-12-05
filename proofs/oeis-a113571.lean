import OMAStatements.S_oeis_a113571

open OMA.S_oeis_a113571

private theorem witness : 86021 ∈ firstAt 12 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · unfold dividesPart
    decide
  · intro j
    fin_cases j <;> unfold dividesPart <;> decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a113571.main) := by
  intro h
  have impossible := (h (11 : Fin 14)).2 witness
  change 86021 ≤ 6617 at impossible
  omega
