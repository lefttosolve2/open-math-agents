import OMAStatements.S_mo_261406

open OMA.S_mo_261406 in
theorem OMA.solution : type_of% @OMA.S_mo_261406.main := by
  refine ⟨fun a b h => congrFun h 2, ?_, ?_, ?_⟩
  · intro k; simp [pair, root]
  · intro k x y; simp [pair, root, reflect]; ring
  · intro k x; funext i; fin_cases i <;> simp [reflect, pair, root] <;> ring
