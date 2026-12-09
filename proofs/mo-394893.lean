import OMAStatements.S_mo_394893

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_394893.main := by
  let L : Fin 3 → Fin 2 → ℝ := fun θ x =>
    if θ.val = 0 then (if x.val = 0 then 0 else 4)
    else if θ.val = 1 then (if x.val = 0 then 4 else 0)
    else 1
  let c : Fin 2 → Fin 3 := fun x => if x.val = 0 then 0 else 1
  refine ⟨L, ⟨2, by decide⟩, c, ?_, ?_, ?_, ?_, ?_⟩
  · grind
  · intro θ h
    fin_cases θ
    · norm_num [L, Fin.sum_univ_two]
    · norm_num [L, Fin.sum_univ_two]
    · grind
  · grind
  · grind
  · aesop
