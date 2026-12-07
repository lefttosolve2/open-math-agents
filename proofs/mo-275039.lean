import OMAStatements.S_mo_275039

open Matrix Set Bornology Function

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275039.main) := by
  intro h
  rcases h with ⟨n, instF, instD, instN, A, hA, hOpen, hContract, hNo⟩
  letI : Fintype n := instF
  letI : DecidableEq n := instD
  have hstar : StarConvex ℝ (0 : OMA.S_mo_275039.E n) (Set.univ : Set (OMA.S_mo_275039.E n)) := by
    intro y hy a b ha hb hab
    exact Set.mem_univ _
  have hsymp : OMA.S_mo_275039.IsSymplectomorphism A (Set.univ : Set (OMA.S_mo_275039.E n)) id id := by
    unfold OMA.S_mo_275039.IsSymplectomorphism
    refine ⟨contDiff_id.contDiffOn, contDiff_id.contDiffOn, ?_, ?_⟩
    · exact ⟨fun x _ => rfl, fun y _ => rfl⟩
    · intro x hx
      simp [fderiv_id]
  exact hNo Set.univ (0 : OMA.S_mo_275039.E n) id id isOpen_univ hstar hsymp
