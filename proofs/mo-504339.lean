import OMAStatements.S_mo_504339

open CategoryTheory CategoryTheory.Functor

theorem OMA.solution : type_of% @OMA.S_mo_504339.main := by
  intro C _
  refine ⟨(NatIso.ofComponents (fun F => yonedaOpCompYonedaObj F) ?_).symm⟩
  intro F G f
  ext X a
  rfl
