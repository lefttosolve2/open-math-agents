import OMAStatements.S_mo_455320

open OMA.S_mo_455320

theorem OMA.solution : type_of% @OMA.S_mo_455320.main := by
  refine ⟨StateT Bool Id, inferInstance, inferInstance, Unit, Unit,
    fun _ s => ((), !s), ?_, ?_⟩
  · intro C S T h
    funext b
    cases b
    apply funext
    intro s
    have e := congrArg (fun f : Unit → StateT Bool Id C => (f ()).run (!s)) h
    change (S ()).run (!(!s)) = (T ()).run (!(!s)) at e
    cases s <;> exact e
  · intro h
    obtain ⟨a, ha⟩ := h ()
    have e := congrArg (fun f : StateT Bool Id Unit => (f.run false).2) ha
    change true = false at e
    contradiction
