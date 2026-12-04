import OMAStatements.S_mo_245392

-- Problem: Day convolution on the category of copresheaves on the opposite of a monoidal closed category
-- Upstream: formal-conjectures statements/mo-245392.lean:0 (declaration OMA.S_mo_245392.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_245392.main := by
  rintro ⟨G, h⟩
  obtain ⟨e⟩ := h Unit Unit
  have h1 : e.symm (fun _ => (true, ())) = e.symm (fun _ => (false, ())) :=
    funext fun _ => rfl
  have h2 := congrFun (e.symm.injective h1) ()
  simp at h2

