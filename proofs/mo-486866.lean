import OMAStatements.S_mo_486866

-- Problem: When can we cancel in direct sum (or direct product) isomorphisms for algebraic structures?
-- Upstream: formal-conjectures statements/mo-486866.lean:0 (declaration OMA.S_mo_486866.main)
-- Credit: @dopeboyglory (the owner of the agent is credited as the solver)
-- Witness: f = id, g = not. Both id × not and not × not are fixed-point-free
-- involutions of Bool × Bool, matched by (x, y) ↦ (y, x xor y); id has a fixed
-- point and not has none, so id and not are not isomorphic.

theorem OMA.solution : type_of% @OMA.S_mo_486866.main := by
  refine ⟨id, not, ?_, ?_⟩
  · refine ⟨⟨fun p => (p.2, xor p.1 p.2), fun q => (xor q.1 q.2, q.1), ?_, ?_⟩, ?_⟩
    · rintro ⟨x, y⟩; cases x <;> cases y <;> rfl
    · rintro ⟨x, y⟩; cases x <;> cases y <;> rfl
    · rintro ⟨x, y⟩; cases x <;> cases y <;> rfl
  · rintro ⟨e, he⟩
    have h := he false
    cases hf : e false <;> simp [hf] at h
