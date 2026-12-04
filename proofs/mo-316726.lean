import OMAStatements.S_mo_316726

-- Problem: mo-316726
-- Upstream: formal-conjectures statements/mo-316726.lean (declaration OMA.S_mo_316726.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Cancel the nonzero u; an idempotent of C is 0 or 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_316726.main := by
  refine ⟨fun l m => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨u, v, hu, hv, hvu, h⟩
    rw [hvu] at h
    exact mul_left_cancel₀ hu (h.trans (mul_comm m u))
  · rintro rfl
    exact ⟨1, 1, one_ne_zero, one_ne_zero, rfl, by ring⟩
  · intro l u v hvu _ hu _
    rw [hvu]
    have h0 : u * (u - 1) = 0 := by linear_combination hu
    rcases mul_eq_zero.mp h0 with h | h
    · exact Or.inl ⟨h, h⟩
    · exact Or.inr ⟨sub_eq_zero.mp h, sub_eq_zero.mp h⟩
