import OMAStatements.S_mo_362193

-- Problem: reciprocity criteria for 2 with n = 3, 4 (finite check, p < 500)
-- Upstream: formal-conjectures statements/mo-362193.lean:0 (declaration OMA.S_mo_362193.main)
-- Credit: @borkchop (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_362193.main := by
  have bnd : ∀ c p : ℕ, 0 < c → p < 500 →
      ((∃ x y : ℕ, p = x ^ 2 + c * y ^ 2) ↔ ∃ x < 23, ∃ y < 23, p = x ^ 2 + c * y ^ 2) := by
    intro c p hc hp
    constructor
    · rintro ⟨x, y, h⟩
      refine ⟨x, ?_, y, ?_, h⟩ <;> nlinarith
    · rintro ⟨x, -, y, -, h⟩
      exact ⟨x, y, h⟩
  refine ⟨fun p hp hpr h3 => ?_, fun p hp hpr h4 => ?_⟩ <;>
    rw [bnd _ _ (by norm_num) hp] <;> interval_cases p <;>
    first | omega | (exfalso; norm_num at hpr; done) | decide
