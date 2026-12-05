import OMAStatements.S_mo_152194

-- Problem: mo-152194
-- Upstream: formal-conjectures statements/mo-152194.lean (declaration OMA.S_mo_152194.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. |k| >= 1 for nonzero integers k.
-/

theorem OMA.solution : type_of% @OMA.S_mo_152194.main := by
  intro a ha
  have ha' : |a| ≠ 0 := abs_ne_zero.mpr ha
  refine ⟨fun k hk => ?_, ⟨1, one_ne_zero, by simp⟩, by rw [div_right_comm, div_self ha']⟩
  have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  rw [abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg a) h1
