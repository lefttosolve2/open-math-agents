import OMAStatements.S_mo_488218

-- Problem: valuation rings dominating a local ring (MathOverflow 488218)
-- Upstream: formal-conjectures statements/mo-488218.lean (declaration OMA.S_mo_488218.main)
-- Credit: @yhay81
-- Zorn's lemma on local subrings ordered by domination gives a maximal one, which is a valuation
-- ring (Mathlib's LocalSubring.exists_le_valuationSubring, Stacks 00IA).

theorem OMA.solution : type_of% @OMA.S_mo_488218.main := by
  intro K _ A _
  obtain ⟨V, h, hl⟩ := LocalSubring.exists_le_valuationSubring (LocalSubring.mk A)
  exact ⟨V, h, hl⟩
