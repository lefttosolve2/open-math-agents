import OMAStatements.S_mo_310901

-- Problem: mo-310901
-- Upstream: formal-conjectures statements/mo-310901.lean (declaration OMA.S_mo_310901.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Doubling is injective; |2 z| <= 2 k iff |z| <= k.
-/

theorem OMA.solution : type_of% @OMA.S_mo_310901.main := by
  intro k
  refine ⟨?_, fun z => ?_⟩
  · rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Int.card_Icc]
    omega
  · rw [Finset.mem_Icc, abs_le]
    omega
