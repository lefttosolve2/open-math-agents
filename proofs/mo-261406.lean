import OMAStatements.S_mo_261406

-- Problem: mo-261406
-- Upstream: formal-conjectures statements/mo-261406.lean (declaration OMA.S_mo_261406.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Unfold the pairing: root has square 2, and the reflection x - <x,r> r preserves the form and is an involution (ring).
-/

theorem OMA.solution : type_of% @OMA.S_mo_261406.main := by
  refine ⟨fun k k' h => ?_, fun k => ?_, fun k x y => ?_, fun k x => ?_⟩
  · have h2 := congrFun h 2
    simpa [OMA.S_mo_261406.root] using h2
  · simp [OMA.S_mo_261406.pair, OMA.S_mo_261406.root] <;> ring
  · simp [OMA.S_mo_261406.pair, OMA.S_mo_261406.reflect, OMA.S_mo_261406.root] <;> ring
  · funext i
    fin_cases i <;> simp [OMA.S_mo_261406.reflect, OMA.S_mo_261406.pair, OMA.S_mo_261406.root] <;> ring
