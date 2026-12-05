import OMAStatements.S_mo_176020

-- Problem: mo-176020
-- Upstream: formal-conjectures statements/mo-176020.lean (declaration OMA.S_mo_176020.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Coordinates u, ut, ut^2: derivatives of linear maps at 0; u * ut^2 = (ut)^2; a = (z-y)/2, b = x-z, c = (y+z)/2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_176020.main := by
  refine ⟨fun t => ⟨?_, ?_, ?_, ?_⟩, fun u t => ?_, fun x y z => ⟨(z - y) / 2, x - z, (y + z) / 2, by ring, by ring, by ring⟩⟩
  · funext i; fin_cases i <;> simp [OMA.S_mo_176020.F]
  · simpa [OMA.S_mo_176020.F] using hasDerivAt_id' (0 : ℂ)
  · simpa [OMA.S_mo_176020.F] using hasDerivAt_mul_const (x := (0 : ℂ)) t
  · simpa [OMA.S_mo_176020.F] using hasDerivAt_mul_const (x := (0 : ℂ)) (t ^ 2)
  · simp [OMA.S_mo_176020.F]; ring
