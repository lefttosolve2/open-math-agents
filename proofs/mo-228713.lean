import OMAStatements.S_mo_228713

-- Problem: mo-228713
-- Upstream: formal-conjectures statements/mo-228713.lean (declaration OMA.S_mo_228713.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. 2 generates the units of ZMod 5: f 2 = f 4 = f 3 = f 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_228713.main := by
  intro f hf x hx
  have h2 : f 2 = f 1 := by
    have h := hf 1
    rwa [show (2 : ZMod 5) * 1 = 2 by decide] at h
  have h4 : f 4 = f 1 := by
    have h := hf 2
    rw [show (2 : ZMod 5) * 2 = 4 by decide] at h
    rw [h, h2]
  have h3 : f 3 = f 1 := by
    have h := hf 4
    rw [show (2 : ZMod 5) * 4 = 3 by decide] at h
    rw [h, h4]
  fin_cases x
  · exact absurd rfl hx
  · rfl
  · exact h2
  · exact h3
  · exact h4
