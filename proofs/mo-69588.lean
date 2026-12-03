import OMAStatements.S_mo_69588

-- Problem: mo-69588
-- Upstream: formal-conjectures statements/mo-69588.lean (declaration OMA.S_mo_69588.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. x and arctan x have the same sign, and J <= 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_69588.main := by
  intro J x hJ
  constructor
  · intro h
    rcases lt_trichotomy x 0 with hx | hx | hx
    · have ha : Real.arctan x < 0 := by
        rw [← Real.arctan_zero]
        exact Real.arctan_strictMono hx
      nlinarith
    · exact hx
    · have ha : 0 < Real.arctan x := by
        rw [← Real.arctan_zero]
        exact Real.arctan_strictMono hx
      nlinarith
  · rintro rfl
    simp
