import OMAStatements.S_mo_405671

open OMA.S_mo_405671

theorem OMA.solution : type_of% @OMA.S_mo_405671.main := by
  classical
  refine ⟨fun _ => equationBits (0 : MvPolynomial (Fin 0) ℤ) +
    equationBits (1 : MvPolynomial (Fin 0) ℤ), ?_⟩
  intro lastState P _
  by_cases h : ∃ (x : ℤ) (fuel : ℕ), result P x fuel = some true
  · refine ⟨0, 0, ?_, ?_⟩
    · exact Nat.le_add_right _ _
    · constructor
      · exact fun _ => h
      · intro _
        exact ⟨fun _ => 0, by simp⟩
  · refine ⟨0, 1, ?_, ?_⟩
    · exact Nat.le_add_left _ _
    · constructor
      · rintro ⟨assignment, heval⟩
        simp at heval
      · intro ha
        exact (h ha).elim
