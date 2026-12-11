import OMAStatements.S_mo_404284

open OMA.S_mo_404284

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_404284.main := by
  have h₀ : ∀ x : Equiv.Perm (Fin 3),
      conv (barr 3) (conv (barr 3 - delta 2) (barr 3 - delta 6)) x = 0 := by
    decide
  have h₁ : conv (barr 3 - delta 2) (barr 3 - delta 6) (1 : Equiv.Perm (Fin 3)) ≠ 0 := by
    decide
  have h₂ : conv (barr 3) (barr 3 - delta 6) (1 : Equiv.Perm (Fin 3)) ≠ 0 := by
    decide
  have h₃ : conv (barr 3) (barr 3 - delta 2) (1 : Equiv.Perm (Fin 3)) ≠ 0 := by
    decide
  refine ⟨funext h₀, ?_, ?_, ?_⟩
  · intro h
    exact h₁ (congrFun h 1)
  · intro h
    exact h₂ (congrFun h 1)
  · intro h
    exact h₃ (congrFun h 1)
