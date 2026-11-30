import OMAStatements.S_mo_267862

theorem OMA.solution : type_of% @OMA.S_mo_267862.main := by
  let w : Equiv.Perm (Fin 3) :=
    { toFun := ![1, 2, 0]
      invFun := ![2, 0, 1]
      left_inv := by decide
      right_inv := by decide }
  let X : OMA.S_mo_267862.M := !![1, 0, 0; 0, 1, 1; 0, 0, 1]
  let Y : OMA.S_mo_267862.M := !![1, 1, 0; 0, 1, 0; 0, 0, 1]
  refine ⟨w, X, Y, Y, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · exact ⟨fun i => by fin_cases i <;> decide, fun i j h => by fin_cases i <;> fin_cases j <;> simp_all [X]⟩
    · exact ⟨fun i => by fin_cases i <;> decide, fun i j h => by fin_cases i <;> fin_cases j <;> simp_all [X, w]⟩
  · exact ⟨fun i => by fin_cases i <;> decide, fun i j h => by fin_cases i <;> fin_cases j <;> simp_all [Y]⟩
  · decide
  · decide
  · intro h
    have h21 : (Y * X * Y) (w 2) (w 1) = 0 := h.2.2 2 1 (by decide)
    have hne : (Y * X * Y) (w 2) (w 1) ≠ 0 := by decide
    exact hne h21
