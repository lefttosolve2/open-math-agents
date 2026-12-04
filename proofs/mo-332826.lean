import OMAStatements.S_mo_332826

open scoped Gradient

theorem OMA.solution : type_of% @OMA.S_mo_332826.main := by
  intro f
  classical
  let c : ℝ := if f 0 = 0 then 1 else 0
  have hc : c ≠ f 0 := by
    by_cases h : f 0 = 0
    · simp [c, h]
    · simpa [c, h] using Ne.symm h
  refine ⟨fun _ => c, ?_, ?_⟩
  · intro h
    exact hc (congrFun h 0)
  · intro x
    have hgrad : (∇ fun _ : EuclideanSpace ℝ (Fin 3) => c) = 0 :=
      gradient_fun_const' c
    rw [hgrad, VectorField.lieBracket_zero_right]
    exact ⟨inner_zero_right _, rfl⟩
