import OMAStatements.S_mo_153627

theorem OMA.solution : type_of% @OMA.S_mo_153627.main := fun p =>
  have h : ∀ v : Option _ → ℕ, p (v ∘ some) = (v none : ℤ) ↔ (p.map some - .proj none) v = 0 := by simp [sub_eq_zero]
  ⟨_, h, .of_no_dummies _ _ h⟩
