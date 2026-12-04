import OMAStatements.S_mo_153627

theorem OMA.solution : type_of% @OMA.S_mo_153627.main := by
  intro α p
  let q := p.map some - Poly.proj none
  have h (v : Option α → ℕ) : p (v ∘ some) = (v none : ℤ) ↔ q v = 0 := by
    change _ ↔ p (v ∘ some) - (v none : ℤ) = 0
    exact sub_eq_zero.symm
  exact ⟨q, h, Dioph.of_no_dummies _ q h⟩
