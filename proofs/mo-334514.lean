import OMAStatements.S_mo_334514

private theorem cancel {A : Type} [Group A] {a b c : A} (h : a * b = a * c) : b = c :=
  mul_left_cancel h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334514.main) := by
  intro h
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨G, law⟩ := h 2
  have eqn : @Mul.mul _ G.toMul (-1 : PadicInt 2) 0 = @Mul.mul _ G.toMul (-1 : PadicInt 2) 1 := by
    rw [law, law]
    ring
  exact zero_ne_one (@cancel _ G _ _ _ eqn)
