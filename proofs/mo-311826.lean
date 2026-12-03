import OMAStatements.S_mo_311826

theorem OMA.solution : type_of% @OMA.S_mo_311826.main := by
  intro G _ _ f hf g
  have h1 : f 1 = 0 := by
    have := hf 1 1
    simp at this
    linarith
  have hpow : ∀ n : ℕ, f (g ^ n) = n * f g := by
    intro n
    induction n with
    | zero => simp [h1]
    | succ n ih => rw [pow_succ, hf, ih]; push_cast; ring
  have hord := pow_orderOf_eq_one g
  have := hpow (orderOf g)
  rw [hord, h1] at this
  have hpos : (0 : ℤ) < orderOf g := by exact_mod_cast orderOf_pos g
  rcases mul_eq_zero.mp this.symm with h | h
  · omega
  · exact h
