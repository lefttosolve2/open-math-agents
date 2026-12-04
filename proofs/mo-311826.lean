import OMAStatements.S_mo_311826

-- Problem: mo-311826
-- Upstream: formal-conjectures statements/mo-311826.lean (declaration OMA.S_mo_311826.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. f (g^n) = n f g and g^(orderOf g) = 1 with orderOf g > 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_311826.main := by
  intro G _ _ f hf g
  have h1 : f 1 = 0 := by
    have := hf 1 1
    simp only [mul_one] at this
    linarith
  have hpow : ∀ n : ℕ, f (g ^ n) = n * f g := by
    intro n
    induction n with
    | zero => simp [h1]
    | succ n ih => rw [pow_succ, hf, ih]; push_cast; ring
  have ho : 0 < orderOf g := orderOf_pos g
  have h2 := hpow (orderOf g)
  rw [pow_orderOf_eq_one, h1] at h2
  have h3 : (orderOf g : ℤ) ≠ 0 := by exact_mod_cast ho.ne'
  rcases mul_eq_zero.mp h2.symm with h4 | h4
  · exact absurd h4 h3
  · exact h4
