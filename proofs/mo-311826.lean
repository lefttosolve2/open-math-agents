import OMAStatements.S_mo_311826

theorem OMA.solution : type_of% @OMA.S_mo_311826.main := by
  intro G _ _ f hf g
  have hf1 : f 1 = 0 := by
    have h := hf 1 1
    rw [mul_one] at h
    omega
  have hpow : ∀ n : ℕ, f (g ^ n) = (n : ℤ) * f g := by
    intro n
    induction n with
    | zero => simp [hf1]
    | succ k ih =>
      rw [pow_succ, hf, ih]
      push_cast; ring
  have hord_pos : 0 < orderOf g := orderOf_pos g
  have h0 : ((orderOf g : ℕ) : ℤ) * f g = 0 := by
    rw [← hpow (orderOf g), pow_orderOf_eq_one, hf1]
  have hne : ((orderOf g : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hord_pos.ne'
  exact (mul_eq_zero.mp h0).resolve_left hne
