import OMAStatements.S_mo_190770

theorem OMA.solution : type_of% @OMA.S_mo_190770.main := by
  constructor
  · intro g h
    have hsign : Equiv.Perm.sign (g * h * g⁻¹ * h⁻¹) = 1 := by
      simp [map_mul, map_inv, mul_comm, mul_left_comm]
    intro hord
    -- An element of S_3 of order 2 has sign -1 (it is a transposition)
    have h1 : ∀ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = 1 → σ ^ 2 ≠ 1 ∨ σ = 1 := by
      decide
    have hsq : (g * h * g⁻¹ * h⁻¹) ^ 2 = 1 := by
      rw [← hord]; exact pow_orderOf_eq_one _
    rcases h1 (g * h * g⁻¹ * h⁻¹) hsign with hne | heq1
    · exact hne hsq
    · rw [heq1, orderOf_one] at hord
      exact absurd hord (by decide)
  · intro σ
    constructor
    · rintro ⟨g, h, rfl⟩
      simp [map_mul, map_inv, mul_comm, mul_left_comm]
    · intro hsign
      have hcomm : ∀ τ : Equiv.Perm (Fin 3), Equiv.Perm.sign τ = 1 →
          ∃ g h : Equiv.Perm (Fin 3), τ = g * h * g⁻¹ * h⁻¹ := by
        decide
      exact hcomm σ hsign
