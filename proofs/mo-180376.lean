import OMAStatements.S_mo_180376

-- Problem: a two-sided semidirect product of commutative monoids (MathOverflow 180376)
-- Credit: @yhay81
-- Direct computation with smul_add, mul_smul, smul_zero, one_smul and commutativity.

open OMA.S_mo_180376

theorem OMA.solution : type_of% @OMA.S_mo_180376.main := by
  intro M₁ M₂ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩
    simp only [op, smul_add, smul_smul, Prod.mk.injEq]
    refine ⟨?_, mul_assoc x y z⟩
    rw [mul_comm z y, mul_comm z x, add_assoc]
  · rintro ⟨a, x⟩ ⟨b, y⟩
    simp only [op, Prod.mk.injEq]
    exact ⟨add_comm _ _, mul_comm x y⟩
  · rintro ⟨a, x⟩
    simp [op]
