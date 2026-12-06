import OMAStatements.S_mo_250671

theorem OMA.solution : type_of% @OMA.S_mo_250671.main := by
  intro a b c
  have h4 : (4 : ZMod 4) = 0 := rfl
  have hmod : ((b ^ 2 - 4 * a * c : ℤ) : ZMod 4) = (b : ZMod 4) ^ 2 := by
    push_cast
    rw [h4, zero_mul, zero_mul, sub_zero]
  rw [hmod]
  exact (by decide : ∀ x : ZMod 4, x ^ 2 = 0 ∨ x ^ 2 = 1) (b : ZMod 4)
