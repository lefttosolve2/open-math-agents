import OMAStatements.S_mo_250671

theorem OMA.solution : type_of% @OMA.S_mo_250671.main := by
  intro a b c
  have hsq : ∀ x : ZMod 4, x ^ 2 = 0 ∨ x ^ 2 = 1 := by decide
  have hzero : ((4 * a * c : ℤ) : ZMod 4) = 0 := by
    have h4 : (4 : ZMod 4) = 0 := by decide
    calc ((4 * a * c : ℤ) : ZMod 4) = (4 : ZMod 4) * (a : ZMod 4) * (c : ZMod 4) := by push_cast; ring
      _ = 0 := by rw [h4]; simp
  have hcast : ((b ^ 2 - 4 * a * c : ℤ) : ZMod 4) = (b : ZMod 4) ^ 2 := by
    rw [Int.cast_sub, Int.cast_pow, hzero, sub_zero]
  rw [hcast]
  exact hsq (b : ZMod 4)
