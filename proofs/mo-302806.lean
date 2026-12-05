import OMAStatements.S_mo_302806

theorem OMA.solution : type_of% @OMA.S_mo_302806.main := by
  intro t s x y
  refine ⟨?_, ?_, ?_⟩
  · calc
      (Real.cosh t * x + Real.sinh t * y) ^ 2 -
          (Real.sinh t * x + Real.cosh t * y) ^ 2 =
          (Real.cosh t ^ 2 - Real.sinh t ^ 2) * (x ^ 2 - y ^ 2) := by ring
      _ = x ^ 2 - y ^ 2 := by rw [Real.cosh_sq_sub_sinh_sq, one_mul]
  · rw [Real.cosh_add, Real.sinh_add]
    ring
  · rw [Real.sinh_add, Real.cosh_add]
    ring
