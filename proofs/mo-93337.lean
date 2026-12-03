import OMAStatements.S_mo_93337

theorem OMA.solution : type_of% @OMA.S_mo_93337.main := by
  intro a b c d h₁ h₂
  have hsum : (a * d - b * c) ^ 2 + 4 * (a * b) ^ 2 = 0 := calc
    (a * d - b * c) ^ 2 + 4 * (a * b) ^ 2 =
        (a * d - b * c) ^ 2 + 4 * (a * b) * (c * d) := by rw [← h₁]; ring
    _ = (a * d + b * c) ^ 2 := by ring
    _ = 0 := by rw [h₂] <;> norm_num
  have hzero : (a * d - b * c) ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg (a * b)]) (sq_nonneg _)
  rcases mul_eq_zero.mp (by simpa only [pow_two] using hzero) with h | h <;> exact h
