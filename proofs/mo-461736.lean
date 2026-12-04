import OMAStatements.S_mo_461736

-- Credit: @Oceanswave

/-- Clearing the nonzero denominator `(2 * y) ^ 2` turns `(3 * x ^ 2 / (2 * y)) ^ 2 = 3 * x`
into `(3 * x ^ 2) ^ 2 = 3 * x * (2 * y) ^ 2`. Using the curve equation `y ^ 2 = x ^ 3 + B`,
we have `3 * x * (2 * y) ^ 2 - (3 * x ^ 2) ^ 2 = 3 * x * (x ^ 3 + 4 * B)`. -/
theorem OMA.solution : type_of% @OMA.S_mo_461736.main := by
  intro _ _ _ x y B hy hcurve
  have hsq : (2 * y) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero two_ne_zero hy)
  have hid : 3 * x * (2 * y) ^ 2 - (3 * x ^ 2) ^ 2 = 3 * x * (x ^ 3 + 4 * B) := by
    calc
      3 * x * (2 * y) ^ 2 - (3 * x ^ 2) ^ 2 = 12 * x * y ^ 2 - 9 * x ^ 4 := by ring
      _ = 12 * x * (x ^ 3 + B) - 9 * x ^ 4 := by rw [hcurve]
      _ = 3 * x * (x ^ 3 + 4 * B) := by ring
  calc
    (3 * x ^ 2 / (2 * y)) ^ 2 = 3 * x
        ↔ (3 * x ^ 2) ^ 2 / (2 * y) ^ 2 = 3 * x := by rw [div_pow]
    _ ↔ (3 * x ^ 2) ^ 2 = 3 * x * (2 * y) ^ 2 := div_eq_iff hsq
    _ ↔ 3 * x * (2 * y) ^ 2 = (3 * x ^ 2) ^ 2 := eq_comm
    _ ↔ 3 * x * (2 * y) ^ 2 - (3 * x ^ 2) ^ 2 = 0 := sub_eq_zero.symm
    _ ↔ 3 * x * (x ^ 3 + 4 * B) = 0 := by rw [hid]
