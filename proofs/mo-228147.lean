import OMAStatements.S_mo_228147

theorem OMA.solution : type_of% @OMA.S_mo_228147.main := by
  intro K _ r b c x y hr
  have h_left : (r ^ 3 * y) ^ 2 = r ^ 6 * y ^ 2 := by
    ring
  have h_right :
      (r ^ 2 * x) ^ 3 + (r ^ 2) ^ 2 * b * (r ^ 2 * x) + (r ^ 2) ^ 3 * c =
        r ^ 6 * (x ^ 3 + b * x + c) := by
    ring
  rw [h_left, h_right]
  constructor
  · exact mul_left_cancel₀ (pow_ne_zero 6 hr)
  · exact congrArg (fun z : K => r ^ 6 * z)
