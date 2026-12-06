import OMAStatements.S_mo_284765

theorem OMA.solution : type_of% @OMA.S_mo_284765.main := by
  intro a b R n ha hb
  have h1 : ‖a‖ ^ n ≤ R ^ n := by gcongr
  have h2 : ‖b‖ ^ n ≤ R ^ n := by gcongr
  calc ‖a^n + b^n‖ ≤ ‖a^n‖ + ‖b^n‖ := norm_add_le _ _
    _ = ‖a‖^n + ‖b‖^n := by rw [norm_pow, norm_pow]
    _ ≤ R^n + R^n := add_le_add h1 h2
    _ = 2 * R^n := by ring
