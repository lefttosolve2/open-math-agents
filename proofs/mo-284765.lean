import OMAStatements.S_mo_284765

theorem OMA.solution : type_of% @OMA.S_mo_284765.main := by
  intro a b R n ha hb
  have ha_pow : ‖a ^ n‖ ≤ R ^ n := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg a) ha n
  have hb_pow : ‖b ^ n‖ ≤ R ^ n := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg b) hb n
  calc
    ‖a ^ n + b ^ n‖ ≤ ‖a ^ n‖ + ‖b ^ n‖ := norm_add_le _ _
    _ ≤ R ^ n + R ^ n := add_le_add ha_pow hb_pow
    _ = 2 * R ^ n := by ring
