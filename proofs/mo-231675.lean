import OMAStatements.S_mo_231675

-- Adapted from the Apache-2.0 open batch PR #185578 by xor2k.

theorem OMA.solution : type_of% @OMA.S_mo_231675.main := by
  intro d t hd
  constructor
  · intro x
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    rw [div_le_iff₀ hdR]
    exact_mod_cast (show (x : ℝ) ≤ (t : ℝ) * (d : ℝ) ↔ x ≤ d * t by
      rw [mul_comm]; exact_mod_cast Iff.rfl)
  · simp [Nat.card_Icc]
