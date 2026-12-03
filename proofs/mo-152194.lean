import OMAStatements.S_mo_152194

theorem OMA.solution : type_of% @OMA.S_mo_152194.main := by
  intro a ha
  refine ⟨?_, ⟨1, by decide, by simp⟩, ?_⟩
  · intro k hk
    have hi : (1:ℤ) ≤ |k| := by have := abs_pos.mpr hk; omega
    have hr : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast hi
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_right hr (abs_nonneg a)
  · field_simp [abs_ne_zero.mpr ha]
