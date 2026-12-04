import OMAStatements.S_mo_26250

theorem OMA.solution : type_of% @OMA.S_mo_26250.main := by
  intro G A _ _ a t φ h
  constructor
  · rw [h]
    simp [pow_two]
  · have hc : φ a = (φ a)⁻¹ := by
      have hh := congrArg φ h
      simp only [map_mul, map_inv] at hh
      simpa [mul_comm, mul_left_comm, mul_assoc] using hh
    calc
      φ (a^2) = φ a * φ a := by simp [pow_two]
      _ = (φ a)⁻¹ * φ a := congrArg (fun z => z * φ a) hc
      _ = 1 := by simp