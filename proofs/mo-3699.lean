import OMAStatements.S_mo_3699

theorem OMA.solution : type_of% @OMA.S_mo_3699.main := by
  intro θ φ hθ
  constructor
  · have h := Real.cos_le_one (φ - θ)
    rw [Real.cos_sub] at h
    apply (le_div_iff₀ hθ).2
    calc
      (Real.cos φ + Real.sin φ * (Real.sin θ / Real.cos θ)) * Real.cos θ =
          Real.cos φ * Real.cos θ + Real.sin φ * Real.sin θ := by
        field_simp
      _ ≤ 1 := h
  · intro hφ
    apply (eq_div_iff (ne_of_gt hφ)).2
    calc
      (Real.cos φ + Real.sin φ * (Real.sin φ / Real.cos φ)) * Real.cos φ =
          Real.sin φ ^ 2 + Real.cos φ ^ 2 := by
        field_simp
        ring
      _ = 1 := Real.sin_sq_add_cos_sq φ
