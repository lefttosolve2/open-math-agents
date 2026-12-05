import OMAStatements.S_mo_3699

namespace OMA.P_mo_3699

theorem solution : type_of% @OMA.S_mo_3699.main := by
  intro θ φ hθ
  constructor
  · have h1 : (Real.cos φ + Real.sin φ * (Real.sin θ / Real.cos θ)) * Real.cos θ =
        Real.cos (φ - θ) := by
      rw [Real.cos_sub]
      field_simp [hθ.ne']
    have hle : Real.cos (φ - θ) ≤ 1 := Real.cos_le_one (φ - θ)
    rw [le_div_iff₀ hθ, h1]
    exact hle
  · intro hφ
    field_simp [hφ.ne']
    have hsc := Real.sin_sq_add_cos_sq φ
    nlinarith

end OMA.P_mo_3699

theorem OMA.solution : type_of% @OMA.S_mo_3699.main :=
  OMA.P_mo_3699.solution
