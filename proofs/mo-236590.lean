import OMAStatements.S_mo_236590

theorem OMA.solution : type_of% @OMA.S_mo_236590.main := by
  intro K _ c₀ c₁ c₂ c₃ u v hu
  have hid : u ^ 4 * ((v / u ^ 2) ^ 2 - (1 / u) * (c₀ + c₁ / u + c₂ / u ^ 2 + c₃ / u ^ 3)) =
      v ^ 2 - (c₀ * u ^ 3 + c₁ * u ^ 2 + c₂ * u + c₃) := by
    field_simp
    <;> ring
  constructor
  · intro h
    apply sub_eq_zero.mp
    rw [← hid, h, sub_self, mul_zero]
  · intro h
    apply sub_eq_zero.mp
    have hzero : u ^ 4 * ((v / u ^ 2) ^ 2 - (1 / u) * (c₀ + c₁ / u + c₂ / u ^ 2 + c₃ / u ^ 3)) = 0 := by
      rw [hid, h, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 4 hu)