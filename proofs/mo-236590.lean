import OMAStatements.S_mo_236590
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_236590.main := by
  intro K _ c₀ c₁ c₂ c₃ u v hu
  have hu4 : u ^ 4 ≠ 0 := pow_ne_zero 4 hu
  have e1 : (v / u ^ 2) ^ 2 * u ^ 4 = v ^ 2 := by field_simp <;> ring
  have e2 : (1 / u) * (c₀ + c₁ / u + c₂ / u ^ 2 + c₃ / u ^ 3) * u ^ 4 = c₀ * u ^ 3 + c₁ * u ^ 2 + c₂ * u + c₃ := by
    field_simp <;> ring
  constructor
  · intro h
    rw [← e1, h, e2]
  · intro h
    apply mul_right_cancel₀ hu4
    rw [e1, e2, h]
