import OMAStatements.S_mo_236590
import Mathlib

/-!
Multiply both sides of the first equation by the nonzero element u^4: the left side becomes
v^2 and the right side becomes c₀ u^3 + c₁ u^2 + c₂ u + c₃. Both identities are checked with
`linear_combination` from u * u⁻¹ = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_236590.main := by
  intro K _ c₀ c₁ c₂ c₃ u v hu
  have h : u * u⁻¹ = 1 := mul_inv_cancel₀ hu
  have e1 : (v / u ^ 2) ^ 2 * u ^ 4 = v ^ 2 := by
    linear_combination v ^ 2 * ((u * u⁻¹) ^ 3 + (u * u⁻¹) ^ 2 + u * u⁻¹ + 1) * h
  have e2 : (1 / u) * (c₀ + c₁ / u + c₂ / u ^ 2 + c₃ / u ^ 3) * u ^ 4
      = c₀ * u ^ 3 + c₁ * u ^ 2 + c₂ * u + c₃ := by
    linear_combination (c₀ * u ^ 3 + c₁ * u ^ 2 * (u * u⁻¹ + 1)
      + c₂ * u * ((u * u⁻¹) ^ 2 + u * u⁻¹ + 1)
      + c₃ * ((u * u⁻¹) ^ 3 + (u * u⁻¹) ^ 2 + u * u⁻¹ + 1)) * h
  rw [← mul_left_inj' (pow_ne_zero 4 hu), e1, e2]
