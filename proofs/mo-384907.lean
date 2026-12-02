import OMAStatements.S_mo_384907
import Mathlib

-- Twisted group algebra computation done on scalars: with b = g a g⁻¹, y = g⁻¹ x g (which
-- commutes with a), expand U_g U_y U_a = U_g U_a U_y, U_x U_g U_a, U_x U_b U_g, U_b U_g U_y,
-- U_b U_x U_g by the cocycle identity and eliminate, giving α(x,b) = α(b,x).

theorem OMA.solution : type_of% @OMA.S_mo_384907.main := by
  intro k _ _ G _ α hc _ a g ha x hx
  set b := g * a * g⁻¹ with hb
  set y := g⁻¹ * x * g with hydef
  have hy : y * a = a * y := by
    calc y * a = g⁻¹ * (x * (g * a * g⁻¹)) * g := by rw [hydef]; group
      _ = g⁻¹ * ((g * a * g⁻¹) * x) * g := by rw [hx]
      _ = a * y := by rw [hydef]; group
  have hgy : g * y = x * g := by rw [hydef]; group
  have hga : g * a = b * g := by rw [hb]; group
  have hbx : b * x = x * b := hx.symm
  have C1 := hc g y a
  have C2 := hc g a y
  have C3 := hc x g a
  have C4 := hc x b g
  have C5 := hc b g y
  have C6 := hc b x g
  rw [hgy, hy] at C1
  rw [hga] at C2 C3
  rw [hgy] at C5
  rw [hbx] at C6
  have E : α g y * α (x * g) a = α g a * α (b * g) y := by
    rw [C1, C2, ha y hy]
  have E' := congrArg Units.val E
  have C3' := congrArg Units.val C3
  have C4' := congrArg Units.val C4
  have C5' := congrArg Units.val C5
  have C6' := congrArg Units.val C6
  simp only [Units.val_mul] at E' C3' C4' C5' C6'
  have h : (α (x * b) g : k) * α g a * α g y * ((α x b : k) - α b x) = 0 := by
    linear_combination ((α g a : k) * α g y) * C4' - ((α g a : k) * α g y) * C6'
      - ((α g y : k) * α b g) * C3' + ((α g a : k) * α x g) * C5' + ((α x g : k) * α b g) * E'
  have hne : (α (x * b) g : k) * α g a * α g y ≠ 0 := by
    simp [Units.ne_zero]
  exact Units.val_injective (sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hne))
