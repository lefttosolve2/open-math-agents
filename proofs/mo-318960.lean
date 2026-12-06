import OMAStatements.S_mo_318960
import Mathlib

open OMA.S_mo_318960

theorem OMA.solution : type_of% @OMA.S_mo_318960.main := by
  intro k _ l _ hl _ c a b x y he hx h1 hL
  have hx1 := sub_ne_zero.mpr h1
  have hxl := sub_ne_zero.mpr hL
  have t0 : translatedX l 0 x y = l/x := by
    dsimp [translatedX, legendre, WeierstrassCurve.Affine.addX]
    field_simp [hx]
    grind
  have t1 : translatedX l 1 x y = (x-l)/(x-1) := by
    dsimp [translatedX, legendre, WeierstrassCurve.Affine.addX]
    field_simp [hx1]
    linear_combination he
  have tL : translatedX l l x y = l*(x-1)/(x-l) := by
    dsimp [translatedX, legendre, WeierstrassCurve.Affine.addX]
    field_simp [hxl]
    linear_combination he
  simp only [weighted, t0, t1, tL, sectionValue]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hl, hx, hx1, hxl] <;> ring
