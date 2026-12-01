import OMAStatements.S_mo_68354
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_68354.main := by
  intro x y z
  constructor
  · rintro ⟨a, b, ha, hb, rfl, rfl, rfl⟩
    refine ⟨sq_nonneg a, mul_nonneg ha hb, sq_nonneg b, ?_⟩
    ring
  · rintro ⟨hx, hy, hz, h⟩
    have ha := Real.sqrt_nonneg x
    have hb := Real.sqrt_nonneg z
    have hax := Real.sq_sqrt hx
    have hbz := Real.sq_sqrt hz
    have hh : (Real.sqrt x * Real.sqrt z) ^ 2 = y ^ 2 := by
      rw [mul_pow, hax, hbz, h]
    refine ⟨Real.sqrt x, Real.sqrt z, ha, hb, hax, ?_, hbz⟩
    have hm := mul_nonneg ha hb
    nlinarith only [hh, hm, hy]