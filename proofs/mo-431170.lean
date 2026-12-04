import OMAStatements.S_mo_431170
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_431170.main := by
  intro a b c
  rw [← Int.gcd_natCast_natCast, Int.gcd_dvd_iff]
  constructor <;> rintro ⟨x, y, h⟩ <;> exact ⟨x, y, h.symm⟩
