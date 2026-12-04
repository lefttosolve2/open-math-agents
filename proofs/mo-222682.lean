import OMAStatements.S_mo_222682
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_222682.main := by
  intro a b c d h1 h2 h3 h4 h5
  have hs : a * (a + d) = 2 := by linear_combination h1 + h5
  have had : a + d ≠ 0 := by
    intro h; rw [h, mul_zero] at hs; norm_num at hs
  have hb : b = 0 := (mul_eq_zero.mp h2).resolve_right had
  have hc : c = 0 := (mul_eq_zero.mp h3).resolve_right had
  subst hb hc
  have ha2 : a^2 = 1 := by simpa using h1
  have had1 : a*d = 1 := by simpa using h5
  have hda : d = a := by linear_combination a * had1 - d * ha2
  subst hda
  have : (d - 1) * (d + 1) = 0 := by linear_combination ha2
  rcases mul_eq_zero.mp this with h | h
  · left; exact ⟨by linear_combination h, rfl, rfl, by linear_combination h⟩
  · right; exact ⟨by linear_combination h, rfl, rfl, by linear_combination h⟩
