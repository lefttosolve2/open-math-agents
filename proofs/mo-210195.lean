import OMAStatements.S_mo_210195
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_210195.main := by
  intro c x y
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hx : x = 0 := eq_zero_of_pow_eq_zero (by linarith : x ^ 99 = 0)
    have hy : y = 0 := eq_zero_of_pow_eq_zero (by linarith : y ^ 99 = 0)
    subst hx hy
    norm_num at h1
    exact ⟨rfl, rfl, h1⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num
