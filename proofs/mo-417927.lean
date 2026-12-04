import OMAStatements.S_mo_417927
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_417927.main := by
  intro X f g lap x0 B hB hnonneg hmax hg hlap hpde x
  have h0 : 0 ≤ f x0 := hnonneg x0
  have hfx0 : f x0 ≤ B := by
    by_cases hzero : f x0 = 0
    · linarith
    · have hpos : 0 < f x0 := lt_of_le_of_ne h0 (Ne.symm hzero)
      nlinarith
  linarith [hmax x]
