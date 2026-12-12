import OMAStatements.S_mse_513889
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_513889.main := by
  intro x
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hs0 := Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)
  rw [abs_lt]
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy x 0 with hx | hx | hx
    · right
      refine ⟨?_, ?_⟩ <;> nlinarith
    · subst hx
      norm_num at h1
    · left
      refine ⟨?_, ?_⟩ <;> nlinarith
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> nlinarith
