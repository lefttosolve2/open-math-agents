import OMAStatements.S_mo_194272
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_194272.main := by
  refine ⟨?_, ?_⟩
  · intro v hv
    rcases abs_cases v with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; omega
    · right; omega
  · intro a b
    rw [Real.volume_Icc]
    congr 1
    rcases le_total (-a) b with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonneg (by linarith)]
      ring
    · rw [min_eq_right h, max_eq_left h, abs_of_nonpos (by linarith)]
      ring
