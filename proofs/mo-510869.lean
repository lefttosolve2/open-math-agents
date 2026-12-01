import OMAStatements.S_mo_510869
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_510869.main := by
  refine ⟨-2, 2, -1, by norm_num, by norm_num, by norm_num, ⟨2, by norm_num⟩, ?_, ?_, ?_⟩
  · rintro ⟨r, hr⟩
    have := mul_self_nonneg r
    linarith
  · rw [Rat.isSquare_iff]
    rintro ⟨⟨r, hr⟩, -⟩
    have h2 : r * r = 2 := by simpa using hr.symm
    have hr1 : -2 < r := by nlinarith
    have hr2 : r < 2 := by nlinarith
    interval_cases r <;> omega
  · rintro ⟨r, hr⟩
    have := mul_self_nonneg r
    linarith
