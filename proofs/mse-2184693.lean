import OMAStatements.S_mse_2184693
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2184693.main := by
  refine ⟨?_, fun a b c => by ring, fun a => ⟨by ring, by ring⟩, ?_⟩
  · intro a b ha hb h
    have h2 : (1 - a) * (1 - b) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact ha (by linarith)
    · exact hb (by linarith)
  · intro a ha
    have h : a - 1 ≠ 0 := sub_ne_zero.mpr ha
    have hb : a / (a - 1) * (a - 1) = a := by field_simp
    refine ⟨a / (a - 1), ?_, ?_, ?_⟩
    · intro h1
      rw [div_eq_one_iff_eq h] at h1
      linarith
    · linear_combination -hb
    · linear_combination -hb
