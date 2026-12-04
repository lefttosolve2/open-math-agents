import OMAStatements.S_mo_182360
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_182360.main := by
  intro a b c d k hk h
  refine ⟨by ring, ?_, ?_⟩
  · by_contra hc
    push_neg at hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    have hb : b = 0 := by linarith
    have hd : d = 0 := by
      rcases mul_eq_zero.mp (show k * d = 0 by linarith) with h | h
      · linarith
      · exact h
    have hc0 : c = 0 := by
      rcases mul_eq_zero.mp h4 with h | h
      · linarith
      · exact h
    rw [hb, hd, hc0, h2] at h
    norm_num at h
  · intro t
    constructor
    · linear_combination (a ^ 2 + b ^ 2) * Real.sin_sq_add_cos_sq t
    · linear_combination (c ^ 2 + d ^ 2) * Real.sin_sq_add_cos_sq (k * t)
