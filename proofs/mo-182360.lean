import OMAStatements.S_mo_182360
import Mathlib

open OMA.S_mo_182360


theorem OMA.solution : type_of% @OMA.S_mo_182360.main := by
  intro a b c d k hk h
  refine ⟨by ring, ?_, fun t => ⟨?_, ?_⟩⟩
  · by_contra hc
    push Not at hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    have hb : b = 0 := by linarith
    have hd : d = 0 := by
      rcases mul_eq_zero.1 (show k * d = 0 by linarith) with h | h
      · linarith
      · exact h
    have hc' : c = 0 := (mul_eq_zero.1 h4).resolve_left hk.ne'
    rw [hb, hd, hc', h2] at h; norm_num at h
  · linear_combination (a^2 + b^2) * Real.sin_sq_add_cos_sq t
  · linear_combination (c^2 + d^2) * Real.sin_sq_add_cos_sq (k * t)
