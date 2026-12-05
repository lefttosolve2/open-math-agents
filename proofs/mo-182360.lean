import OMAStatements.S_mo_182360
import Mathlib

/-!
Tangency is a ring identity. If all four components vanished then a = b = 0 and, since
k > 0, c = d = 0, against a^2+b^2+c^2+d^2 = 1. The rotation identities follow from
sin^2 + cos^2 = 1 by linear_combination.
-/

theorem OMA.solution : type_of% @OMA.S_mo_182360.main := by
  intro a b c d k hk hs
  refine ⟨by ring, ?_, fun t => ⟨?_, ?_⟩⟩
  · by_contra h
    rw [not_or, not_or, not_or, not_not, not_not, not_not, not_not] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hb : b = 0 := by linarith
    have hd : d = 0 := by
      rcases mul_eq_zero.1 h3 with h | h
      · linarith
      · exact h
    have hc : c = 0 := by
      rcases mul_eq_zero.1 h4 with h | h
      · linarith
      · exact h
    rw [hb, h2, hc, hd] at hs
    norm_num at hs
  · linear_combination (a ^ 2 + b ^ 2) * Real.sin_sq_add_cos_sq t
  · linear_combination (c ^ 2 + d ^ 2) * Real.sin_sq_add_cos_sq (k * t)
