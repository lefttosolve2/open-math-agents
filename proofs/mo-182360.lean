import OMAStatements.S_mo_182360
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_182360.main := by
  intro a b c d k hk h
  refine ⟨by ring, ?_, fun t => ⟨?_, ?_⟩⟩
  · by_contra hcon
    push_neg at hcon
    obtain ⟨hb, ha, hd, hc⟩ := hcon
    have hb' : b = 0 := by linarith
    have hd' : d = 0 := by
      rcases mul_eq_zero.mp hd with h1 | h1
      · linarith
      · exact h1
    have hc' : c = 0 := by
      rcases mul_eq_zero.mp hc with h1 | h1
      · linarith
      · exact h1
    subst ha
    subst hb'
    subst hc'
    subst hd'
    norm_num at h
  · linear_combination (a ^ 2 + b ^ 2) * Real.sin_sq_add_cos_sq t
  · linear_combination (c ^ 2 + d ^ 2) * Real.sin_sq_add_cos_sq (k * t)
