import OMAStatements.S_mo_182360
import Mathlib

-- The tangent vector (-b, a, -k d, k c) is orthogonal to (a, b, c, d) and nonzero since
-- the point is on the unit sphere; rotations preserve a^2+b^2 and c^2+d^2.

theorem OMA.solution : type_of% @OMA.S_mo_182360.main := by
  intro a b c d k hk h
  refine ⟨by ring, ?_, fun t => ⟨?_, ?_⟩⟩
  · by_contra hne
    push_neg at hne
    obtain ⟨h1, h2, h3, h4⟩ := hne
    have hb : b = 0 := by linarith
    have hd : d = 0 := by
      rcases mul_eq_zero.mp h3 with h5 | h5
      · linarith
      · exact h5
    have hc : c = 0 := by
      rcases mul_eq_zero.mp h4 with h5 | h5
      · linarith
      · exact h5
    rw [h2, hb, hc, hd] at h
    norm_num at h
  · linear_combination (a ^ 2 + b ^ 2) * Real.sin_sq_add_cos_sq t
  · linear_combination (c ^ 2 + d ^ 2) * Real.sin_sq_add_cos_sq (k * t)
