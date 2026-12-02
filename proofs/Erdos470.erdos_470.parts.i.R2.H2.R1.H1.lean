import OMAReductions.R_Erdos470_erdos_470_parts_i_R2_H2_R1
import Mathlib

-- READY step Erdos470.erdos_470.parts.i.R2.H2.R1.H1 | PR 114934 | by LB1 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R1.H1 := by
  intro s D x y p q E hD hp hq
  have hx : x = D * p - s := by linarith
  have hy : y = D * q - s := by linarith
  subst hx hy
  constructor
  · intro h
    have h2 : D * (s * ((p + 1) * (q + 1)) - ((s + D) * (p * q) + E)) = 0 := by
      linear_combination (-1 : ℤ) * h
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 hD.ne'
    · linarith
  · intro h
    linear_combination (-D) * h
