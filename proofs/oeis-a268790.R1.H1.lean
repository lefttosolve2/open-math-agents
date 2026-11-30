import OMAReductions.R_oeis_a268790_R1
import Mathlib

/-! The only even prime is 2, which is not larger than 859, so the statement is vacuous. -/

theorem OMA.solution : OMA.R_oeis_a268790_R1.H1 := by
  intro p hp h859 he
  have h2 : p = 2 := hp.even_iff.mp he
  omega
