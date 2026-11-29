import OMAReductions.R_oeis_a113703_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a113703_R1.H2 := by
  unfold OMA.R_oeis_a113703_R1.H2
  intro p _ h
  have h0 := h 0
  rw [zero_add] at h0
  rw [h0, OMA.S_oeis_a113703.t]
