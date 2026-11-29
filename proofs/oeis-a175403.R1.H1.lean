import OMAReductions.R_oeis_a175403_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a175403_R1.H1 := by
  unfold OMA.R_oeis_a175403_R1.H1
  intro y a b ha hb
  unfold OMA.S_oeis_a175403.Needs at ha hb
  rcases Nat.lt_trichotomy a b with h | h | h
  · have := hb.2 a h
    have := ha.1
    omega
  · exact h
  · have := ha.2 b h
    have := hb.1
    omega
