import OMAReductions.R_oeis_a230667_R1
import Mathlib

open OMA.S_oeis_a230667


set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a230667_R1.H1 := by
  intro m h0 hN
  interval_cases m
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 3 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 4 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 3 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 1 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 0 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
  · intro h; rcases h 2 (by norm_num) with h | h
    · norm_num at h
    · exact absurd h.2 (by decide +kernel)
  · exact absurd h0 (by decide)
