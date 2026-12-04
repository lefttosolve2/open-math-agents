import OMAReductions.R_oeis_a000959_R3
import Mathlib.Tactic
-- Step oeis-a000959.R3.H1: hypothesis H1 of reduction oeis-a000959.R3
-- Credit: @ehsanmok
-- Direct kernel evaluation of the lucky-number sieve and Gilbreath's iterated differences for each
-- 1 <= k <= 20.

open OMA.S_oeis_a000959

theorem OMA.solution : OMA.R_oeis_a000959_R3.H1 := by
  intro k h1 h20
  interval_cases k <;> decide +kernel
