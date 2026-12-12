import OMAReductions.R_oeis_a133604_R1
import Mathlib.Tactic
-- Step oeis-a133604.R1.H2: hypothesis H2 of reduction oeis-a133604.R1
-- Credit: @ehsanmok
-- The hypotheses are contradictory: n is odd but n = 2 * m.

theorem OMA.solution : OMA.R_oeis_a133604_R1.H2 := by
  intro n hodd _ ⟨m, _, hm⟩
  obtain ⟨k, hk⟩ := hodd
  omega
