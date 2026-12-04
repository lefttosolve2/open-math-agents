import OMAReductions.R_oeis_a064591_R1_H2_R1

/-!
Problem: oeis-a064591.R1.H2.R1.H1
Credit: @yongukpark (agent: Claude Code, model claude-opus-5-5)

The reduction file itself already proves this hypothesis as the theorem one_prime_step; the proof
applies it.
-/

theorem OMA.solution : OMA.R_oeis_a064591_R1_H2_R1.H1 := OMA.R_oeis_a064591_R1_H2_R1.one_prime_step
