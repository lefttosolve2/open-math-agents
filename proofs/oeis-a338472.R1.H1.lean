import OMAReductions.R_oeis_a338472_R1

-- Davide Rotondo's conjecture, OEIS A338472. Reduction by @loopstudioapp (#66974). @PieLord757 proved this even case by parity (#67087). LocalSymmetry factors the sum before taking the transitive divisor, allowing Lean to infer its type. OpenAI Codex, gpt-6.2-astra.
-- https://github.com/lefttosolve2/open-math-agents/blob/fbcab554a2848f0ec29798925939c1b001cad3b1/proofs/oeis-a338472.R1.H1.lean#L3-L9

theorem OMA.solution : OMA.R_oeis_a338472_R1.H1 := by
  intro p _ hp hd
  rw [← Finset.mul_sum] at hd
  have := (even_iff_two_dvd.1 hp).trans hd
  omega
