import OMAReductions.R_oeis_a285493_R1

open OMA.S_oeis_a285493

theorem OMA.solution : OMA.R_oeis_a285493_R1.H1 := by
  intro a ha
  refine ⟨fun n hn => (ha n hn).1, ?_⟩
  intro i hi j hj hij
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij ((ha j hj).2.1 i hi h)
  · exact h
  · exact absurd hij.symm ((ha i hi).2.1 j hj h)
