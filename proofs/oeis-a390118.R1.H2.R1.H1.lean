import OMAReductions.R_oeis_a390118_R1_H2_R1

-- Step oeis-a390118.R1.H2.R1.H1: an explicit prime p with m n + 1 = p^2 and 0 < m ≤ (n+5)(n-1),
-- for each 300 < n ≤ 400. The merged reduction module already proves this hypothesis: its theorem
-- H1_holds is the whole argument, so this file only records it as the solution.

theorem OMA.solution : OMA.R_oeis_a390118_R1_H2_R1.H1 := OMA.R_oeis_a390118_R1_H2_R1.H1_holds
