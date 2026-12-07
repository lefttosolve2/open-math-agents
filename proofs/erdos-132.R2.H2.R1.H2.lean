import OMAReductions.R_erdos_132_R2_H2_R1

-- Step erdos-132.R2.H2.R1.H2: hypothesis H2 of reduction erdos-132.R2.H2.R1
-- Credit: @saques
-- H2 is the counting half already proved in the merged reduction as `k_le_dist`
-- (Erdős 1946: n - 2 ≤ 2·|D|² implies k ≤ |D| whenever n ≥ 2k²+2).
-- The extra few-distances hypothesis of H2 is unused.

theorem OMA.solution : OMA.R_erdos_132_R2_H2_R1.H2 := by
  intro k hk A hN _hdist
  exact OMA.R_erdos_132_R2_H2_R1.k_le_dist k hk A hN
