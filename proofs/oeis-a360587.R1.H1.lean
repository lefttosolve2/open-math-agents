import OMAReductions.R_oeis_a360587_R1

-- Step oeis-a360587.R1.H1: hypothesis H1 of reduction oeis-a360587.R1
-- Credit: @58trgrgy2s-oss
-- Direct kernel computation of the 40 products k(k+1)...(k+30) and their decimal digits.

namespace OMA.P_oeis_a360587_R1_H1

theorem table : ∀ k < 41, 1 ≤ k → 2 ∈ Nat.digits 10 (∏ i ∈ Finset.range 31, (k + i)) := by
  decide +kernel

end OMA.P_oeis_a360587_R1_H1

theorem OMA.solution : OMA.R_oeis_a360587_R1.H1 := by
  intro k h1 h2
  exact OMA.P_oeis_a360587_R1_H1.table k (by omega) h1

