import OMAReductions.R_oeis_a123371_R1
import Mathlib

/-!
Step `oeis-a123371.R1.H1`.

A123371 restricted to `1 ≤ n ≤ 4`: for each `n` an explicit `k > 1` is exhibited with
`1 + 1^(2n-1) + ... + k^(2n-1)` prime. Both side-conditions are literal computations
discharged by `decide`.
-/

namespace OMA.SumOddPowersFin

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c1 : ∃ k : ℕ, 1 < k ∧ (1 + ∑ i ∈ Finset.Icc 1 k, i ^ (2 * 1 - 1)).Prime :=
  ⟨3, by decide, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c2 : ∃ k : ℕ, 1 < k ∧ (1 + ∑ i ∈ Finset.Icc 1 k, i ^ (2 * 2 - 1)).Prime :=
  ⟨3, by decide, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c3 : ∃ k : ℕ, 1 < k ∧ (1 + ∑ i ∈ Finset.Icc 1 k, i ^ (2 * 3 - 1)).Prime :=
  ⟨3, by decide, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c4 : ∃ k : ℕ, 1 < k ∧ (1 + ∑ i ∈ Finset.Icc 1 k, i ^ (2 * 4 - 1)).Prime :=
  ⟨4, by decide, by decide⟩

end OMA.SumOddPowersFin

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a123371_R1.H1 := by
  intro n h1 h4
  interval_cases n
  · exact OMA.SumOddPowersFin.c1
  · exact OMA.SumOddPowersFin.c2
  · exact OMA.SumOddPowersFin.c3
  · exact OMA.SumOddPowersFin.c4
