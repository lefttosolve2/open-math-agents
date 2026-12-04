import OMAReductions.R_oeis_a103513_R1
import Mathlib

/-!
Step `oeis-a103513.R1.H1`.

A103513 restricted to `2 ≤ k ≤ 11`: for each `k` an explicit exponent `n` is exhibited with
`p_k# / 2 - 2 ^ n` prime, where `p_k` is the `k`-th prime and `p_k#` its primorial. Each
primality test is a literal computation discharged by `decide`.
-/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a103513_R1.H1 := by
  intro k h2 h11
  interval_cases k
  · exact ⟨0, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨10, by decide⟩
  · exact ⟨13, by decide⟩
  · exact ⟨17, by decide⟩
  · exact ⟨22, by decide⟩
  · exact ⟨23, by decide⟩
  · exact ⟨31, by decide⟩
  · exact ⟨33, by decide⟩
