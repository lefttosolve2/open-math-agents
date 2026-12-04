import OMAReductions.R_oeis_a084743_R1
import Mathlib

/-!
Step `oeis-a084743.R1.H1`.

A084743 on `1 ≤ n ≤ 4`: an explicit `k` with `n ^ k + k` prime, each primality test a literal
computation discharged by `decide`.

-/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a084743_R1.H1 := by
  intro n h1 h4
  interval_cases n
  · exact ⟨1, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨1, by decide⟩
