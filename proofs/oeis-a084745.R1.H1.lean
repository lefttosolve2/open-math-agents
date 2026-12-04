import OMAReductions.R_oeis_a084745_R1
import Mathlib

/-!
Step `oeis-a084745.R1.H1`.

A084745 on `2 ≤ n ≤ 21`: an explicit `k` with `n ^ k - k` prime. Every case is a literal
computation; the single large instance `11 ^ 18 - 18` is certified by `norm_num`'s primality
extension, the rest by `decide`.

-/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a084745_R1.H1 := by
  intro n h21 h2
  interval_cases n
  · exact ⟨2, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨18, by norm_num⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
