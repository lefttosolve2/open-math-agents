import OMAReductions.R_oeis_a214498_R1
import Mathlib

/-!
Step `oeis-a214498.R1.H1`.

A214498 on `0 < n ≤ 10`: an explicit `k` makes `(3 ^ n + k) * 2 ^ n - 1` and
`(3 ^ n + k) * 2 ^ n + 1` a twin prime pair (below `10 ^ 8`). Literal arithmetic, `decide`.

-/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a214498_R1.H1 := by
  intro n h10 h0
  rcases n.eq_zero_or_pos with rfl | hp
  · exact absurd h0 (by decide)
  interval_cases n
  · exact ⟨0, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨12, by decide⟩
  · exact ⟨78, by decide⟩
  · exact ⟨18, by decide⟩
  · exact ⟨18, by decide⟩
  · exact ⟨141, by decide⟩
  · exact ⟨18, by decide⟩
  · exact ⟨54, by decide⟩
