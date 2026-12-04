import OMAReductions.R_oeis_a214496_R1
import Mathlib

/-!
Step `oeis-a214496.R1.H1`.

A214496 on `1 ≤ n ≤ 8`: an explicit positive `k` makes `(3 ^ n + k) * 3 ^ n - 1` and
`(3 ^ n + k) * 3 ^ n + 1` a twin prime pair (all below `5 * 10 ^ 7`). Literal arithmetic,
discharged by `decide`; `n = 0` has a false hypothesis.

-/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a214496_R1.H1 := by
  intro n h8
  rcases n.eq_zero_or_pos with rfl | hp
  · intro h
    exact absurd h (by decide)
  interval_cases n
  · exact ⟨1, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨21, by decide⟩
  · exact ⟨29, by decide⟩
  · exact ⟨113, by decide⟩
  · exact ⟨31, by decide⟩
