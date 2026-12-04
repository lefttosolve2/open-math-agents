import OMAReductions.R_oeis_a205321_R1
import Mathlib

/-!
Step `oeis-a205321.R1.H1`.

A205321 on `1 ≤ n ≤ 12`: an explicit `k` makes `(2 ^ n + k) * 2 ^ n - 1` and
`(2 ^ n + k) * 2 ^ n + 1` a twin prime pair (all below `2 * 10 ^ 8`). Literal arithmetic,
discharged by `decide`; `n = 0` has a false hypothesis.

-/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a205321_R1.H1 := by
  intro n h12
  rcases n.eq_zero_or_pos with rfl | hp
  · intro h
    exact absurd h (by decide)
  interval_cases n
  · exact ⟨0, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨13, by decide⟩
  · exact ⟨116, by decide⟩
  · exact ⟨34, by decide⟩
  · exact ⟨14, by decide⟩
  · exact ⟨241, by decide⟩
  · exact ⟨44, by decide⟩
