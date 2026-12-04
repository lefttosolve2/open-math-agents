import OMAReductions.R_oeis_a212488_R1
import Mathlib

/-!
Step `oeis-a212488.R1.H1`.

A212488 on `n ≤ 6`: for `1 < n` an explicit `k` makes `(5 ^ n - k) * 5 ^ n - 1` and
`(5 ^ n - k) * 5 ^ n + 1` simultaneously prime (a twin pair below `2.5 * 10 ^ 8`). The cases
`n = 0, 1` have a false hypothesis. All arithmetic is literal, discharged by `decide`.

-/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a212488_R1.H1 := by
  intro n h6
  rcases n.eq_zero_or_pos with rfl | hp
  · intro h
    exact absurd h (by decide)
  interval_cases n
  · intro h
    exact absurd h (by decide)
  · exact ⟨1, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨17, by decide⟩
  · exact ⟨85, by decide⟩
