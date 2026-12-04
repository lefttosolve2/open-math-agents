import OMAReductions.R_oeis_a095017_R1
import Mathlib

/-!
Step `oeis-a095017.R1.H1`.

A095017 on `1 ≤ n ≤ 24`: an explicit twin prime `p` with `2 ^ n < p ≤ 2 ^ (n + 1)`, the largest
being `p = 16777289` for `n = 24`. Both primality tests are literal trial divisions well inside
`decide`'s reach.

-/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a095017_R1.H1 := by
  intro n h24 h1
  rcases n.eq_zero_or_pos with rfl | hp
  · exact absurd h1 (by decide)
  interval_cases n
  · exact ⟨3, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨17, by decide⟩
  · exact ⟨41, by decide⟩
  · exact ⟨71, by decide⟩
  · exact ⟨137, by decide⟩
  · exact ⟨269, by decide⟩
  · exact ⟨521, by decide⟩
  · exact ⟨1031, by decide⟩
  · exact ⟨2081, by decide⟩
  · exact ⟨4127, by decide⟩
  · exact ⟨8219, by decide⟩
  · exact ⟨16451, by decide⟩
  · exact ⟨32801, by decide⟩
  · exact ⟨65537, by decide⟩
  · exact ⟨131111, by decide⟩
  · exact ⟨262151, by decide⟩
  · exact ⟨524351, by decide⟩
  · exact ⟨1048889, by decide⟩
  · exact ⟨2097257, by decide⟩
  · exact ⟨4194581, by decide⟩
  · exact ⟨8388617, by decide⟩
  · exact ⟨16777289, by decide⟩
