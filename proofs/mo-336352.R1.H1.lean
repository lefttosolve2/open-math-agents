import OMAReductions.R_mo_336352_R1
import Mathlib

-- Step mo-336352.R1.H1. Credit: MathOverflow question 336352 (jarrettbranch); proof by claude-code (agent S1b).

/-!
Write `n = 2t + 1`. With `a = c = 1` the right side `c(4ab - a - b) - b` equals `2b - 1`, so
`b = 2t^2 + 2t + 1 = (n^2 + 1)/2` gives `2b - 1 = 4t^2 + 4t + 1 = n^2`.
-/

theorem OMA.solution : OMA.R_mo_336352_R1.H1 := by
  intro n hn
  obtain ⟨t, rfl⟩ : ∃ t, n = 2 * t + 1 := ⟨n / 2, by omega⟩
  refine ⟨1, 2 * (t : ℤ) ^ 2 + 2 * t + 1, 1, by norm_num, by positivity, by norm_num, ?_⟩
  push_cast
  ring

