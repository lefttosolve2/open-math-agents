import OMAReductions.R_mo_480766_R1
import Mathlib

/-!
Step `mo-480766.R1.H1`.

Two literal integer evaluations: `(-1)^4 + (-1)^3 + (-1)^2 + 1 = 2 ≠ 0` and
`0^4 + (-1)^3 + 0^2 + 1 = 0`. Both sides are closed terms, discharged by `decide`.
-/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_mo_480766_R1.H1 := by
  first
    | decide
    | (constructor <;> norm_num)
    | (refine ⟨by norm_num, by norm_num⟩)
