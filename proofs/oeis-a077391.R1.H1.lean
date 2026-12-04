import OMAReductions.R_oeis_a077391_R1
import Mathlib

/-!
Step `oeis-a077391.R1.H1`.

`a 1 = 2` and `a 2 = 11`: for `n = 1, 2` the predicate `goodF n n p` reduces to `p.Prime`,
so `a n` is the first prime in the corresponding range. Both values are literal
computations over `List.range 9` and `List.range 90`, discharged by `decide`.
-/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a077391_R1.H1 := by
  first
    | decide
    | (simp only [OMA.S_oeis_a077391.a, OMA.S_oeis_a077391.goodF]; decide)
    | (refine ⟨by decide, by decide⟩)
