import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_115_R1
import Mathlib

/-!
Step `RiemannZetaMoments.moment_isEquiv-115.R1.H2`.

Closed numeric identity for the fourth moment: the finite product
`∏ j ∈ range 4, j! / (j + 4)!` evaluates to `24024 / 16!`. Both sides are literal
computations, discharged by `norm_num`.
-/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RiemannZetaMoments_moment_isEquiv_115_R1.H2 := by
  first
    | norm_num
    | (simp only [Finset.prod_range_succ, Nat.factorial]; norm_num)
    | (push_cast; norm_num)
    | decide
