import OMAReductions.R_oeis_a325480_R1_H3_R2_H3_R1
import Mathlib.Tactic.NormNum

/-!
# Proof of `oeis-a325480.R1.H3.R2.H3.R1.H1`

The reduction splits the owner-seed check for `N = 36` into four windows; this is the first one,

    H1 : ∀ i < 25, checkOwnerSeed 36 i = true

a finite conjunction of 25 boolean evaluations.  The parent reduction itself closes goals of exactly
this shape with `decide` / `decide +kernel` (see `interval_cases n <;> decide +kernel` and the
`overBudget_of_witnesses (by decide) ...` calls in `oeis-a325480.R1.H3.R2.lean`), so this is the
intended tactic.  `+kernel` keeps the reduction in the kernel, so no `native_decide` is involved and
the axiom profile stays clean.

Credit: @dashu-code
-/

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a325480_R1_H3_R2_H3_R1.H1 := by
  decide +kernel
