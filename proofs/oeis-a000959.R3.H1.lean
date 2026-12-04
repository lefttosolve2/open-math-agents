import OMAReductions.R_oeis_a000959_R3
import Mathlib

/-!
H1 of the A000959 reduction: the Gilbreath absolute-difference triangle of the modified lucky
sequence `b 2` starts with `1` on every row `1 <= k <= 20`.

The statement is a finite computation over twenty rows, so it is discharged by evaluation. The
sieve `s` and the difference triangle `gilbreath` are both structural recursions, so the kernel
can reduce them, and `interval_cases` splits the range into the twenty closed goals that `decide`
closes one at a time. The whole file checks in about 105 s, which is the point of the split in
reduction R3: the prefix is a computation, and only the tail `k > 20` is conjectural.

Ground values (matching A000959: 1, 3, 7, 9, 13, 15, 21, 25, ...), used to check the reading of
the definitions before any Lean was written:
  b 2 on 0..20 = 2, 3, 5, 9, 13, 15, 21, 25, 31, 33, 37, 43, 49, 51, 63, 67, 69, 73, 75, 79, 87
  row heads for k = 1..21 are all 1.
-/

open OMA.S_oeis_a000959

set_option maxRecDepth 20000 in
theorem OMA.solution : OMA.R_oeis_a000959_R3.H1 := by
  intro k hk1 hk20
  interval_cases k
  all_goals decide
