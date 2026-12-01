import OMAStatements.S_mo_209368
import Mathlib

/-!
# mo-209368: the ripping polynomial of the path on `n` vertices, evaluated at `t = 1`

`preserved sigma` counts the edges `{i, i+1}` of the path on `Fin n` whose image under `sigma`
is again a path edge, and `main` states that the sum of `preserved` over all `n!` permutations
equals `2 * (n-1) * (n-1)!` for `1 <= n <= 7`.

The identity holds for every `n`: each of the `n-1` edges is preserved by exactly
`2 * (n-1)!` permutations - choose the image of the left endpoint, which has `n-1` admissible
values, then biject the remaining `n-2` positions with the remaining `n-2` values, giving
`(n-1) * (n-2)! = (n-1)!` for each of the two orientations, whose sets are disjoint - so the
total is `(n-1) * 2 * (n-1)!`. The statement asks only for `n <= 7`, so the seven cases are
closed by kernel reduction of the finite sum. The exact sums, verified in Python with the same
definition, are `0, 2, 8, 36, 192, 1200, 8640` for `n = 1, ..., 7`.
-/

open OMA.S_mo_209368

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : type_of% @OMA.S_mo_209368.main := by
  intro n h1 h2
  interval_cases n
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
