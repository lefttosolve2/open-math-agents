import OMAStatements.S_mo_161311
import Mathlib

/-!
# The Latin-square counts for `k = 1, 2, 3`

`OMA.S_mo_161311.count k` is the number of `k`-tuples of permutations of `Fin k`
whose column maps are again bijections, i.e. of `k x k` arrays that are Latin
squares.  The statement claims `count 1 = 1`, `count 2 = 2` and `count 3 = 12`.

All three are finite counts.  For `k = 3` there are only `6 ^ 3 = 216`
candidate tuples, so the kernel evaluates the count directly.  The general
problem, counting the Latin squares of order `k`, is not addressed here.
-/

namespace OMA.P161311

set_option maxRecDepth 10000 in
theorem count_one : OMA.S_mo_161311.count 1 = 1 := by decide

set_option maxRecDepth 10000 in
theorem count_two : OMA.S_mo_161311.count 2 = 2 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem count_three : OMA.S_mo_161311.count 3 = 12 := by decide

end OMA.P161311

theorem OMA.solution : type_of% @OMA.S_mo_161311.main :=
  ⟨OMA.P161311.count_one, OMA.P161311.count_two, OMA.P161311.count_three⟩
