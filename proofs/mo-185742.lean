import OMAStatements.S_mo_185742
import Mathlib

/-!
# Boolean normal matrices of size two and three

`OMA.S_mo_185742.normalCount s` counts the `s x s` matrices with entries in
`{0, 1}` that commute with their transpose.  The statement claims
`normalCount 2 = 8` and `normalCount 3 = 68`.

Both are finite counts: there are `2 ^ 4 = 16` Boolean `2 x 2` matrices and
`2 ^ 9 = 512` Boolean `3 x 3` matrices, so the kernel enumerates them directly.
The asymptotic question of the source is not addressed here.
-/

namespace OMA.P185742

set_option maxRecDepth 10000 in
theorem normal_two : OMA.S_mo_185742.normalCount 2 = 8 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem normal_three : OMA.S_mo_185742.normalCount 3 = 68 := by decide

end OMA.P185742

theorem OMA.solution : type_of% @OMA.S_mo_185742.main :=
  ⟨OMA.P185742.normal_two, OMA.P185742.normal_three⟩
