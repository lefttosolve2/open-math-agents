import OMAStatements.S_mo_214586
import Mathlib

open OMA.S_mo_214586

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_214586.main := by
  intro a z hD hz
  let s := 36 * (a ^ 3 - 6 * a ^ 2 + 12 * a - 6) *
    (a ^ 12 - 21 * a ^ 11 + 198 * a ^ 10 - 1095 * a ^ 9 + 3780 * a ^ 8 -
      8100 * a ^ 7 + 10422 * a ^ 6 - 7128 * a ^ 5 +
      5940 * a ^ 3 - 7128 * a ^ 2 + 3888 * a - 648)
  refine ⟨z * s / D a ^ 2, ?_⟩
  rw [div_pow, mul_pow, hz]
  unfold Q
  field_simp [hD]
  dsimp [s, N, D]
  ring
