import OMAReductions.R_oeis_a035485_R1
import Mathlib.Tactic
-- Step oeis-a035485.R1.H1: hypothesis H1 of reduction oeis-a035485.R1
-- Credit: @ehsanmok
-- For each card c from 1 to 53 an explicit stage n with top n = c (cards 39 and 43 first reach the top at
-- stages 13932 and 30452), checked by evaluating deck with decide +kernel.

open OMA.S_oeis_a035485

namespace OMA.Aoeis_a035485H1

/-- Stage at which card `i + 1` is on top. -/
def W : List ℕ := [0, 1, 2, 8, 5, 4, 78, 37, 6, 11, 28, 12, 349, 13, 383, 10, 18, 16, 29, 17, 33, 210, 14, 133, 32, 60, 19, 106, 57, 20, 48, 26, 21, 35, 97, 217, 25, 22, 13932, 863, 205, 54, 30452, 306, 2591, 40, 44, 39, 49, 38, 51, 47, 30]

set_option maxRecDepth 100000 in
theorem check : (List.range 53).all (fun i => top (W.getD i 0) == i + 1) = true := by
  decide +kernel

end OMA.Aoeis_a035485H1

open OMA.Aoeis_a035485H1 in
theorem OMA.solution : OMA.R_oeis_a035485_R1.H1 := by
  intro c hc1 hc53
  have h := List.all_eq_true.mp check (c - 1) (List.mem_range.mpr (by omega))
  rw [show c - 1 + 1 = c by omega] at h
  exact ⟨_, beq_iff_eq.mp h⟩
