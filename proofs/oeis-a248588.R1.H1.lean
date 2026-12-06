import OMAReductions.R_oeis_a248588_R1
import Mathlib

namespace A248588W

def T : List ℕ := [2, 12, 4, 9, 40, 6, 8, 10, 15, 14, 21, 112, 27, 22, 16, 12, 39, 289, 65, 34, 18, 20, 57, 60, 95, 46, 69, 28, 115, 96, 32, 58, 45, 62, 93, 24, 155, 340, 217, 44, 63, 30, 50, 82, 123, 52, 129, 204, 75, 40, 141, 228, 235, 42, 36, 106, 99, 68, 265, 120, 320, 118, 64, 56, 117, 54, 305, 940, 427, 134, 201, 168, 98, 70, 213, 48, 219, 66, 365, 280, 147, 158, 237, 216, 395, 166, 105, 444, 171, 78, 581, 88, 180, 116, 445, 264, 245, 910, 954, 124]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma all_ok : (List.range 100).all (fun i => decide (0 < T.getD i 0) &&
    decide (T.getD i 0 + (i + 1) ∣ ArithmeticFunction.sigma 1 (T.getD i 0))) = true := by
  decide +kernel

end A248588W

theorem OMA.solution : OMA.R_oeis_a248588_R1.H1 := by
  intro n hn h0
  have := A248588W.all_ok
  rw [List.all_eq_true] at this
  have h := this (n - 1) (List.mem_range.mpr (by omega))
  rw [show n - 1 + 1 = n by omega] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨_, h.1, h.2⟩
