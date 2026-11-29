import OMAStatements.S_mo_294998
import Mathlib

open OMA.S_mo_294998

namespace OMA.P294998

set_option maxHeartbeats 0 in
lemma fin : (List.range 41).all (fun m => m < 1 ||
    decide (∑ e ∈ (Nat.divisors m).filter (fun e => e ^ 2 ∣ m), dk 2 ((m / e ^ 2) ^ 2) = dk 3 m)) = true := by
  decide +kernel

end OMA.P294998

open OMA.P294998 in
theorem OMA.solution : type_of% @OMA.S_mo_294998.main := by
  intro n h1 h2
  have t := List.all_eq_true.mp fin n (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at t
  rcases t with t | t
  · omega
  · exact t
