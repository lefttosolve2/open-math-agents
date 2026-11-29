import OMAStatements.S_oeis_a321321
import Mathlib

/-!
Disproof of the conjecture in OEIS A321321: 87 = 1010111 in binary is a term (a(31) = 87 in the
entry's data and b-file) and has binary weight 5. Exactly one result of the partition-and-add
operation on 1010111 is a power of 2. Both facts are checked by `decide +kernel`.
The terms 1, 31, 87, 167 are the only terms of binary weight other than 2 or 3 below 2^17.
-/

namespace OMA.A321321Disproof

open OMA.S_oeis_a321321

instance : DecidablePred IsTerm := fun n => by unfold IsTerm; infer_instance

theorem term87 : IsTerm 87 := by decide +kernel

theorem weight87 : (Nat.digits 2 87).sum = 5 := by decide +kernel

end OMA.A321321Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a321321.main) := by
  intro h
  have := h 87 OMA.A321321Disproof.term87 (by norm_num) (by norm_num)
  rw [OMA.A321321Disproof.weight87] at this
  omega
