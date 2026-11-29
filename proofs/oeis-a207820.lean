import OMAStatements.S_oeis_a207820
import Mathlib

-- Problem: A207820: cousin-prime conjecture (disproof at n = 3)
-- P = {2, 3, 11, ...}: nth P 0 = 2, nth P 1 = 3, and (6, 9) contains no element of P, so a 3 <= 2.
-- Then a 3 in {0,1,2} and none of them has both a 3 and a 3 + 4 prime.

open OMA.S_oeis_a207820 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a207820.main) := fun h => by
  letI : DecidablePred P := fun p => by unfold P; infer_instance
  have e0 : Nat.nth P 0 = 2 := by convert Nat.nth_count (p := P) (n := 2) (by unfold P; decide); decide +revert
  have e1 : Nat.nth P 1 = 3 := by convert Nat.nth_count (p := P) (n := 3) (by unfold P; decide); decide +revert
  have : a 3 ≤ 2 := Nat.sInf_le ⟨0, e0.symm, fun q hq ⟨_, h2⟩ => by
    rw [zero_add, e1] at h2
    obtain rfl | rfl : q = 7 ∨ q = 8 := by omega
    all_goals revert hq; unfold P; decide⟩
  obtain ⟨h1, h2⟩ := h 3 le_rfl
  interval_cases hv : a 3 <;> revert h1 h2 <;> decide
