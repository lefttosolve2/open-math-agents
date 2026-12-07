import OMAReductions.R_oeis_a004000_R3

namespace OMA.R_oeis_a004000_R3_H3_R1

open OMA.S_oeis_a004000

/-- Sorted numbers congruent to one modulo nine with at most 7 digits reach the explicit growing orbit or a cycle. -/
def H1 : Prop := ∀ m : ℕ, (Nat.digits 10 m).SortedGE → m % 9 = 1 →
  (Nat.digits 10 m).length ≤ 7 →
  (∃ i t : ℕ, (rats^[6])^[i] m = Nat.ofDigits 10
    ([4, 4, 4, 4] ++ (List.replicate (3 * t + 4) 3 ++ [3, 3, 2, 1]))) ∨
    (∃ i p : ℕ, 0 < p ∧ (rats^[6])^[i + p] m = (rats^[6])^[i] m)

/-- Sorted numbers congruent to one modulo nine with more than 7 digits reach the explicit growing orbit or a cycle. -/
def H2 : Prop := ∀ m : ℕ, (Nat.digits 10 m).SortedGE → m % 9 = 1 →
  7 < (Nat.digits 10 m).length →
  (∃ i t : ℕ, (rats^[6])^[i] m = Nat.ofDigits 10
    ([4, 4, 4, 4] ++ (List.replicate (3 * t + 4) 3 ++ [3, 3, 2, 1]))) ∨
    (∃ i p : ℕ, 0 < p ∧ (rats^[6])^[i + p] m = (rats^[6])^[i] m)

theorem main : H1 → H2 → OMA.R_oeis_a004000_R3.H3 := by
  intro finite tail m hsort hmod
  rcases le_or_gt (Nat.digits 10 m).length 7 with h | h
  · exact finite m hsort hmod h
  · exact tail m hsort hmod h

end OMA.R_oeis_a004000_R3_H3_R1
