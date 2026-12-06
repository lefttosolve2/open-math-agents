import OMAReductions.R_oeis_a144247_R1_H1_R1
import Mathlib

-- Step oeis-a144247.R1.H1.R1.H1: 11^k - 10 is not a decimal palindrome for odd k with 21 < k <= 40.

/-!
For each exponent in the range the decimal digits of the number are written out (`norm_num`) and compared with
their reverse (`decide`); none is a palindrome, so the primality and length hypotheses are not used.
-/

namespace A144247W

theorem pm_23 : (Nat.digits 10 (11 ^ 23 - 10)).reverse ≠ Nat.digits 10 (11 ^ 23 - 10) := by
  have h : Nat.digits 10 (11 ^ 23 - 10) = [1, 2, 5, 6, 4, 2, 2, 7, 3, 7, 3, 2, 5, 5, 2, 3, 4, 2, 0, 3, 4, 5, 9, 8] := by norm_num
  rw [h]
  decide

theorem pm_25 : (Nat.digits 10 (11 ^ 25 - 10)).reverse ≠ Nat.digits 10 (11 ^ 25 - 10) := by
  have h : Nat.digits 10 (11 ^ 25 - 10) = [1, 4, 2, 0, 3, 8, 1, 4, 0, 2, 2, 7, 3, 8, 8, 3, 3, 4, 9, 5, 0, 7, 4, 3, 8, 0, 1] := by norm_num
  rw [h]
  decide

theorem pm_27 : (Nat.digits 10 (11 ^ 27 - 10)).reverse ≠ Nat.digits 10 (11 ^ 27 - 10) := by
  have h : Nat.digits 10 (11 ^ 27 - 10) = [1, 6, 3, 0, 6, 4, 1, 6, 0, 7, 6, 3, 0, 3, 9, 9, 9, 4, 1, 9, 1, 4, 9, 9, 9, 0, 1, 3, 1] := by norm_num
  rw [h]
  decide

theorem pm_29 : (Nat.digits 10 (11 ^ 29 - 10)).reverse ≠ Nat.digits 10 (11 ^ 29 - 10) := by
  have h : Nat.digits 10 (11 ^ 29 - 10) = [1, 8, 8, 4, 0, 7, 6, 3, 4, 4, 1, 4, 4, 7, 5, 1, 9, 4, 1, 7, 1, 7, 9, 2, 9, 0, 3, 6, 8, 5, 1] := by norm_num
  rw [h]
  decide

theorem pm_31 : (Nat.digits 10 (11 ^ 31 - 10)).reverse ≠ Nat.digits 10 (11 ^ 31 - 10) := by
  have h : Nat.digits 10 (11 ^ 31 - 10) = [1, 0, 8, 1, 9, 2, 1, 4, 8, 6, 4, 1, 4, 0, 5, 0, 8, 4, 0, 5, 7, 7, 5, 9, 4, 2, 4, 3, 4, 9, 1, 9, 1] := by norm_num
  rw [h]
  decide

theorem pm_33 : (Nat.digits 10 (11 ^ 33 - 10)).reverse ≠ Nat.digits 10 (11 ^ 33 - 10) := by
  have h : Nat.digits 10 (11 ^ 33 - 10) = [1, 2, 1, 9, 0, 3, 6, 9, 7, 7, 6, 7, 1, 0, 0, 1, 4, 1, 8, 0, 8, 7, 8, 8, 9, 1, 4, 4, 5, 1, 5, 2, 2, 3, 2] := by norm_num
  rw [h]
  decide

theorem pm_35 : (Nat.digits 10 (11 ^ 35 - 10)).reverse ≠ Nat.digits 10 (11 ^ 35 - 10) := by
  have h : Nat.digits 10 (11 ^ 35 - 10) = [1, 4, 8, 4, 0, 4, 3, 5, 3, 3, 0, 9, 3, 1, 2, 1, 6, 0, 5, 8, 7, 4, 2, 4, 6, 0, 8, 4, 8, 6, 3, 4, 2, 0, 1, 8, 2] := by norm_num
  rw [h]
  decide

theorem pm_37 : (Nat.digits 10 (11 ^ 37 - 10)).reverse ≠ Nat.digits 10 (11 ^ 37 - 10) := by
  have h : Nat.digits 10 (11 ^ 37 - 10) = [1, 6, 9, 6, 8, 9, 1, 6, 7, 5, 0, 3, 2, 8, 8, 6, 0, 4, 2, 9, 9, 8, 9, 3, 7, 7, 5, 1, 6, 8, 5, 8, 4, 9, 3, 0, 0, 4, 3] := by norm_num
  rw [h]
  decide

theorem pm_39 : (Nat.digits 10 (11 ^ 39 - 10)).reverse ≠ Nat.digits 10 (11 ^ 39 - 10) := by
  have h : Nat.digits 10 (11 ^ 39 - 10) = [1, 8, 4, 3, 2, 4, 0, 0, 2, 7, 9, 9, 8, 5, 7, 2, 3, 2, 1, 8, 0, 8, 7, 2, 5, 6, 8, 0, 5, 2, 9, 8, 7, 7, 7, 7, 4, 4, 1, 1, 4] := by norm_num
  rw [h]
  decide

theorem mainA : ∀ k : ℕ, 21 < k → k ≤ 40 → Odd k → (11 ^ k - 10).Prime →
    Odd (Nat.digits 10 (11 ^ k - 10)).length →
    (Nat.digits 10 (11 ^ k - 10)).reverse ≠ Nat.digits 10 (11 ^ k - 10) := by
  intro k h1 h2 hodd _ _
  have hk : k = 23 ∨ k = 25 ∨ k = 27 ∨ k = 29 ∨ k = 31 ∨ k = 33 ∨ k = 35 ∨ k = 37 ∨ k = 39 := by
    rcases hodd with ⟨j, rfl⟩
    omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pm_23
  · exact pm_25
  · exact pm_27
  · exact pm_29
  · exact pm_31
  · exact pm_33
  · exact pm_35
  · exact pm_37
  · exact pm_39

end A144247W

theorem OMA.solution : OMA.R_oeis_a144247_R1_H1_R1.H1 := A144247W.mainA
