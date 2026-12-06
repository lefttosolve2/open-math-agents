import OMAReductions.R_oeis_a293657_R1
import Mathlib

open OMA.S_oeis_a293657

lemma digits_1013 : Nat.digits 4 1013 = [1, 1, 3, 3, 3] := by
  decide

lemma ofDigits_rot0 :
    Nat.ofDigits 4 [1, 1, 3, 3, 3] = 1013 := by
  decide

lemma ofDigits_rot1 :
    Nat.ofDigits 4 [1, 3, 3, 3, 1] = 509 := by
  decide

lemma ofDigits_rot2 :
    Nat.ofDigits 4 [3, 3, 3, 1, 1] = 383 := by
  decide

lemma ofDigits_rot3 :
    Nat.ofDigits 4 [3, 3, 1, 1, 3] = 863 := by
  decide

lemma ofDigits_rot4 :
    Nat.ofDigits 4 [3, 1, 1, 3, 3] = 983 := by
  decide

lemma prime_1013 : Nat.Prime 1013 := by
  norm_num

lemma prime_509 : Nat.Prime 509 := by
  norm_num

lemma prime_383 : Nat.Prime 383 := by
  norm_num

lemma prime_863 : Nat.Prime 863 := by
  norm_num

lemma prime_983 : Nat.Prime 983 := by
  norm_num

lemma rotate_mod_five (k : ℕ) :
    [1, 1, 3, 3, 3].rotate k =
      [1, 1, 3, 3, 3].rotate (k % 5) :=
  (List.rotate_mod [1, 1, 3, 3, 3] k).symm

lemma rot1 : [1, 1, 3, 3, 3].rotate 1 = [1, 3, 3, 3, 1] := rfl

lemma rot2 : [1, 1, 3, 3, 3].rotate 2 = [3, 3, 3, 1, 1] := rfl

lemma rot3 : [1, 1, 3, 3, 3].rotate 3 = [3, 3, 1, 1, 3] := rfl

lemma rot4 : [1, 1, 3, 3, 3].rotate 4 = [3, 1, 1, 3, 3] := rfl

lemma circular_1013 : IsCircularPrime 1013 := by
  intro k
  have hmod : k % 5 < 5 := Nat.mod_lt k (by decide)
  have hrot : (Nat.digits 4 1013).rotate k = [1, 1, 3, 3, 3].rotate (k % 5) := by
    rw [digits_1013, rotate_mod_five]
  rw [hrot]
  interval_cases h : k % 5
  · rw [List.rotate_zero, ofDigits_rot0]
    exact prime_1013
  · rw [rot1, ofDigits_rot1]
    exact prime_509
  · rw [rot2, ofDigits_rot2]
    exact prime_383
  · rw [rot3, ofDigits_rot3]
    exact prime_863
  · rw [rot4, ofDigits_rot4]
    exact prime_983

lemma not_equal_1013 : ¬ HasEqualDigits 1013 := by
  intro h
  have h1 : 1 ∈ Nat.digits 4 1013 := by
    rw [digits_1013]
    simp
  have h3 : 3 ∈ Nat.digits 4 1013 := by
    rw [digits_1013]
    simp
  exact absurd (h 1 h1 3 h3) (by decide)

theorem OMA.solution : OMA.R_oeis_a293657_R1.H1 := by
  exact ⟨circular_1013, not_equal_1013⟩


