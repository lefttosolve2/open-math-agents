import OMAReductions.R_oeis_a375204_R1_H2_R1

-- Credit: @wqty123

namespace OMA.A375204H1

open OMA.S_oeis_a375204

abbrev Rep (n x : ℕ) : Prop :=
  ∃ y z : ℤ, (n : ℤ) = (x : ℤ) ^ 2 + y ^ 2 + z ^ 2

theorem a_lt_of_witness (n x : ℕ) (y z : ℤ) (hx : x < 3)
    (h : (n : ℤ) = (x : ℤ) ^ 2 + y ^ 2 + z ^ 2) : a n < 3 := by
  classical
  have hex : ∃ x : ℕ, ∃ y z : ℤ, (n : ℤ) = (x : ℤ) ^ 2 + y ^ 2 + z ^ 2 := ⟨x, y, z, h⟩
  unfold a
  rw [dif_pos hex]
  have hm : Nat.find hex ≤ x := Nat.find_min' hex ⟨y, z, h⟩
  have hn : Nat.find hex < 3 := lt_of_le_of_lt hm hx
  exact_mod_cast hn

theorem a_unrepresented (n : ℕ) (h : ¬ ∃ x, Rep n x) : a n < 3 := by
  classical
  unfold a
  rw [dif_neg h]
  norm_num

theorem square_mod_four (x : ℤ) : x ^ 2 % 4 = x % 2 := by
  rw [pow_two, Int.mul_emod]
  have h : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases h with h | h | h | h <;> rw [h] <;> norm_num <;> omega

theorem sq_mod8 (x : ℤ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  rw [pow_two, Int.mul_emod]
  have h : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num

theorem no_rep_mod8 (n : ℕ) (hn : n % 8 = 7) : ¬ ∃ x, Rep n x := by
  rintro ⟨x, y, z, h⟩
  have hnz : (n : ℤ) % 8 = 7 := by exact_mod_cast hn
  have hm : ((x : ℤ) ^ 2 + y ^ 2 + z ^ 2) % 8 = 7 := by
    rw [← h]
    exact hnz
  rw [Int.add_emod ((x : ℤ) ^ 2 + y ^ 2) (z ^ 2), Int.add_emod ((x : ℤ) ^ 2) (y ^ 2)] at hm
  rcases sq_mod8 (x : ℤ) with hx | hx | hx <;>
  rcases sq_mod8 y with hy | hy | hy <;>
  rcases sq_mod8 z with hz | hz | hz <;> omega

theorem rep_four (n x : ℕ) : Rep (4 * n) x ↔ ∃ u, x = 2 * u ∧ Rep n u := by
  constructor
  · rintro ⟨y, z, he⟩
    push_cast at he
    have hm : ((x : ℤ) ^ 2 + y ^ 2 + z ^ 2) % 4 = 0 := by rw [← he]; simp
    rw [Int.add_emod ((x : ℤ) ^ 2 + y ^ 2) (z ^ 2),
      Int.add_emod ((x : ℤ) ^ 2) (y ^ 2), square_mod_four, square_mod_four,
      square_mod_four] at hm
    have hx : (2 : ℤ) ∣ (x : ℤ) := Int.dvd_iff_emod_eq_zero.mpr (by omega)
    obtain ⟨u, rfl⟩ : 2 ∣ x := by exact_mod_cast hx
    obtain ⟨v, rfl⟩ : (2 : ℤ) ∣ y := Int.dvd_iff_emod_eq_zero.mpr (by omega)
    obtain ⟨w, rfl⟩ : (2 : ℤ) ∣ z := Int.dvd_iff_emod_eq_zero.mpr (by omega)
    push_cast at he
    exact ⟨u, rfl, v, w, by nlinarith only [he]⟩
  · rintro ⟨u, rfl, v, w, he⟩
    refine ⟨2 * v, 2 * w, ?_⟩
    push_cast
    nlinarith only [he]

theorem no_rep28 : ¬ ∃ x, Rep 28 x := by
  intro h
  have h7 : ∃ x, Rep 7 x := by
    obtain ⟨x, hx⟩ := h
    have hx28 : Rep 28 x := hx
    norm_num at hx28
    obtain ⟨u, _, hu⟩ := (rep_four 7 x).1 hx28
    exact ⟨u, hu⟩
  exact no_rep_mod8 7 (by decide) h7

end OMA.A375204H1

open OMA.S_oeis_a375204
open OMA.A375204H1


theorem OMA.solution : OMA.R_oeis_a375204_R1_H2_R1.H1 := by
  intro n hn
  interval_cases n

  · exact a_lt_of_witness 0 0 (0) (0) (by decide) (by norm_num)
  · exact a_lt_of_witness 1 0 (-1) (0) (by decide) (by norm_num)
  · exact a_lt_of_witness 2 0 (-1) (-1) (by decide) (by norm_num)
  · exact a_lt_of_witness 3 1 (-1) (-1) (by decide) (by norm_num)
  · exact a_lt_of_witness 4 0 (-2) (0) (by decide) (by norm_num)
  · exact a_lt_of_witness 5 0 (-2) (-1) (by decide) (by norm_num)
  · exact a_lt_of_witness 6 1 (-2) (-1) (by decide) (by norm_num)
  · exact a_unrepresented 7 (no_rep_mod8 7 (by decide))
  · exact a_lt_of_witness 8 0 (-2) (-2) (by decide) (by norm_num)
  · exact a_lt_of_witness 9 0 (-3) (0) (by decide) (by norm_num)
  · exact a_lt_of_witness 10 0 (-3) (-1) (by decide) (by norm_num)
  · exact a_lt_of_witness 11 1 (-3) (-1) (by decide) (by norm_num)
  · exact a_lt_of_witness 12 2 (-2) (-2) (by decide) (by norm_num)
  · exact a_lt_of_witness 13 0 (-3) (-2) (by decide) (by norm_num)
  · exact a_lt_of_witness 14 1 (-3) (-2) (by decide) (by norm_num)
  · exact a_unrepresented 15 (no_rep_mod8 15 (by decide))
  · exact a_lt_of_witness 16 0 (-4) (0) (by decide) (by norm_num)
  · exact a_lt_of_witness 17 0 (-4) (-1) (by decide) (by norm_num)
  · exact a_lt_of_witness 18 0 (-3) (-3) (by decide) (by norm_num)
  · exact a_lt_of_witness 19 1 (-3) (-3) (by decide) (by norm_num)
  · exact a_lt_of_witness 20 0 (-4) (-2) (by decide) (by norm_num)
  · exact a_lt_of_witness 21 1 (-4) (-2) (by decide) (by norm_num)
  · exact a_lt_of_witness 22 2 (-3) (-3) (by decide) (by norm_num)
  · exact a_unrepresented 23 (no_rep_mod8 23 (by decide))
  · exact a_lt_of_witness 24 2 (-4) (-2) (by decide) (by norm_num)
  · exact a_lt_of_witness 25 0 (-5) (0) (by decide) (by norm_num)
  · exact a_lt_of_witness 26 0 (-5) (-1) (by decide) (by norm_num)
  · exact a_lt_of_witness 27 1 (-5) (-1) (by decide) (by norm_num)
  · exact a_unrepresented 28 no_rep28
  · exact a_lt_of_witness 29 0 (-5) (-2) (by decide) (by norm_num)
  · exact a_lt_of_witness 30 1 (-5) (-2) (by decide) (by norm_num)
  · exact a_unrepresented 31 (no_rep_mod8 31 (by decide))
  · exact a_lt_of_witness 32 0 (-4) (-4) (by decide) (by norm_num)
  · exact a_lt_of_witness 33 1 (-4) (-4) (by decide) (by norm_num)
  · exact a_lt_of_witness 34 0 (-5) (-3) (by decide) (by norm_num)
  · exact a_lt_of_witness 35 1 (-5) (-3) (by decide) (by norm_num)
  · exact a_lt_of_witness 36 0 (-6) (0) (by decide) (by norm_num)
  · exact a_lt_of_witness 37 0 (-6) (-1) (by decide) (by norm_num)
  · exact a_lt_of_witness 38 1 (-6) (-1) (by decide) (by norm_num)
  · exact a_unrepresented 39 (no_rep_mod8 39 (by decide))
  · exact a_lt_of_witness 40 0 (-6) (-2) (by decide) (by norm_num)
  · exact a_lt_of_witness 41 0 (-5) (-4) (by decide) (by norm_num)
  · exact a_lt_of_witness 42 1 (-5) (-4) (by decide) (by norm_num)
