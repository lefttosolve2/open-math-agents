import OMAReductions.R_oeis_a068696_R1
import Mathlib

-- READY step oeis-a068696.R1.H1 | PR 112656 | by LB5 (claude-code, claude-opus-5-5)

namespace LB5a068696

open OMA.S_oeis_a068696

lemma concat_eq (n k : ℕ) (d : ℕ) (h : (Nat.digits 10 k).length = d) : concat n k = n * 10 ^ d + k := by
  unfold concat; rw [h]

lemma ne_zero_of (n k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ n) (hp : (concat n k).Prime) : a n ≠ 0 := by
  unfold a
  rw [← Nat.pos_iff_ne_zero, Finset.card_pos]
  exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h1, h2⟩, hp⟩⟩

lemma a_two : a 2 = 0 := by
  unfold a
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k hk
  rw [Finset.mem_Icc] at hk
  obtain ⟨hk1, hk2⟩ := hk
  interval_cases k
  · rw [concat_eq 2 1 1 (by norm_num)]; norm_num
  · rw [concat_eq 2 2 1 (by norm_num)]; norm_num

lemma ne_zero (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 100) (hn : n ≠ 2) : a n ≠ 0 := by
  interval_cases n
  · exact ne_zero_of 1 1 (by norm_num) (by norm_num) (by rw [concat_eq 1 1 1 (by norm_num)]; norm_num)
  · exact absurd rfl hn
  · exact ne_zero_of 3 1 (by norm_num) (by norm_num) (by rw [concat_eq 3 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 4 1 (by norm_num) (by norm_num) (by rw [concat_eq 4 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 5 3 (by norm_num) (by norm_num) (by rw [concat_eq 5 3 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 6 1 (by norm_num) (by norm_num) (by rw [concat_eq 6 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 7 1 (by norm_num) (by norm_num) (by rw [concat_eq 7 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 8 3 (by norm_num) (by norm_num) (by rw [concat_eq 8 3 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 9 7 (by norm_num) (by norm_num) (by rw [concat_eq 9 7 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 10 1 (by norm_num) (by norm_num) (by rw [concat_eq 10 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 11 3 (by norm_num) (by norm_num) (by rw [concat_eq 11 3 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 12 7 (by norm_num) (by norm_num) (by rw [concat_eq 12 7 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 13 1 (by norm_num) (by norm_num) (by rw [concat_eq 13 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 14 9 (by norm_num) (by norm_num) (by rw [concat_eq 14 9 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 15 1 (by norm_num) (by norm_num) (by rw [concat_eq 15 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 16 3 (by norm_num) (by norm_num) (by rw [concat_eq 16 3 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 17 3 (by norm_num) (by norm_num) (by rw [concat_eq 17 3 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 18 1 (by norm_num) (by norm_num) (by rw [concat_eq 18 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 19 1 (by norm_num) (by norm_num) (by rw [concat_eq 19 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 20 11 (by norm_num) (by norm_num) (by rw [concat_eq 20 11 2 (by norm_num)]; norm_num)
  · exact ne_zero_of 21 1 (by norm_num) (by norm_num) (by rw [concat_eq 21 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 22 3 (by norm_num) (by norm_num) (by rw [concat_eq 22 3 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 23 3 (by norm_num) (by norm_num) (by rw [concat_eq 23 3 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 24 1 (by norm_num) (by norm_num) (by rw [concat_eq 24 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 25 1 (by norm_num) (by norm_num) (by rw [concat_eq 25 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 26 3 (by norm_num) (by norm_num) (by rw [concat_eq 26 3 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 27 1 (by norm_num) (by norm_num) (by rw [concat_eq 27 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 28 1 (by norm_num) (by norm_num) (by rw [concat_eq 28 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 29 3 (by norm_num) (by norm_num) (by rw [concat_eq 29 3 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 30 7 (by norm_num) (by norm_num) (by rw [concat_eq 30 7 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 31 1 (by norm_num) (by norm_num) (by rw [concat_eq 31 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 32 17 (by norm_num) (by norm_num) (by rw [concat_eq 32 17 2 (by norm_num)]; norm_num)
  · exact ne_zero_of 33 1 (by norm_num) (by norm_num) (by rw [concat_eq 33 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 34 7 (by norm_num) (by norm_num) (by rw [concat_eq 34 7 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 35 3 (by norm_num) (by norm_num) (by rw [concat_eq 35 3 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 36 7 (by norm_num) (by norm_num) (by rw [concat_eq 36 7 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 37 3 (by norm_num) (by norm_num) (by rw [concat_eq 37 3 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 38 3 (by norm_num) (by norm_num) (by rw [concat_eq 38 3 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 39 7 (by norm_num) (by norm_num) (by rw [concat_eq 39 7 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 40 1 (by norm_num) (by norm_num) (by rw [concat_eq 40 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 41 9 (by norm_num) (by norm_num) (by rw [concat_eq 41 9 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 42 1 (by norm_num) (by norm_num) (by rw [concat_eq 42 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 43 1 (by norm_num) (by norm_num) (by rw [concat_eq 43 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 44 3 (by norm_num) (by norm_num) (by rw [concat_eq 44 3 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 45 7 (by norm_num) (by norm_num) (by rw [concat_eq 45 7 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 46 1 (by norm_num) (by norm_num) (by rw [concat_eq 46 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 47 9 (by norm_num) (by norm_num) (by rw [concat_eq 47 9 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 48 7 (by norm_num) (by norm_num) (by rw [concat_eq 48 7 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 49 1 (by norm_num) (by norm_num) (by rw [concat_eq 49 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 50 3 (by norm_num) (by norm_num) (by rw [concat_eq 50 3 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 51 13 (by norm_num) (by norm_num) (by rw [concat_eq 51 13 2 (by norm_num)]; norm_num)
  · exact ne_zero_of 52 1 (by norm_num) (by norm_num) (by rw [concat_eq 52 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 53 23 (by norm_num) (by norm_num) (by rw [concat_eq 53 23 2 (by norm_num)]; norm_num)
  · exact ne_zero_of 54 1 (by norm_num) (by norm_num) (by rw [concat_eq 54 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 55 7 (by norm_num) (by norm_num) (by rw [concat_eq 55 7 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 56 3 (by norm_num) (by norm_num) (by rw [concat_eq 56 3 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 57 1 (by norm_num) (by norm_num) (by rw [concat_eq 57 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 58 7 (by norm_num) (by norm_num) (by rw [concat_eq 58 7 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 59 3 (by norm_num) (by norm_num) (by rw [concat_eq 59 3 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 60 1 (by norm_num) (by norm_num) (by rw [concat_eq 60 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 61 3 (by norm_num) (by norm_num) (by rw [concat_eq 61 3 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 62 11 (by norm_num) (by norm_num) (by rw [concat_eq 62 11 2 (by norm_num)]; norm_num)
  · exact ne_zero_of 63 1 (by norm_num) (by norm_num) (by rw [concat_eq 63 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 64 1 (by norm_num) (by norm_num) (by rw [concat_eq 64 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 65 3 (by norm_num) (by norm_num) (by rw [concat_eq 65 3 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 66 1 (by norm_num) (by norm_num) (by rw [concat_eq 66 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 67 3 (by norm_num) (by norm_num) (by rw [concat_eq 67 3 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 68 3 (by norm_num) (by norm_num) (by rw [concat_eq 68 3 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 69 1 (by norm_num) (by norm_num) (by rw [concat_eq 69 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 70 1 (by norm_num) (by norm_num) (by rw [concat_eq 70 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 71 9 (by norm_num) (by norm_num) (by rw [concat_eq 71 9 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 72 7 (by norm_num) (by norm_num) (by rw [concat_eq 72 7 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 73 3 (by norm_num) (by norm_num) (by rw [concat_eq 73 3 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 74 3 (by norm_num) (by norm_num) (by rw [concat_eq 74 3 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 75 1 (by norm_num) (by norm_num) (by rw [concat_eq 75 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 76 1 (by norm_num) (by norm_num) (by rw [concat_eq 76 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 77 3 (by norm_num) (by norm_num) (by rw [concat_eq 77 3 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 78 7 (by norm_num) (by norm_num) (by rw [concat_eq 78 7 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 79 7 (by norm_num) (by norm_num) (by rw [concat_eq 79 7 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 80 9 (by norm_num) (by norm_num) (by rw [concat_eq 80 9 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 81 1 (by norm_num) (by norm_num) (by rw [concat_eq 81 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 82 1 (by norm_num) (by norm_num) (by rw [concat_eq 82 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 83 9 (by norm_num) (by norm_num) (by rw [concat_eq 83 9 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 84 19 (by norm_num) (by norm_num) (by rw [concat_eq 84 19 2 (by norm_num)]; norm_num)
  · exact ne_zero_of 85 3 (by norm_num) (by norm_num) (by rw [concat_eq 85 3 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 86 3 (by norm_num) (by norm_num) (by rw [concat_eq 86 3 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 87 7 (by norm_num) (by norm_num) (by rw [concat_eq 87 7 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 88 1 (by norm_num) (by norm_num) (by rw [concat_eq 88 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 89 23 (by norm_num) (by norm_num) (by rw [concat_eq 89 23 2 (by norm_num)]; norm_num)
  · exact ne_zero_of 90 7 (by norm_num) (by norm_num) (by rw [concat_eq 90 7 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 91 1 (by norm_num) (by norm_num) (by rw [concat_eq 91 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 92 9 (by norm_num) (by norm_num) (by rw [concat_eq 92 9 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 93 7 (by norm_num) (by norm_num) (by rw [concat_eq 93 7 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 94 1 (by norm_num) (by norm_num) (by rw [concat_eq 94 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 95 3 (by norm_num) (by norm_num) (by rw [concat_eq 95 3 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 96 7 (by norm_num) (by norm_num) (by rw [concat_eq 96 7 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 97 1 (by norm_num) (by norm_num) (by rw [concat_eq 97 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 98 3 (by norm_num) (by norm_num) (by rw [concat_eq 98 3 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 99 1 (by norm_num) (by norm_num) (by rw [concat_eq 99 1 1 (by norm_num)]; norm_num)
  · exact ne_zero_of 100 9 (by norm_num) (by norm_num) (by rw [concat_eq 100 9 1 (by norm_num)]; norm_num)

theorem H1 : OMA.R_oeis_a068696_R1.H1 := by
  intro n h1 h2
  constructor
  · intro h
    by_contra hn
    exact ne_zero n h1 h2 hn h
  · rintro rfl
    exact a_two

end LB5a068696

theorem OMA.solution : OMA.R_oeis_a068696_R1.H1 := LB5a068696.H1
