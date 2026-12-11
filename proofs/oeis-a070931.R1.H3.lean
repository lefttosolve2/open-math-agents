import OMAReductions.R_oeis_a070931_R1
import Mathlib
set_option maxHeartbeats 8000000 in
section
set_option maxRecDepth 100000 in
section

namespace OMA.Sol_oeis_a070931_R1_H3
open OMA.S_oeis_a070931

theorem cube_eq (k c : ℕ) (h1 : k ^ 2 ≤ c ^ 3 := by norm_num) (h2 : ((c : ℤ) - 1) ^ 3 < (k : ℤ) ^ 2 := by norm_num) :
    minCube k = c ^ 3 - k ^ 2 := by
  have e : ((c ^ 3 - k ^ 2 : ℕ) : ℤ) = (c : ℤ) ^ 3 - (k : ℤ) ^ 2 := by
    push_cast [Nat.cast_sub h1]
    ring
  unfold minCube
  apply le_antisymm
  · apply Nat.sInf_le
    exact ⟨c, e.symm⟩
  · refine le_csInf ⟨c ^ 3 - k ^ 2, c, e.symm⟩ ?_
    rintro v ⟨x, hx⟩
    have hv : (0 : ℤ) ≤ v := by positivity
    have hxc : (c : ℤ) ≤ x := by
      by_contra hlt
      rw [not_le] at hlt
      have hle : x ≤ (c : ℤ) - 1 := by omega
      have : x ^ 3 ≤ ((c : ℤ) - 1) ^ 3 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hle) (add_nonneg (sq_nonneg (x + ((c : ℤ) - 1)))
          (add_nonneg (sq_nonneg x) (sq_nonneg ((c : ℤ) - 1))))]
      linarith
    have h3 : (c : ℤ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by positivity) hxc 3
    have : ((c ^ 3 - k ^ 2 : ℕ) : ℤ) ≤ v := by rw [e]; linarith
    exact_mod_cast this

theorem sq_eq (k s : ℕ) (h1 : k ^ 3 ≤ s ^ 2 := by norm_num) (h2 : ((s : ℤ) - 1) ^ 2 < (k : ℤ) ^ 3 := by norm_num) :
    minSquare k = s ^ 2 - k ^ 3 := by
  have e : ((s ^ 2 - k ^ 3 : ℕ) : ℤ) = (s : ℤ) ^ 2 - (k : ℤ) ^ 3 := by
    push_cast [Nat.cast_sub h1]
    ring
  unfold minSquare
  apply le_antisymm
  · apply Nat.sInf_le
    exact ⟨s, e.symm⟩
  · refine le_csInf ⟨s ^ 2 - k ^ 3, s, e.symm⟩ ?_
    rintro v ⟨x, hx⟩
    have hv : (0 : ℤ) ≤ v := by positivity
    have hxs : (s : ℤ) ≤ |x| := by
      by_contra hlt
      rw [not_le] at hlt
      have hle : |x| ≤ (s : ℤ) - 1 := by omega
      have : x ^ 2 ≤ ((s : ℤ) - 1) ^ 2 := by
        rw [← sq_abs x]
        exact pow_le_pow_left₀ (abs_nonneg x) hle 2
      linarith
    have h3 : (s : ℤ) ^ 2 ≤ x ^ 2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ (by positivity) hxs 2
    have : ((s ^ 2 - k ^ 3 : ℕ) : ℤ) ≤ v := by rw [e]; linarith
    exact_mod_cast this

end OMA.Sol_oeis_a070931_R1_H3

open OMA.S_oeis_a070931 OMA.Sol_oeis_a070931_R1_H3 in
theorem OMA.solution : OMA.R_oeis_a070931_R1.H3 := by
  intro k hk
  interval_cases k
  · simp [P]
  · simp only [P, cube_eq 1 1, sq_eq 1 1]
    norm_num
  · simp only [P, cube_eq 2 2, sq_eq 2 3]
    norm_num
  · simp only [P, cube_eq 3 3, sq_eq 3 6]
    norm_num
  · simp only [P, cube_eq 4 3, sq_eq 4 8]
    norm_num
  · simp only [P, cube_eq 5 3, sq_eq 5 12]
    norm_num
  · simp only [P, cube_eq 6 4, sq_eq 6 15]
    norm_num
  · simp only [P, cube_eq 7 4, sq_eq 7 19]
    norm_num
  · simp only [P, cube_eq 8 4, sq_eq 8 23]
    norm_num
  · simp only [P, cube_eq 9 5, sq_eq 9 27]
    norm_num
  · simp only [P, cube_eq 10 5, sq_eq 10 32]
    norm_num
  · simp only [P, cube_eq 11 5, sq_eq 11 37]
    norm_num
  · simp only [P, cube_eq 12 6, sq_eq 12 42]
    norm_num
  · simp only [P, cube_eq 13 6, sq_eq 13 47]
    norm_num
  · simp only [P, cube_eq 14 6, sq_eq 14 53]
    norm_num
  · simp only [P, cube_eq 15 7, sq_eq 15 59]
    norm_num
  · simp only [P, cube_eq 16 7, sq_eq 16 64]
    norm_num
  · simp only [P, cube_eq 17 7, sq_eq 17 71]
    norm_num
  · simp only [P, cube_eq 18 7, sq_eq 18 77]
    norm_num
  · simp only [P, cube_eq 19 8, sq_eq 19 83]
    norm_num
  · simp only [P, cube_eq 20 8, sq_eq 20 90]
    norm_num
  · simp only [P, cube_eq 21 8, sq_eq 21 97]
    norm_num
  · simp only [P, cube_eq 22 8, sq_eq 22 104]
    norm_num
  · simp only [P, cube_eq 23 9, sq_eq 23 111]
    norm_num
  · simp only [P, cube_eq 24 9, sq_eq 24 118]
    norm_num
  · simp only [P, cube_eq 25 9, sq_eq 25 125]
    norm_num
  · simp only [P, cube_eq 26 9, sq_eq 26 133]
    norm_num
  · simp only [P, cube_eq 27 9, sq_eq 27 141]
    norm_num
  · simp only [P, cube_eq 28 10, sq_eq 28 149]
    norm_num
  · simp only [P, cube_eq 29 10, sq_eq 29 157]
    norm_num
  · simp only [P, cube_eq 30 10, sq_eq 30 165]
    norm_num
  · simp only [P, cube_eq 31 10, sq_eq 31 173]
    norm_num
  · simp only [P, cube_eq 32 11, sq_eq 32 182]
    norm_num
  · simp only [P, cube_eq 33 11, sq_eq 33 190]
    norm_num
  · simp only [P, cube_eq 34 11, sq_eq 34 199]
    norm_num
  · simp only [P, cube_eq 35 11, sq_eq 35 208]
    norm_num
  · simp only [P, cube_eq 36 11, sq_eq 36 216]
    norm_num
  · simp only [P, cube_eq 37 12, sq_eq 37 226]
    norm_num
  · simp only [P, cube_eq 38 12, sq_eq 38 235]
    norm_num
  · simp only [P, cube_eq 39 12, sq_eq 39 244]
    norm_num
  · simp only [P, cube_eq 40 12, sq_eq 40 253]
    norm_num
  · simp only [P, cube_eq 41 12, sq_eq 41 263]
    norm_num
  · simp only [P, cube_eq 42 13, sq_eq 42 273]
    norm_num
  · simp only [P, cube_eq 43 13, sq_eq 43 282]
    norm_num
  · simp only [P, cube_eq 44 13, sq_eq 44 292]
    norm_num
  · simp only [P, cube_eq 45 13, sq_eq 45 302]
    norm_num
  · simp only [P, cube_eq 46 13, sq_eq 46 312]
    norm_num
  · simp only [P, cube_eq 47 14, sq_eq 47 323]
    norm_num
  · simp only [P, cube_eq 48 14, sq_eq 48 333]
    norm_num
  · simp only [P, cube_eq 49 14, sq_eq 49 343]
    norm_num
  · simp only [P, cube_eq 50 14, sq_eq 50 354]
    norm_num
  · simp only [P, cube_eq 51 14, sq_eq 51 365]
    norm_num
  · simp only [P, cube_eq 52 14, sq_eq 52 375]
    norm_num
  · simp only [P, cube_eq 53 15, sq_eq 53 386]
    norm_num
  · simp only [P, cube_eq 54 15, sq_eq 54 397]
    norm_num
  · simp only [P, cube_eq 55 15, sq_eq 55 408]
    norm_num
  · simp only [P, cube_eq 56 15, sq_eq 56 420]
    norm_num
  · simp only [P, cube_eq 57 15, sq_eq 57 431]
    norm_num
  · simp only [P, cube_eq 58 15, sq_eq 58 442]
    norm_num
  · simp only [P, cube_eq 59 16, sq_eq 59 454]
    norm_num
  · simp only [P, cube_eq 60 16, sq_eq 60 465]
    norm_num
  · simp only [P, cube_eq 61 16, sq_eq 61 477]
    norm_num
  · simp only [P, cube_eq 62 16, sq_eq 62 489]
    norm_num
  · simp only [P, cube_eq 63 16, sq_eq 63 501]
    norm_num
  · simp only [P, cube_eq 64 16, sq_eq 64 512]
    norm_num
  · simp only [P, cube_eq 65 17, sq_eq 65 525]
    norm_num
  · simp only [P, cube_eq 66 17, sq_eq 66 537]
    norm_num
  · simp only [P, cube_eq 67 17, sq_eq 67 549]
    norm_num
  · simp only [P, cube_eq 68 17, sq_eq 68 561]
    norm_num
  · simp only [P, cube_eq 69 17, sq_eq 69 574]
    norm_num
  · simp only [P, cube_eq 70 17, sq_eq 70 586]
    norm_num
  · simp only [P, cube_eq 71 18, sq_eq 71 599]
    norm_num
  · simp only [P, cube_eq 72 18, sq_eq 72 611]
    norm_num
  · simp only [P, cube_eq 73 18, sq_eq 73 624]
    norm_num
  · simp only [P, cube_eq 74 18, sq_eq 74 637]
    norm_num
  · simp only [P, cube_eq 75 18, sq_eq 75 650]
    norm_num
  · simp only [P, cube_eq 76 18, sq_eq 76 663]
    norm_num
  · simp only [P, cube_eq 77 19, sq_eq 77 676]
    norm_num
  · simp only [P, cube_eq 78 19, sq_eq 78 689]
    norm_num
  · simp only [P, cube_eq 79 19, sq_eq 79 703]
    norm_num
  · simp only [P, cube_eq 80 19, sq_eq 80 716]
    norm_num
  · simp only [P, cube_eq 81 19, sq_eq 81 729]
    norm_num
  · simp only [P, cube_eq 82 19, sq_eq 82 743]
    norm_num
  · simp only [P, cube_eq 83 20, sq_eq 83 757]
    norm_num
  · simp only [P, cube_eq 84 20, sq_eq 84 770]
    norm_num
  · simp only [P, cube_eq 85 20, sq_eq 85 784]
    norm_num
  · simp only [P, cube_eq 86 20, sq_eq 86 798]
    norm_num
  · simp only [P, cube_eq 87 20, sq_eq 87 812]
    norm_num
  · simp only [P, cube_eq 88 20, sq_eq 88 826]
    norm_num
  · simp only [P, cube_eq 89 20, sq_eq 89 840]
    norm_num
  · simp only [P, cube_eq 90 21, sq_eq 90 854]
    norm_num
  · simp only [P, cube_eq 91 21, sq_eq 91 869]
    norm_num
  · simp only [P, cube_eq 92 21, sq_eq 92 883]
    norm_num
  · simp only [P, cube_eq 93 21, sq_eq 93 897]
    norm_num
  · simp only [P, cube_eq 94 21, sq_eq 94 912]
    norm_num
  · simp only [P, cube_eq 95 21, sq_eq 95 926]
    norm_num
  · simp only [P, cube_eq 96 21, sq_eq 96 941]
    norm_num
  · simp only [P, cube_eq 97 22, sq_eq 97 956]
    norm_num
  · simp only [P, cube_eq 98 22, sq_eq 98 971]
    norm_num
  · simp only [P, cube_eq 99 22, sq_eq 99 986]
    norm_num
  · simp only [P, cube_eq 100 22, sq_eq 100 1000]
    norm_num
  · simp only [P, cube_eq 101 22, sq_eq 101 1016]
    norm_num
  · simp only [P, cube_eq 102 22, sq_eq 102 1031]
    norm_num
  · simp only [P, cube_eq 103 22, sq_eq 103 1046]
    norm_num
  · simp only [P, cube_eq 104 23, sq_eq 104 1061]
    norm_num
  · simp only [P, cube_eq 105 23, sq_eq 105 1076]
    norm_num
  · simp only [P, cube_eq 106 23, sq_eq 106 1092]
    norm_num
  · simp only [P, cube_eq 107 23, sq_eq 107 1107]
    norm_num
  · simp only [P, cube_eq 108 23, sq_eq 108 1123]
    norm_num
  · simp only [P, cube_eq 109 23, sq_eq 109 1138]
    norm_num
  · simp only [P, cube_eq 110 23, sq_eq 110 1154]
    norm_num
  · simp only [P, cube_eq 111 24, sq_eq 111 1170]
    norm_num
  · simp only [P, cube_eq 112 24, sq_eq 112 1186]
    norm_num
  · simp only [P, cube_eq 113 24, sq_eq 113 1202]
    norm_num
  · simp only [P, cube_eq 114 24, sq_eq 114 1218]
    norm_num
  · simp only [P, cube_eq 115 24, sq_eq 115 1234]
    norm_num
  · simp only [P, cube_eq 116 24, sq_eq 116 1250]
    norm_num
  · simp only [P, cube_eq 117 24, sq_eq 117 1266]
    norm_num
  · simp only [P, cube_eq 118 25, sq_eq 118 1282]
    norm_num
  · simp only [P, cube_eq 119 25, sq_eq 119 1299]
    norm_num
  · simp only [P, cube_eq 120 25, sq_eq 120 1315]
    norm_num
