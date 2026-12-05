import OMAStatements.S_mo_234111

namespace OMA.W234111
open OMA.S_mo_234111

theorem a_s0 (n : ℕ) : a (n+1) 0 = a n 1 := rfl
theorem a_s1 (n : ℕ) : a (n+1) 1 = 2 * a n 1 + 2 * a n 2 - a n 1 + a n 0 := rfl
theorem a_ss (n k : ℕ) : a (n+1) (k+2) = 2 * a (n+1) (k+1) + ((k : ℤ) + 3) * a n (k+3)
    - ((k : ℤ) + 2) * a n (k+2) - a (n+1) k + a n (k+1) := rfl

theorem f_0_0 : a 0 0 = 1 := rfl
theorem f_0_1 : a 0 1 = 0 := rfl
theorem f_0_2 : a 0 2 = 0 := rfl
theorem f_0_3 : a 0 3 = 0 := rfl
theorem f_0_4 : a 0 4 = 0 := rfl
theorem f_0_5 : a 0 5 = 0 := rfl
theorem f_0_6 : a 0 6 = 0 := rfl
theorem f_0_7 : a 0 7 = 0 := rfl
theorem f_0_8 : a 0 8 = 0 := rfl
theorem f_0_9 : a 0 9 = 0 := rfl
theorem f_0_10 : a 0 10 = 0 := rfl
theorem f_0_11 : a 0 11 = 0 := rfl
theorem f_0_12 : a 0 12 = 0 := rfl
theorem f_0_13 : a 0 13 = 0 := rfl
theorem f_0_14 : a 0 14 = 0 := rfl
theorem f_0_15 : a 0 15 = 0 := rfl
theorem f_0_16 : a 0 16 = 0 := rfl
theorem f_1_0 : a 1 0 = 0 := by
  have h := a_s0 0
  norm_num [f_0_1] at h
  exact h
theorem f_1_1 : a 1 1 = 1 := by
  have h := a_s1 0
  norm_num [f_0_0, f_0_1, f_0_2] at h
  exact h
theorem f_1_2 : a 1 2 = 2 := by
  have h := a_ss 0 0
  norm_num [f_1_1, f_0_3, f_0_2, f_1_0, f_0_1] at h
  exact h
theorem f_1_3 : a 1 3 = 3 := by
  have h := a_ss 0 1
  norm_num [f_1_2, f_0_4, f_0_3, f_1_1, f_0_2] at h
  exact h
theorem f_1_4 : a 1 4 = 4 := by
  have h := a_ss 0 2
  norm_num [f_1_3, f_0_5, f_0_4, f_1_2, f_0_3] at h
  exact h
theorem f_1_5 : a 1 5 = 5 := by
  have h := a_ss 0 3
  norm_num [f_1_4, f_0_6, f_0_5, f_1_3, f_0_4] at h
  exact h
theorem f_1_6 : a 1 6 = 6 := by
  have h := a_ss 0 4
  norm_num [f_1_5, f_0_7, f_0_6, f_1_4, f_0_5] at h
  exact h
theorem f_1_7 : a 1 7 = 7 := by
  have h := a_ss 0 5
  norm_num [f_1_6, f_0_8, f_0_7, f_1_5, f_0_6] at h
  exact h
theorem f_1_8 : a 1 8 = 8 := by
  have h := a_ss 0 6
  norm_num [f_1_7, f_0_9, f_0_8, f_1_6, f_0_7] at h
  exact h
theorem f_1_9 : a 1 9 = 9 := by
  have h := a_ss 0 7
  norm_num [f_1_8, f_0_10, f_0_9, f_1_7, f_0_8] at h
  exact h
theorem f_1_10 : a 1 10 = 10 := by
  have h := a_ss 0 8
  norm_num [f_1_9, f_0_11, f_0_10, f_1_8, f_0_9] at h
  exact h
theorem f_1_11 : a 1 11 = 11 := by
  have h := a_ss 0 9
  norm_num [f_1_10, f_0_12, f_0_11, f_1_9, f_0_10] at h
  exact h
theorem f_1_12 : a 1 12 = 12 := by
  have h := a_ss 0 10
  norm_num [f_1_11, f_0_13, f_0_12, f_1_10, f_0_11] at h
  exact h
theorem f_1_13 : a 1 13 = 13 := by
  have h := a_ss 0 11
  norm_num [f_1_12, f_0_14, f_0_13, f_1_11, f_0_12] at h
  exact h
theorem f_1_14 : a 1 14 = 14 := by
  have h := a_ss 0 12
  norm_num [f_1_13, f_0_15, f_0_14, f_1_12, f_0_13] at h
  exact h
theorem f_1_15 : a 1 15 = 15 := by
  have h := a_ss 0 13
  norm_num [f_1_14, f_0_16, f_0_15, f_1_13, f_0_14] at h
  exact h
theorem f_2_0 : a 2 0 = 1 := by
  have h := a_s0 1
  norm_num [f_1_1] at h
  exact h
theorem f_2_1 : a 2 1 = 5 := by
  have h := a_s1 1
  norm_num [f_1_0, f_1_1, f_1_2] at h
  exact h
theorem f_2_2 : a 2 2 = 15 := by
  have h := a_ss 1 0
  norm_num [f_2_1, f_1_3, f_1_2, f_2_0, f_1_1] at h
  exact h
theorem f_2_3 : a 2 3 = 34 := by
  have h := a_ss 1 1
  norm_num [f_2_2, f_1_4, f_1_3, f_2_1, f_1_2] at h
  exact h
theorem f_2_4 : a 2 4 = 65 := by
  have h := a_ss 1 2
  norm_num [f_2_3, f_1_5, f_1_4, f_2_2, f_1_3] at h
  exact h
theorem f_2_5 : a 2 5 = 111 := by
  have h := a_ss 1 3
  norm_num [f_2_4, f_1_6, f_1_5, f_2_3, f_1_4] at h
  exact h
theorem f_2_6 : a 2 6 = 175 := by
  have h := a_ss 1 4
  norm_num [f_2_5, f_1_7, f_1_6, f_2_4, f_1_5] at h
  exact h
theorem f_2_7 : a 2 7 = 260 := by
  have h := a_ss 1 5
  norm_num [f_2_6, f_1_8, f_1_7, f_2_5, f_1_6] at h
  exact h
theorem f_2_8 : a 2 8 = 369 := by
  have h := a_ss 1 6
  norm_num [f_2_7, f_1_9, f_1_8, f_2_6, f_1_7] at h
  exact h
theorem f_2_9 : a 2 9 = 505 := by
  have h := a_ss 1 7
  norm_num [f_2_8, f_1_10, f_1_9, f_2_7, f_1_8] at h
  exact h
theorem f_2_10 : a 2 10 = 671 := by
  have h := a_ss 1 8
  norm_num [f_2_9, f_1_11, f_1_10, f_2_8, f_1_9] at h
  exact h
theorem f_2_11 : a 2 11 = 870 := by
  have h := a_ss 1 9
  norm_num [f_2_10, f_1_12, f_1_11, f_2_9, f_1_10] at h
  exact h
theorem f_2_12 : a 2 12 = 1105 := by
  have h := a_ss 1 10
  norm_num [f_2_11, f_1_13, f_1_12, f_2_10, f_1_11] at h
  exact h
theorem f_2_13 : a 2 13 = 1379 := by
  have h := a_ss 1 11
  norm_num [f_2_12, f_1_14, f_1_13, f_2_11, f_1_12] at h
  exact h
theorem f_2_14 : a 2 14 = 1695 := by
  have h := a_ss 1 12
  norm_num [f_2_13, f_1_15, f_1_14, f_2_12, f_1_13] at h
  exact h
theorem f_3_0 : a 3 0 = 5 := by
  have h := a_s0 2
  norm_num [f_2_1] at h
  exact h
theorem f_3_1 : a 3 1 = 36 := by
  have h := a_s1 2
  norm_num [f_2_0, f_2_1, f_2_2] at h
  exact h
theorem f_3_2 : a 3 2 = 144 := by
  have h := a_ss 2 0
  norm_num [f_3_1, f_2_3, f_2_2, f_3_0, f_2_1] at h
  exact h
theorem f_3_3 : a 3 3 = 425 := by
  have h := a_ss 2 1
  norm_num [f_3_2, f_2_4, f_2_3, f_3_1, f_2_2] at h
  exact h
theorem f_3_4 : a 3 4 = 1035 := by
  have h := a_ss 2 2
  norm_num [f_3_3, f_2_5, f_2_4, f_3_2, f_2_3] at h
  exact h
theorem f_3_5 : a 3 5 = 2205 := by
  have h := a_ss 2 3
  norm_num [f_3_4, f_2_6, f_2_5, f_3_3, f_2_4] at h
  exact h
theorem f_3_6 : a 3 6 = 4256 := by
  have h := a_ss 2 4
  norm_num [f_3_5, f_2_7, f_2_6, f_3_4, f_2_5] at h
  exact h
theorem f_3_7 : a 3 7 = 7614 := by
  have h := a_ss 2 5
  norm_num [f_3_6, f_2_8, f_2_7, f_3_5, f_2_6] at h
  exact h
theorem f_3_8 : a 3 8 = 12825 := by
  have h := a_ss 2 6
  norm_num [f_3_7, f_2_9, f_2_8, f_3_6, f_2_7] at h
  exact h
theorem f_3_9 : a 3 9 = 20570 := by
  have h := a_ss 2 7
  norm_num [f_3_8, f_2_10, f_2_9, f_3_7, f_2_8] at h
  exact h
theorem f_3_10 : a 3 10 = 31680 := by
  have h := a_ss 2 8
  norm_num [f_3_9, f_2_11, f_2_10, f_3_8, f_2_9] at h
  exact h
theorem f_3_11 : a 3 11 = 47151 := by
  have h := a_ss 2 9
  norm_num [f_3_10, f_2_12, f_2_11, f_3_9, f_2_10] at h
  exact h
theorem f_3_12 : a 3 12 = 68159 := by
  have h := a_ss 2 10
  norm_num [f_3_11, f_2_13, f_2_12, f_3_10, f_2_11] at h
  exact h
theorem f_3_13 : a 3 13 = 96075 := by
  have h := a_ss 2 11
  norm_num [f_3_12, f_2_14, f_2_13, f_3_11, f_2_12] at h
  exact h
theorem f_4_0 : a 4 0 = 36 := by
  have h := a_s0 3
  norm_num [f_3_1] at h
  exact h
theorem f_4_1 : a 4 1 = 329 := by
  have h := a_s1 3
  norm_num [f_3_0, f_3_1, f_3_2] at h
  exact h
theorem f_4_2 : a 4 2 = 1645 := by
  have h := a_ss 3 0
  norm_num [f_4_1, f_3_3, f_3_2, f_4_0, f_3_1] at h
  exact h
theorem f_4_3 : a 4 3 = 5970 := by
  have h := a_ss 3 1
  norm_num [f_4_2, f_3_4, f_3_3, f_4_1, f_3_2] at h
  exact h
theorem f_4_4 : a 4 4 = 17605 := by
  have h := a_ss 3 2
  norm_num [f_4_3, f_3_5, f_3_4, f_4_2, f_3_3] at h
  exact h
theorem f_4_5 : a 4 5 = 44786 := by
  have h := a_ss 3 3
  norm_num [f_4_4, f_3_6, f_3_5, f_4_3, f_3_4] at h
  exact h
theorem f_4_6 : a 4 6 = 101934 := by
  have h := a_ss 3 4
  norm_num [f_4_5, f_3_7, f_3_6, f_4_4, f_3_5] at h
  exact h
theorem f_4_7 : a 4 7 = 212640 := by
  have h := a_ss 3 5
  norm_num [f_4_6, f_3_8, f_3_7, f_4_5, f_3_6] at h
  exact h
theorem f_4_8 : a 4 8 = 413490 := by
  have h := a_ss 3 6
  norm_num [f_4_7, f_3_9, f_3_8, f_4_6, f_3_7] at h
  exact h
theorem f_4_9 : a 4 9 = 758835 := by
  have h := a_ss 3 7
  norm_num [f_4_8, f_3_10, f_3_9, f_4_7, f_3_8] at h
  exact h
theorem f_4_10 : a 4 10 = 1326611 := by
  have h := a_ss 3 8
  norm_num [f_4_9, f_3_11, f_3_10, f_4_8, f_3_9] at h
  exact h
theorem f_4_11 : a 4 11 = 2225314 := by
  have h := a_ss 3 9
  norm_num [f_4_10, f_3_12, f_3_11, f_4_9, f_3_10] at h
  exact h
theorem f_4_12 : a 4 12 = 3602235 := by
  have h := a_ss 3 10
  norm_num [f_4_11, f_3_13, f_3_12, f_4_10, f_3_11] at h
  exact h
theorem f_5_0 : a 5 0 = 329 := by
  have h := a_s0 4
  norm_num [f_4_1] at h
  exact h
theorem f_5_1 : a 5 1 = 3655 := by
  have h := a_s1 4
  norm_num [f_4_0, f_4_1, f_4_2] at h
  exact h
theorem f_5_2 : a 5 2 = 21930 := by
  have h := a_ss 4 0
  norm_num [f_5_1, f_4_3, f_4_2, f_5_0, f_4_1] at h
  exact h
theorem f_5_3 : a 5 3 = 94360 := by
  have h := a_ss 4 1
  norm_num [f_5_2, f_4_4, f_4_3, f_5_1, f_4_2] at h
  exact h
theorem f_5_4 : a 5 4 = 326270 := by
  have h := a_ss 4 2
  norm_num [f_5_3, f_4_5, f_4_4, f_5_2, f_4_3] at h
  exact h
theorem f_5_5 : a 5 5 = 963459 := by
  have h := a_ss 4 3
  norm_num [f_5_4, f_4_6, f_4_5, f_5_3, f_4_4] at h
  exact h
theorem f_5_6 : a 5 6 = 2522310 := by
  have h := a_ss 4 4
  norm_num [f_5_5, f_4_7, f_4_6, f_5_4, f_4_5] at h
  exact h
theorem f_5_7 : a 5 7 = 6002535 := by
  have h := a_ss 4 5
  norm_num [f_5_6, f_4_8, f_4_7, f_5_5, f_4_6] at h
  exact h
theorem f_5_8 : a 5 8 = 13216995 := by
  have h := a_ss 4 6
  norm_num [f_5_7, f_4_9, f_4_8, f_5_6, f_4_7] at h
  exact h
theorem f_5_9 : a 5 9 = 27281540 := by
  have h := a_ss 4 7
  norm_num [f_5_8, f_4_10, f_4_9, f_5_7, f_4_8] at h
  exact h
theorem f_5_10 : a 5 10 = 53317264 := by
  have h := a_ss 4 8
  norm_num [f_5_9, f_4_11, f_4_10, f_5_8, f_4_9] at h
  exact h
theorem f_5_11 : a 5 11 = 99427965 := by
  have h := a_ss 4 9
  norm_num [f_5_10, f_4_12, f_4_11, f_5_9, f_4_10] at h
  exact h
theorem f_6_0 : a 6 0 = 3655 := by
  have h := a_s0 5
  norm_num [f_5_1] at h
  exact h
theorem f_6_1 : a 6 1 = 47844 := by
  have h := a_s1 5
  norm_num [f_5_0, f_5_1, f_5_2] at h
  exact h
theorem f_6_2 : a 6 2 = 334908 := by
  have h := a_ss 5 0
  norm_num [f_6_1, f_5_3, f_5_2, f_6_0, f_5_1] at h
  exact h
theorem f_6_3 : a 6 3 = 1665902 := by
  have h := a_ss 5 1
  norm_num [f_6_2, f_5_4, f_5_3, f_6_1, f_5_2] at h
  exact h
theorem f_6_4 : a 6 4 = 6603471 := by
  have h := a_ss 5 2
  norm_num [f_6_3, f_5_5, f_5_4, f_6_2, f_5_3] at h
  exact h
theorem f_6_5 : a 6 5 = 22183875 := by
  have h := a_ss 5 3
  norm_num [f_6_4, f_5_6, f_5_5, f_6_3, f_5_4] at h
  exact h
theorem f_6_6 : a 6 6 = 65611623 := by
  have h := a_ss 5 4
  norm_num [f_6_5, f_5_7, f_5_6, f_6_4, f_5_5] at h
  exact h
theorem f_6_7 : a 6 7 = 175279896 := by
  have h := a_ss 5 5
  norm_num [f_6_6, f_5_8, f_5_7, f_6_5, f_5_6] at h
  exact h
theorem f_6_8 : a 6 8 = 430748604 := by
  have h := a_ss 5 6
  norm_num [f_6_7, f_5_9, f_5_8, f_6_6, f_5_7] at h
  exact h
theorem f_6_9 : a 6 9 = 987073087 := by
  have h := a_ss 5 7
  norm_num [f_6_8, f_5_10, f_5_9, f_6_7, f_5_8] at h
  exact h
theorem f_6_10 : a 6 10 = 2131214085 := by
  have h := a_ss 5 8
  norm_num [f_6_9, f_5_11, f_5_10, f_6_8, f_5_9] at h
  exact h
theorem f_7_0 : a 7 0 = 47844 := by
  have h := a_s0 6
  norm_num [f_6_1] at h
  exact h
theorem f_7_1 : a 7 1 = 721315 := by
  have h := a_s1 6
  norm_num [f_6_0, f_6_1, f_6_2] at h
  exact h
theorem f_7_2 : a 7 2 = 5770520 := by
  have h := a_ss 6 0
  norm_num [f_7_1, f_6_3, f_6_2, f_7_0, f_6_1] at h
  exact h
theorem f_7_3 : a 7 3 = 32570811 := by
  have h := a_ss 6 1
  norm_num [f_7_2, f_6_4, f_6_3, f_7_1, f_6_2] at h
  exact h
theorem f_7_4 : a 7 4 = 145542495 := by
  have h := a_ss 6 2
  norm_num [f_7_3, f_6_5, f_6_4, f_7_2, f_6_3] at h
  exact h
theorem f_7_5 : a 7 5 = 547868013 := by
  have h := a_ss 6 3
  norm_num [f_7_4, f_6_6, f_6_5, f_7_3, f_6_4] at h
  exact h
theorem f_7_6 : a 7 6 = 1805666940 := by
  have h := a_ss 6 4
  norm_num [f_7_5, f_6_7, f_6_6, f_7_4, f_6_5] at h
  exact h
theorem f_7_7 : a 7 7 = 5348107050 := by
  have h := a_ss 6 5
  norm_num [f_7_6, f_6_8, f_6_7, f_7_5, f_6_6] at h
  exact h
theorem f_7_8 : a 7 8 = 14503496007 := by
  have h := a_ss 6 6
  norm_num [f_7_7, f_6_9, f_6_8, f_7_6, f_6_7] at h
  exact h
theorem f_7_9 : a 7 9 = 36518116635 := by
  have h := a_ss 6 7
  norm_num [f_7_8, f_6_10, f_6_9, f_7_7, f_6_8] at h
  exact h
theorem f_8_0 : a 8 0 = 721315 := by
  have h := a_s0 7
  norm_num [f_7_1] at h
  exact h
theorem f_8_1 : a 8 1 = 12310199 := by
  have h := a_s1 7
  norm_num [f_7_0, f_7_1, f_7_2] at h
  exact h
theorem f_8_2 : a 8 2 = 110791791 := by
  have h := a_ss 7 0
  norm_num [f_8_1, f_7_3, f_7_2, f_8_0, f_7_1] at h
  exact h
theorem f_8_3 : a 8 3 = 699501450 := by
  have h := a_ss 7 1
  norm_num [f_8_2, f_7_4, f_7_3, f_8_1, f_7_2] at h
  exact h
theorem f_8_4 : a 8 4 = 3477952005 := by
  have h := a_ss 7 2
  norm_num [f_8_3, f_7_5, f_7_4, f_8_2, f_7_3] at h
  exact h
theorem f_8_5 : a 8 5 = 14496606630 := by
  have h := a_ss 7 3
  norm_num [f_8_4, f_7_6, f_7_5, f_8_3, f_7_4] at h
  exact h
theorem f_8_6 : a 8 6 = 52665876978 := by
  have h := a_ss 7 4
  norm_num [f_8_5, f_7_7, f_7_6, f_8_4, f_7_5] at h
  exact h
theorem f_8_7 : a 8 7 = 171232032972 := by
  have h := a_ss 7 5
  norm_num [f_8_6, f_7_8, f_7_7, f_8_5, f_7_6] at h
  exact h
theorem f_8_8 : a 8 8 = 507781377675 := by
  have h := a_ss 7 6
  norm_num [f_8_7, f_7_9, f_7_8, f_8_6, f_7_7] at h
  exact h
theorem f_9_0 : a 9 0 = 12310199 := by
  have h := a_s0 8
  norm_num [f_8_1] at h
  exact h
theorem f_9_1 : a 9 1 = 234615096 := by
  have h := a_s1 8
  norm_num [f_8_0, f_8_1, f_8_2] at h
  exact h
theorem f_9_2 : a 9 2 = 2346150960 := by
  have h := a_ss 8 0
  norm_num [f_9_1, f_8_3, f_8_2, f_9_0, f_8_1] at h
  exact h
theorem f_9_3 : a 9 3 = 16381782285 := by
  have h := a_ss 8 1
  norm_num [f_9_2, f_8_4, f_8_3, f_9_1, f_8_2] at h
  exact h
theorem f_9_4 : a 9 4 = 89688140190 := by
  have h := a_ss 8 2
  norm_num [f_9_3, f_8_5, f_8_4, f_9_2, f_8_3] at h
  exact h
theorem f_9_5 : a 9 5 = 409984678818 := by
  have h := a_ss 8 3
  norm_num [f_9_4, f_8_6, f_8_5, f_9_3, f_8_4] at h
  exact h
theorem f_9_6 : a 9 6 = 1627406793012 := by
  have h := a_ss 8 4
  norm_num [f_9_5, f_8_7, f_8_6, f_9_4, f_8_5] at h
  exact h
theorem f_9_7 : a 9 7 = 5761121574780 := by
  have h := a_ss 8 5
  norm_num [f_9_6, f_8_8, f_8_7, f_9_5, f_8_6] at h
  exact h
theorem f_10_0 : a 10 0 = 234615096 := by
  have h := a_s0 9
  norm_num [f_9_1] at h
  exact h
theorem f_10_1 : a 10 1 = 4939227215 := by
  have h := a_s1 9
  norm_num [f_9_0, f_9_1, f_9_2] at h
  exact h
theorem f_10_2 : a 10 2 = 54331499365 := by
  have h := a_ss 9 0
  norm_num [f_10_1, f_9_3, f_9_2, f_10_0, f_9_1] at h
  exact h
theorem f_10_3 : a 10 3 = 415677136380 := by
  have h := a_ss 9 1
  norm_num [f_10_2, f_9_4, f_9_3, f_10_1, f_9_2] at h
  exact h
theorem f_10_4 : a 10 4 = 2484575389010 := by
  have h := a_ss 9 2
  norm_num [f_10_3, f_9_5, f_9_4, f_10_2, f_9_3] at h
  exact h
theorem f_10_5 : a 10 5 = 12357679145812 := by
  have h := a_ss 9 3
  norm_num [f_10_4, f_9_6, f_9_5, f_10_3, f_9_4] at h
  exact h
theorem f_10_6 : a 10 6 = 53204177846820 := by
  have h := a_ss 9 4
  norm_num [f_10_5, f_9_7, f_9_6, f_10_4, f_9_5] at h
  exact h
theorem f_11_0 : a 11 0 = 4939227215 := by
  have h := a_s0 10
  norm_num [f_10_1] at h
  exact h
theorem f_11_1 : a 11 1 = 113836841041 := by
  have h := a_s1 10
  norm_num [f_10_0, f_10_1, f_10_2] at h
  exact h
theorem f_11_2 : a 11 2 = 1366042092492 := by
  have h := a_ss 10 0
  norm_num [f_11_1, f_10_3, f_10_2, f_11_0, f_10_1] at h
  exact h
theorem f_11_3 : a 11 3 = 11363848990208 := by
  have h := a_ss 10 1
  norm_num [f_11_2, f_10_4, f_10_3, f_11_1, f_10_2] at h
  exact h
theorem f_11_4 : a 11 4 = 73627427197324 := by
  have h := a_ss 10 2
  norm_num [f_11_3, f_10_5, f_10_4, f_11_2, f_10_3] at h
  exact h
theorem f_11_5 : a 11 5 = 395812252145310 := by
  have h := a_ss 10 3
  norm_num [f_11_4, f_10_6, f_10_5, f_11_3, f_10_4] at h
  exact h
theorem f_12_0 : a 12 0 = 113836841041 := by
  have h := a_s0 11
  norm_num [f_11_1] at h
  exact h
theorem f_12_1 : a 12 1 = 2850860253240 := by
  have h := a_s1 11
  norm_num [f_11_0, f_11_1, f_11_2] at h
  exact h
theorem f_12_2 : a 12 2 = 37061183292120 := by
  have h := a_ss 11 0
  norm_num [f_12_1, f_11_3, f_11_2, f_12_0, f_11_1] at h
  exact h
theorem f_12_3 : a 12 3 = 333055710242164 := by
  have h := a_ss 11 1
  norm_num [f_12_2, f_11_4, f_11_3, f_12_1, f_11_2] at h
  exact h
theorem f_12_4 : a 12 4 = 2324965638119670 := by
  have h := a_ss 11 2
  norm_num [f_12_3, f_11_5, f_11_4, f_12_2, f_11_3] at h
  exact h
theorem f_13_0 : a 13 0 = 2850860253240 := by
  have h := a_s0 12
  norm_num [f_12_1] at h
  exact h
theorem f_13_1 : a 13 1 = 77087063678521 := by
  have h := a_s1 12
  norm_num [f_12_0, f_12_1, f_12_2] at h
  exact h
theorem f_13_2 : a 13 2 = 1079218891499294 := by
  have h := a_ss 12 0
  norm_num [f_13_1, f_12_3, f_12_2, f_13_0, f_12_1] at h
  exact h
theorem f_13_3 : a 13 3 = 10419107324364375 := by
  have h := a_ss 12 1
  norm_num [f_13_2, f_12_4, f_12_3, f_13_1, f_12_2] at h
  exact h
theorem f_14_0 : a 14 0 = 77087063678521 := by
  have h := a_s0 13
  norm_num [f_13_1] at h
  exact h
theorem f_14_1 : a 14 1 = 2238375706930349 := by
  have h := a_s1 13
  norm_num [f_13_0, f_13_1, f_13_2] at h
  exact h
theorem f_14_2 : a 14 2 = 33575635603955235 := by
  have h := a_ss 13 0
  norm_num [f_14_1, f_13_3, f_13_2, f_14_0, f_13_1] at h
  exact h
theorem f_15_0 : a 15 0 = 2238375706930349 := by
  have h := a_s0 14
  norm_num [f_14_1] at h
  exact h
theorem f_15_1 : a 15 1 = 69466733978519340 := by
  have h := a_s1 14
  norm_num [f_14_0, f_14_1, f_14_2] at h
  exact h
theorem f_16_0 : a 16 0 = 69466733978519340 := by
  have h := a_s0 15
  norm_num [f_15_1] at h
  exact h

end OMA.W234111

theorem OMA.solution : type_of% @OMA.S_mo_234111.main := by
  open OMA.W234111 in
  refine ⟨f_0_0, f_1_0, ?_⟩
  intro m hm
  interval_cases m <;> norm_num [f_0_0, f_1_0, f_2_0, f_3_0, f_4_0, f_5_0, f_6_0, f_7_0, f_8_0, f_9_0, f_10_0, f_11_0, f_12_0, f_13_0, f_14_0, f_15_0, f_16_0]
