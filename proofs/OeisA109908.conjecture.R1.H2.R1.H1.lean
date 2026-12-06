import OMAReductions.R_OeisA109908_conjecture_R1_H2_R1
import Mathlib

open OeisA109908
/-! Each `t ≤ 2000` is settled by an explicit witness; primality is checked by `norm_num`. -/

set_option maxHeartbeats 40000000 in
theorem OMA.solution : OMA.R_OeisA109908_conjecture_R1_H2_R1.H1 := by
  intro t h0 h1 h2 hN
  interval_cases t
  · omega
  · omega
  · exfalso; exact h1 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 71, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 131, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 167, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨8, 383, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 167, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 251, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 263, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 191, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 311, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 223, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 431, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 239, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 263, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 743, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 419, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 443, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 311, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 491, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 503, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 359, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 367, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 383, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 587, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 599, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨12, 2063, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 431, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨11, 2111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 463, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 479, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 487, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 503, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 991, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 1259, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨10, 2399, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1319, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 839, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 2111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 863, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1151, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 599, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 1499, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 631, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 947, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 647, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 983, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1619, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1327, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 1031, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1699, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 719, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 1091, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 743, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 2207, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1151, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1163, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 4271, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1187, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1583, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1979, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 823, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 839, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1259, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 863, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 887, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 1759, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3023, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 911, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 2711, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3163, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 1427, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 983, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 1499, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1511, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1523, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1031, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 1559, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1571, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1063, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1607, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 3191, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2719, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨11, 5807, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨7, 3863, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1151, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2287, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 2879, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4003, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 1787, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 1811, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1223, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 1847, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4799, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨7, 4283, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 1931, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1303, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 1319, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1327, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3911, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2003, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2671, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 1367, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 2063, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4079, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1399, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2099, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1423, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 1439, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨4, 2879, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 11423, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 1487, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 2243, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1511, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2267, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3023, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3779, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1543, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 8831, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1559, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 2351, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1583, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3919, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3167, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1607, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 2423, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4019, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 4079, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1663, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 4139, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3343, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2531, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2543, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 2579, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2591, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 14543, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 9239, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 5231, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1783, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 5279, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2687, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 1823, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨7, 6299, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1847, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 5471, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 8999, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1871, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1879, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 4679, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2843, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 5639, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 7487, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 2903, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1951, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 2939, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 2963, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4919, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1999, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2999, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3011, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3023, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 2039, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5059, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 2063, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨4, 4127, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2087, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨12, 12143, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 6287, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3191, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2143, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4271, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 8447, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 5399, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5419, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 2207, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5479, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3323, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5519, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 3359, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3371, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 8863, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6719, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3407, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2287, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨18, 19583, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2311, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨9, 10223, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨10, 11399, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2351, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3527, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 5879, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2383, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4751, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2399, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4783, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4799, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2423, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4831, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 2447, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨12, 14303, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 16631, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 8539, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3719, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 9791, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2503, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 3767, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3779, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5039, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2543, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 6359, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 3863, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2591, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 3911, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3923, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 3947, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨4, 5279, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2663, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2671, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4007, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2687, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 6679, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 9323, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2711, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2719, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 4091, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 9463, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5471, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4127, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2767, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5519, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 6899, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨9, 12347, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 6959, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4211, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 9743, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 7019, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 4271, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4283, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 2879, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 2903, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨4, 5807, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2927, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨7, 10163, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 17231, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 4451, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4463, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 2999, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 7459, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 3023, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 8999, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 7559, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 4583, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 22259, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨4, 6143, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 13679, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4643, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 3119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 4703, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 3167, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4751, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11003, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3191, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4787, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 9551, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 12703, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 8039, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 4871, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 26723, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3271, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 9743, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4919, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4931, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4943, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 8219, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨8, 13151, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3343, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 14831, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3359, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5039, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5051, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 27743, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 5087, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3407, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 10151, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 20063, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 28151, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨4, 6863, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5171, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3463, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 6911, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 10343, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 5231, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 8699, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 10463, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3527, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 7039, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5303, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 8819, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 5351, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3583, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 7151, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5387, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3607, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 3623, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3631, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 9059, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 5483, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3671, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5507, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 5531, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 9199, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 16451, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3719, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨8, 14783, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨4, 7487, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3767, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5651, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 9419, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 9439, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 5711, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3823, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 11399, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 9539, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3847, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 3863, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 9619, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5807, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 15359, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 5843, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3911, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3919, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5879, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 15551, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3943, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 5927, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨4, 7919, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 32843, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 4007, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨12, 23663, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 17891, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6047, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 10079, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 10099, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 4079, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 10159, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6131, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6143, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 4127, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 20359, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6203, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 41999, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨9, 18539, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6263, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 6287, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6299, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 6323, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4231, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 8447, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6359, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨7, 14783, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4271, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨4, 8543, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 12791, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14923, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14951, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 10739, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4327, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6491, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 10799, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 12983, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 10859, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6551, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6563, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4391, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 10979, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4423, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 8831, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 19727, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4447, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 41039, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4463, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 6719, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨13, 28703, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 20051, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4519, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 6791, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6803, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15791, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6827, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨18, 40031, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4583, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4591, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15959, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6899, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨13, 29483, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 11519, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4639, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6959, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6971, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4663, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 4679, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 4703, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 9391, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 23279, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7079, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 7103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4751, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 14207, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7151, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4783, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 4799, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 11959, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨12, 28463, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4831, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 14447, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 9679, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7283, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4871, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7307, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 7331, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4903, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 4919, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨4, 9839, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4943, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4951, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 9887, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4967, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7451, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 29423, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 14879, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 7499, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 12479, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5023, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 17471, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5039, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7559, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 7583, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 5087, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 7643, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 22751, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 10223, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7691, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7703, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 7727, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5167, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 12899, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 12919, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18059, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 12959, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 10399, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7823, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5231, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18199, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 10463, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 15671, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7883, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18311, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5279, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨4, 10559, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5303, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 13259, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨10, 26399, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5351, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨21, 54851, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 13399, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 5399, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 8123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 8147, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 21599, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨12, 32303, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5471, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5479, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8219, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8231, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5503, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 24551, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5519, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 8291, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 13799, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 11071, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 11087, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 13859, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 8363, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5591, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨13, 35879, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 22271, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5623, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 5639, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5647, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 11279, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 33503, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 11311, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 14159, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 8543, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5711, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 28279, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 11423, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 22751, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5743, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 8627, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨4, 11519, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5783, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5791, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 5807, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 14479, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 42899, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 14519, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5839, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 17471, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8783, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 5879, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8819, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8831, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5903, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 20551, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 5927, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨7, 20663, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 60899, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 11887, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 11903, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8951, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8963, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 14939, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6007, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨23, 67343, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 6047, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 29959, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 44699, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 18119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6079, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 12143, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 18191, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 15199, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 36191, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 45119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨4, 12239, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6143, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 9239, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 27539, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 21503, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 27611, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6199, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 21587, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9311, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9323, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨8, 24767, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6247, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9371, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6263, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6271, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 12527, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6287, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9431, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 46499, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6311, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 9491, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6343, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 12671, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6359, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨8, 25343, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 15919, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 15959, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 12799, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9623, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 44351, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 35023, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 66107, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 35111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 22483, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 12911, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 16139, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9719, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 9743, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 9767, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 25919, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 9803, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6551, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 16339, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9839, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9851, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 39023, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 6599, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 19751, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9923, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨8, 26399, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨10, 32999, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 16619, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 19991, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6703, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 6719, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10079, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 10103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 36739, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 13487, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10139, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 10163, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6791, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 13567, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 10211, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6823, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 20399, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10247, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10259, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10271, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6863, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6871, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 20543, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 17159, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10331, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10343, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6911, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 10391, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 17299, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 20759, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6959, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6967, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 6983, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 10487, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10499, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨7, 24443, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 17519, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7039, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 17579, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 17599, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 7079, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 10631, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 10667, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7127, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨13, 45863, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7151, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 10739, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 49559, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 77263, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 25031, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 17939, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨10, 35759, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 28703, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 14431, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 7247, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 10883, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 18119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨4, 14543, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 32579, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 18199, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 21863, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10979, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 11003, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7351, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11027, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 40127, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨7, 25703, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 22079, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11087, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 14783, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 33119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 79903, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 18539, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 11171, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 29663, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 22343, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7487, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 18679, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11243, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 18719, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 33587, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 22511, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 26263, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 7559, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 18859, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11351, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7583, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7591, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 7607, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11411, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11423, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 41579, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨4, 15263, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11471, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11483, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 26711, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 19139, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 7703, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 15391, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 7727, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 15439, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 68543, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 19319, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7759, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 34703, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 19379, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 27103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 15551, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 34847, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 7823, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 19559, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 11783, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 35171, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 11831, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 19699, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 15791, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7919, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨10, 39359, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11903, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7951, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11927, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11939, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 15919, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 27803, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 19919, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 12011, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 27943, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 8039, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 12071, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 32063, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 16111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12107, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8087, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 12143, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 28279, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 16223, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 44351, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12203, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 12227, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8167, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 12263, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨7, 28559, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 24527, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 12323, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8231, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12347, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 24671, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8263, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 20639, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8287, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25, 101399, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 33023, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨4, 16607, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12479, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12491, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12503, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 57791, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12527, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12539, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 20879, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 20899, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 29231, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 20939, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 20959, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 8423, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 12647, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8447, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨7, 29483, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 37871, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨4, 16943, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 21179, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12743, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 25463, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8527, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 8543, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 21319, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨9, 38303, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 21379, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 63599, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 21419, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8599, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12899, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12911, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8623, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 17231, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 34367, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨9, 38699, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8663, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 13007, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 47387, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 17359, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 13043, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 123191, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨9, 39023, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 26111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 13103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 17471, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 13127, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 21859, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 8783, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 17551, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 13187, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8807, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 17599, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 56783, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8831, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 13259, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 22079, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8863, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 30911, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 35327, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨8, 35423, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 17791, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 22259, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 17839, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27, 118043, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8951, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨4, 17903, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 13451, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 13463, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 26879, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8999, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 26951, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 13523, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨8, 35999, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 40499, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 31583, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 22619, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 18127, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 22679, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 18191, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 22739, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 13691, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 36383, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9151, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 22859, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 13763, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 27479, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 13799, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 27551, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 32143, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16, 72959, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9239, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 13859, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 41399, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 13883, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 23159, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨7, 32423, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9311, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨7, 32507, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 23279, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9343, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 23339, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 32647, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 23399, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9391, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 23459, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 28151, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 32843, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9431, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 14159, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 42299, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9463, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 18911, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9479, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 42443, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 14243, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 28463, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 56687, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 37951, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14303, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9551, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 23879, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 23899, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 14387, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 19183, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14411, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9623, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9631, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14447, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 52667, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨12, 57503, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 43271, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9679, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14519, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 24179, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14543, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 19391, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9719, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 19423, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 9743, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 19471, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14627, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9767, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 24379, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 105863, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9791, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 14699, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 53591, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14723, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 9839, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14759, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 14783, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9871, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 9887, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 14843, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 44351, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14867, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 14891, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 24799, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 29759, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 83639, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 14951, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 74099, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 10007, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨12, 59663, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 54779, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨4, 20063, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 30071, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15083, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 10079, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 20143, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 10103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨7, 35279, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 70223, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 40351, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 35363, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10151, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10159, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 30431, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15263, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 15287, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨4, 20399, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10223, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨9, 45827, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10247, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 20479, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15383, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10271, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 25639, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 25679, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10303, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 30839, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15467, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 10343, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 15527, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 87107, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15551, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 51599, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10391, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10399, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 51719, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 31151, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 25999, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 46691, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15647, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 10463, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 26119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 67547, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10487, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15731, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 77999, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 47051, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15767, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 21023, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15791, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15803, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 10559, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10567, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 47339, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 26399, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 36931, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 10607, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 26479, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15923, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10631, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 15959, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15971, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10663, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 79259, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 16007, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 26699, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10711, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 16067, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 26759, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 16091, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 16103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 32159, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 16127, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 26879, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 42943, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 10799, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨4, 21599, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 16223, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨4, 21647, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10847, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨25, 133499, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 59399, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 16319, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 27179, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10903, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16, 86399, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 27239, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 27259, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 27299, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨9, 49103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 16451, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 38303, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 49211, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 27479, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 54799, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 16547, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨20, 109199, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11071, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 16607, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11087, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 16631, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 38723, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 60719, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 33287, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 16691, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 16703, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 22271, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11159, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 22303, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 16763, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 27919, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 16787, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 77783, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 16811, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 16823, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 28019, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 33647, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 16871, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 16883, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 11279, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 16943, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 33863, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 16979, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 22639, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 39563, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11351, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨10, 56519, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 34031, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11383, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 22751, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11399, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 17099, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 11423, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 68111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 101807, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11447, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 28579, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 17183, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11471, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨4, 22943, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 17231, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11503, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 34439, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11519, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11527, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 17291, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 97103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 28859, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨33, 187043, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 34679, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 17387, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 28979, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 40543, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 57839, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 52127, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 17471, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 17483, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 17519, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨7, 40823, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 64019, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11719, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 35111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11743, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 17627, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 41047, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 87539, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11783, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 35279, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 11807, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 23599, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 41243, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11831, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨11, 64811, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11863, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 17807, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11887, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 35591, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11903, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 59239, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 41579, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11927, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 17891, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 17903, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 29819, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11959, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 29879, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 47743, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 35879, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 17987, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨8, 47903, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 35999, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 18047, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 18059, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 83719, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 42083, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12071, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 18131, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 18143, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 54251, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 18191, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12143, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 36383, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 48479, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨12, 72623, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 36479, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 18287, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 36527, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 18311, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 42643, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 36599, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12239, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 30559, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 12263, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 103291, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 36767, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 18443, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 127679, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨4, 24623, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 55259, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12343, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 24671, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 30839, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 18539, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 55439, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 73823, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨14, 86183, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨15, 92399, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 31019, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 24847, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 43427, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 18671, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 49663, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 55871, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12479, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 18731, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12503, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12511, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 12527, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 18803, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 31319, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 25087, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 31379, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12583, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨8, 50207, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 18899, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨20, 124799, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 37799, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 12647, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 37871, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 75503, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12671, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨4, 25343, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19031, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12703, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨17, 107099, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨4, 25439, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12743, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 38183, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19139, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 38231, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19163, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12791, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12799, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 25583, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19211, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12823, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 44771, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 57527, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨4, 25679, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 32099, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 32119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 38543, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19319, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨12, 76943, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12911, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12919, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19379, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19391, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19403, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 45191, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12959, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12967, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 12983, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 25951, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 38903, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 13007, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 25999, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25, 160499, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 58391, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 39023, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19559, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19571, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 13063, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 26111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 52127, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 13103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 32719, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 13127, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨7, 45863, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 13151, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 13159, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19739, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19751, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 13183, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 32939, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨4, 26399, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 32999, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 39623, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 72467, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 26479, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 79103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 33119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 72643, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19919, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 33179, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 33199, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 39863, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 13327, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19991, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 112403, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨4, 26687, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 13367, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 20063, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 73259, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨4, 26783, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 33479, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 20147, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 26863, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 26879, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 13463, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 33619, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 26927, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 13487, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20231, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 47123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 93911, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 40487, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 53951, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 67399, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 20327, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 13567, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨12, 81023, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 13591, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 20399, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20411, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 47543, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 34019, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨20, 135119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20483, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 47711, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 13679, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 13687, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 61379, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20543, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 13711, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 34259, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨7, 47963, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 13751, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 20639, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 41231, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20663, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 13799, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 34499, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 13831, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20747, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20759, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20771, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 48383, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 41519, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 13879, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 34679, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 13903, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 34739, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 20903, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 34819, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 13967, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 20963, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 34919, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 13999, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 27983, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21011, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21023, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 42023, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 42071, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 35099, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 14087, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 63179, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21143, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 42239, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 49279, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21179, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21191, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14143, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 14159, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 42407, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 28319, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 56543, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 28351, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 14207, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 56671, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21323, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26, 182519, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21347, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨14, 99119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21383, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 42719, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21407, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21419, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 14303, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 21467, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14327, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21491, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21503, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 78539, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 28687, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 35879, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21563, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 28751, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21587, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 14423, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 21647, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14447, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 28879, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21683, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 43319, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 43391, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14503, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 50651, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14519, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 29023, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 93911, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14543, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14551, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 21839, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21851, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21863, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14591, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 29167, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 21911, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 51043, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 29231, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14639, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 36559, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 36599, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 29311, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 29327, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 65843, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨12, 87743, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 65951, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22067, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22079, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22091, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 124303, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 44159, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14759, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14767, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 66239, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14783, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 36919, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 29567, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 66383, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨12, 88463, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14831, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22247, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22259, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22271, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22283, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 44519, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14879, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14887, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 22343, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 22367, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 44687, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22391, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 52163, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14951, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 37339, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨5, 37379, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14983, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨9, 67247, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 22511, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 126683, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15031, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨8, 59999, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22571, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 52583, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 37619, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 52639, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 45191, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22643, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 45263, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22679, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22691, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 37799, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 30271, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 22739, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨7, 53003, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 68111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 22811, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 60703, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 30431, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 38039, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22859, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22871, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15263, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 15287, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 30559, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22943, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 38219, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15319, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 45887, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 61151, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 23003, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 30671, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15359, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 15383, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 23099, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 61471, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨28, 213023, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 46199, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 46271, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 130423, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 30911, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 38639, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 84787, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 38699, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨10, 77279, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15527, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 23291, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25, 191999, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15551, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15559, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 23339, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 108359, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15583, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 31151, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 46703, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15607, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 46751, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 62303, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 31231, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 15647, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 39079, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 77999, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15671, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15679, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 54767, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 23531, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 39199, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 31391, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 23567, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 47111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 23603, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exfalso; exact h2 (by norm_num)
  · exact ⟨2, 15767, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 86371, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 23663, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15791, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 23687, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨6, 47351, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15823, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 23747, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨18, 141551, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 141623, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 39619, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 31727, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15887, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨22, 173183, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 39719, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; exact h2 (by norm_num)
  · exact ⟨3, 23879, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 39779, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 39799, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 55691, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15959, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 47807, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 79559, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 63743, by norm_num, by norm_num, by norm_num, by norm_num⟩
