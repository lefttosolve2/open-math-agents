import OMAReductions.R_oeis_a218007_R1

private abbrev Goal218 (n : ℕ) : Prop :=
  ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧ (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t = n

private lemma forall_of_Forall {P : ℕ → Prop} {l : List ℕ} (h : List.Forall P l) : ∀ x ∈ l, P x := by
  induction l with
  | nil => intro _ hx; simp at hx
  | cons a t ih =>
    cases t with
    | nil =>
      intro x hx
      simp only [List.mem_singleton] at hx
      rw [hx]
      exact h
    | cons b u =>
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact h.1
      · exact ih h.2 x (List.mem_cons.mpr hx)

private def ps_0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
private lemma ps_0_prime : ∀ p ∈ ps_0, p.Prime := by
  refine forall_of_Forall (l := ps_0) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_1 : List ℕ := [53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
private lemma ps_1_prime : ∀ p ∈ ps_1, p.Prime := by
  refine forall_of_Forall (l := ps_1) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_2 : List ℕ := [101, 103, 107, 109, 113, 127, 131, 137, 139, 149]
private lemma ps_2_prime : ∀ p ∈ ps_2, p.Prime := by
  refine forall_of_Forall (l := ps_2) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_3 : List ℕ := [151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199]
private lemma ps_3_prime : ∀ p ∈ ps_3, p.Prime := by
  refine forall_of_Forall (l := ps_3) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_4 : List ℕ := [211, 223, 227, 229, 233, 239, 241]
private lemma ps_4_prime : ∀ p ∈ ps_4, p.Prime := by
  refine forall_of_Forall (l := ps_4) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_5 : List ℕ := [251, 257, 263, 269, 271, 277, 281, 283, 293]
private lemma ps_5_prime : ∀ p ∈ ps_5, p.Prime := by
  refine forall_of_Forall (l := ps_5) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_6 : List ℕ := [307, 311, 313, 317, 331, 337, 347, 349]
private lemma ps_6_prime : ∀ p ∈ ps_6, p.Prime := by
  refine forall_of_Forall (l := ps_6) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_7 : List ℕ := [353, 359, 367, 373, 379, 383, 389, 397]
private lemma ps_7_prime : ∀ p ∈ ps_7, p.Prime := by
  refine forall_of_Forall (l := ps_7) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_8 : List ℕ := [401, 409, 419, 421, 431, 433, 439, 443, 449]
private lemma ps_8_prime : ∀ p ∈ ps_8, p.Prime := by
  refine forall_of_Forall (l := ps_8) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_9 : List ℕ := [457, 461, 463, 467, 479, 487, 491, 499]
private lemma ps_9_prime : ∀ p ∈ ps_9, p.Prime := by
  refine forall_of_Forall (l := ps_9) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_10 : List ℕ := [503, 509, 521, 523, 541, 547]
private lemma ps_10_prime : ∀ p ∈ ps_10, p.Prime := by
  refine forall_of_Forall (l := ps_10) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_11 : List ℕ := [557, 563, 569, 571, 577, 587, 593, 599]
private lemma ps_11_prime : ∀ p ∈ ps_11, p.Prime := by
  refine forall_of_Forall (l := ps_11) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_12 : List ℕ := [601, 607, 613, 617, 619, 631, 641, 643, 647]
private lemma ps_12_prime : ∀ p ∈ ps_12, p.Prime := by
  refine forall_of_Forall (l := ps_12) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_13 : List ℕ := [653, 659, 661, 673, 677, 683, 691]
private lemma ps_13_prime : ∀ p ∈ ps_13, p.Prime := by
  refine forall_of_Forall (l := ps_13) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_14 : List ℕ := [701, 709, 719, 727, 733, 739, 743]
private lemma ps_14_prime : ∀ p ∈ ps_14, p.Prime := by
  refine forall_of_Forall (l := ps_14) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_15 : List ℕ := [751, 757, 761, 769, 773, 787, 797]
private lemma ps_15_prime : ∀ p ∈ ps_15, p.Prime := by
  refine forall_of_Forall (l := ps_15) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_16 : List ℕ := [809, 811, 821, 823, 827, 829, 839]
private lemma ps_16_prime : ∀ p ∈ ps_16, p.Prime := by
  refine forall_of_Forall (l := ps_16) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_17 : List ℕ := [853, 857, 859, 863, 877, 881, 883, 887]
private lemma ps_17_prime : ∀ p ∈ ps_17, p.Prime := by
  refine forall_of_Forall (l := ps_17) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_18 : List ℕ := [907, 911, 919, 929, 937, 941, 947]
private lemma ps_18_prime : ∀ p ∈ ps_18, p.Prime := by
  refine forall_of_Forall (l := ps_18) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_19 : List ℕ := [953, 967, 971, 977, 983, 991, 997]
private lemma ps_19_prime : ∀ p ∈ ps_19, p.Prime := by
  refine forall_of_Forall (l := ps_19) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_20 : List ℕ := [1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049]
private lemma ps_20_prime : ∀ p ∈ ps_20, p.Prime := by
  refine forall_of_Forall (l := ps_20) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_21 : List ℕ := [1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097]
private lemma ps_21_prime : ∀ p ∈ ps_21, p.Prime := by
  refine forall_of_Forall (l := ps_21) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_22 : List ℕ := [1103, 1109, 1117, 1123, 1129]
private lemma ps_22_prime : ∀ p ∈ ps_22, p.Prime := by
  refine forall_of_Forall (l := ps_22) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_23 : List ℕ := [1151, 1153, 1163, 1171, 1181, 1187, 1193]
private lemma ps_23_prime : ∀ p ∈ ps_23, p.Prime := by
  refine forall_of_Forall (l := ps_23) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_24 : List ℕ := [1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249]
private lemma ps_24_prime : ∀ p ∈ ps_24, p.Prime := by
  refine forall_of_Forall (l := ps_24) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_25 : List ℕ := [1259, 1277, 1279, 1283, 1289, 1291, 1297]
private lemma ps_25_prime : ∀ p ∈ ps_25, p.Prime := by
  refine forall_of_Forall (l := ps_25) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_26 : List ℕ := [1301, 1303, 1307, 1319, 1321, 1327]
private lemma ps_26_prime : ∀ p ∈ ps_26, p.Prime := by
  refine forall_of_Forall (l := ps_26) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_27 : List ℕ := [1361, 1367, 1373, 1381, 1399]
private lemma ps_27_prime : ∀ p ∈ ps_27, p.Prime := by
  refine forall_of_Forall (l := ps_27) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_28 : List ℕ := [1409, 1423, 1427, 1429, 1433, 1439, 1447]
private lemma ps_28_prime : ∀ p ∈ ps_28, p.Prime := by
  refine forall_of_Forall (l := ps_28) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_29 : List ℕ := [1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499]
private lemma ps_29_prime : ∀ p ∈ ps_29, p.Prime := by
  refine forall_of_Forall (l := ps_29) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_30 : List ℕ := [1511, 1523, 1531, 1543, 1549]
private lemma ps_30_prime : ∀ p ∈ ps_30, p.Prime := by
  refine forall_of_Forall (l := ps_30) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_31 : List ℕ := [1553, 1559, 1567, 1571, 1579, 1583, 1597]
private lemma ps_31_prime : ∀ p ∈ ps_31, p.Prime := by
  refine forall_of_Forall (l := ps_31) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_32 : List ℕ := [1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637]
private lemma ps_32_prime : ∀ p ∈ ps_32, p.Prime := by
  refine forall_of_Forall (l := ps_32) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_33 : List ℕ := [1657, 1663, 1667, 1669, 1693, 1697, 1699]
private lemma ps_33_prime : ∀ p ∈ ps_33, p.Prime := by
  refine forall_of_Forall (l := ps_33) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_34 : List ℕ := [1709, 1721, 1723, 1733, 1741, 1747]
private lemma ps_34_prime : ∀ p ∈ ps_34, p.Prime := by
  refine forall_of_Forall (l := ps_34) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_35 : List ℕ := [1753, 1759, 1777, 1783, 1787, 1789]
private lemma ps_35_prime : ∀ p ∈ ps_35, p.Prime := by
  refine forall_of_Forall (l := ps_35) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_36 : List ℕ := [1801, 1811, 1823, 1831, 1847]
private lemma ps_36_prime : ∀ p ∈ ps_36, p.Prime := by
  refine forall_of_Forall (l := ps_36) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_37 : List ℕ := [1861, 1867, 1871, 1873, 1877, 1879, 1889]
private lemma ps_37_prime : ∀ p ∈ ps_37, p.Prime := by
  refine forall_of_Forall (l := ps_37) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_38 : List ℕ := [1901, 1907, 1913, 1931, 1933, 1949]
private lemma ps_38_prime : ∀ p ∈ ps_38, p.Prime := by
  refine forall_of_Forall (l := ps_38) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_39 : List ℕ := [1951, 1973, 1979, 1987, 1993, 1997, 1999]
private lemma ps_39_prime : ∀ p ∈ ps_39, p.Prime := by
  refine forall_of_Forall (l := ps_39) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_40 : List ℕ := [2003, 2011, 2017, 2027, 2029, 2039]
private lemma ps_40_prime : ∀ p ∈ ps_40, p.Prime := by
  refine forall_of_Forall (l := ps_40) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_41 : List ℕ := [2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099]
private lemma ps_41_prime : ∀ p ∈ ps_41, p.Prime := by
  refine forall_of_Forall (l := ps_41) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_42 : List ℕ := [2111, 2113, 2129, 2131, 2137, 2141, 2143]
private lemma ps_42_prime : ∀ p ∈ ps_42, p.Prime := by
  refine forall_of_Forall (l := ps_42) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_43 : List ℕ := [2153, 2161, 2179]
private lemma ps_43_prime : ∀ p ∈ ps_43, p.Prime := by
  refine forall_of_Forall (l := ps_43) ?_
  exact ⟨by norm_num, by norm_num, by norm_num⟩
private def ps_44 : List ℕ := [2203, 2207, 2213, 2221, 2237, 2239, 2243]
private lemma ps_44_prime : ∀ p ∈ ps_44, p.Prime := by
  refine forall_of_Forall (l := ps_44) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_45 : List ℕ := [2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297]
private lemma ps_45_prime : ∀ p ∈ ps_45, p.Prime := by
  refine forall_of_Forall (l := ps_45) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_46 : List ℕ := [2309, 2311, 2333, 2339, 2341, 2347]
private lemma ps_46_prime : ∀ p ∈ ps_46, p.Prime := by
  refine forall_of_Forall (l := ps_46) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_47 : List ℕ := [2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399]
private lemma ps_47_prime : ∀ p ∈ ps_47, p.Prime := by
  refine forall_of_Forall (l := ps_47) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_48 : List ℕ := [2411, 2417, 2423, 2437, 2441, 2447]
private lemma ps_48_prime : ∀ p ∈ ps_48, p.Prime := by
  refine forall_of_Forall (l := ps_48) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_49 : List ℕ := [2459, 2467, 2473, 2477]
private lemma ps_49_prime : ∀ p ∈ ps_49, p.Prime := by
  refine forall_of_Forall (l := ps_49) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_50 : List ℕ := [2503, 2521, 2531, 2539, 2543, 2549]
private lemma ps_50_prime : ∀ p ∈ ps_50, p.Prime := by
  refine forall_of_Forall (l := ps_50) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_51 : List ℕ := [2551, 2557, 2579, 2591, 2593]
private lemma ps_51_prime : ∀ p ∈ ps_51, p.Prime := by
  refine forall_of_Forall (l := ps_51) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_52 : List ℕ := [2609, 2617, 2621, 2633, 2647]
private lemma ps_52_prime : ∀ p ∈ ps_52, p.Prime := by
  refine forall_of_Forall (l := ps_52) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_53 : List ℕ := [2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699]
private lemma ps_53_prime : ∀ p ∈ ps_53, p.Prime := by
  refine forall_of_Forall (l := ps_53) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_54 : List ℕ := [2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749]
private lemma ps_54_prime : ∀ p ∈ ps_54, p.Prime := by
  refine forall_of_Forall (l := ps_54) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_55 : List ℕ := [2753, 2767, 2777, 2789, 2791, 2797]
private lemma ps_55_prime : ∀ p ∈ ps_55, p.Prime := by
  refine forall_of_Forall (l := ps_55) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_56 : List ℕ := [2801, 2803, 2819, 2833, 2837, 2843]
private lemma ps_56_prime : ∀ p ∈ ps_56, p.Prime := by
  refine forall_of_Forall (l := ps_56) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_57 : List ℕ := [2851, 2857, 2861, 2879, 2887, 2897]
private lemma ps_57_prime : ∀ p ∈ ps_57, p.Prime := by
  refine forall_of_Forall (l := ps_57) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_58 : List ℕ := [2903, 2909, 2917, 2927, 2939]
private lemma ps_58_prime : ∀ p ∈ ps_58, p.Prime := by
  refine forall_of_Forall (l := ps_58) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private def ps_59 : List ℕ := [2953, 2957, 2963, 2969, 2971, 2999]
private lemma ps_59_prime : ∀ p ∈ ps_59, p.Prime := by
  refine forall_of_Forall (l := ps_59) ?_
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private def inPrimeBucket (x : ℕ) : Bool :=
  match x / 50 with
  | 0 => ps_0.contains x
  | 1 => ps_1.contains x
  | 2 => ps_2.contains x
  | 3 => ps_3.contains x
  | 4 => ps_4.contains x
  | 5 => ps_5.contains x
  | 6 => ps_6.contains x
  | 7 => ps_7.contains x
  | 8 => ps_8.contains x
  | 9 => ps_9.contains x
  | 10 => ps_10.contains x
  | 11 => ps_11.contains x
  | 12 => ps_12.contains x
  | 13 => ps_13.contains x
  | 14 => ps_14.contains x
  | 15 => ps_15.contains x
  | 16 => ps_16.contains x
  | 17 => ps_17.contains x
  | 18 => ps_18.contains x
  | 19 => ps_19.contains x
  | 20 => ps_20.contains x
  | 21 => ps_21.contains x
  | 22 => ps_22.contains x
  | 23 => ps_23.contains x
  | 24 => ps_24.contains x
  | 25 => ps_25.contains x
  | 26 => ps_26.contains x
  | 27 => ps_27.contains x
  | 28 => ps_28.contains x
  | 29 => ps_29.contains x
  | 30 => ps_30.contains x
  | 31 => ps_31.contains x
  | 32 => ps_32.contains x
  | 33 => ps_33.contains x
  | 34 => ps_34.contains x
  | 35 => ps_35.contains x
  | 36 => ps_36.contains x
  | 37 => ps_37.contains x
  | 38 => ps_38.contains x
  | 39 => ps_39.contains x
  | 40 => ps_40.contains x
  | 41 => ps_41.contains x
  | 42 => ps_42.contains x
  | 43 => ps_43.contains x
  | 44 => ps_44.contains x
  | 45 => ps_45.contains x
  | 46 => ps_46.contains x
  | 47 => ps_47.contains x
  | 48 => ps_48.contains x
  | 49 => ps_49.contains x
  | 50 => ps_50.contains x
  | 51 => ps_51.contains x
  | 52 => ps_52.contains x
  | 53 => ps_53.contains x
  | 54 => ps_54.contains x
  | 55 => ps_55.contains x
  | 56 => ps_56.contains x
  | 57 => ps_57.contains x
  | 58 => ps_58.contains x
  | _ => ps_59.contains x

private lemma inPrimeBucket_prime {x : ℕ} (h : inPrimeBucket x = true) : x.Prime := by
  unfold inPrimeBucket at h
  split at h
  · exact ps_0_prime x (List.contains_iff_mem.mp h)
  · exact ps_1_prime x (List.contains_iff_mem.mp h)
  · exact ps_2_prime x (List.contains_iff_mem.mp h)
  · exact ps_3_prime x (List.contains_iff_mem.mp h)
  · exact ps_4_prime x (List.contains_iff_mem.mp h)
  · exact ps_5_prime x (List.contains_iff_mem.mp h)
  · exact ps_6_prime x (List.contains_iff_mem.mp h)
  · exact ps_7_prime x (List.contains_iff_mem.mp h)
  · exact ps_8_prime x (List.contains_iff_mem.mp h)
  · exact ps_9_prime x (List.contains_iff_mem.mp h)
  · exact ps_10_prime x (List.contains_iff_mem.mp h)
  · exact ps_11_prime x (List.contains_iff_mem.mp h)
  · exact ps_12_prime x (List.contains_iff_mem.mp h)
  · exact ps_13_prime x (List.contains_iff_mem.mp h)
  · exact ps_14_prime x (List.contains_iff_mem.mp h)
  · exact ps_15_prime x (List.contains_iff_mem.mp h)
  · exact ps_16_prime x (List.contains_iff_mem.mp h)
  · exact ps_17_prime x (List.contains_iff_mem.mp h)
  · exact ps_18_prime x (List.contains_iff_mem.mp h)
  · exact ps_19_prime x (List.contains_iff_mem.mp h)
  · exact ps_20_prime x (List.contains_iff_mem.mp h)
  · exact ps_21_prime x (List.contains_iff_mem.mp h)
  · exact ps_22_prime x (List.contains_iff_mem.mp h)
  · exact ps_23_prime x (List.contains_iff_mem.mp h)
  · exact ps_24_prime x (List.contains_iff_mem.mp h)
  · exact ps_25_prime x (List.contains_iff_mem.mp h)
  · exact ps_26_prime x (List.contains_iff_mem.mp h)
  · exact ps_27_prime x (List.contains_iff_mem.mp h)
  · exact ps_28_prime x (List.contains_iff_mem.mp h)
  · exact ps_29_prime x (List.contains_iff_mem.mp h)
  · exact ps_30_prime x (List.contains_iff_mem.mp h)
  · exact ps_31_prime x (List.contains_iff_mem.mp h)
  · exact ps_32_prime x (List.contains_iff_mem.mp h)
  · exact ps_33_prime x (List.contains_iff_mem.mp h)
  · exact ps_34_prime x (List.contains_iff_mem.mp h)
  · exact ps_35_prime x (List.contains_iff_mem.mp h)
  · exact ps_36_prime x (List.contains_iff_mem.mp h)
  · exact ps_37_prime x (List.contains_iff_mem.mp h)
  · exact ps_38_prime x (List.contains_iff_mem.mp h)
  · exact ps_39_prime x (List.contains_iff_mem.mp h)
  · exact ps_40_prime x (List.contains_iff_mem.mp h)
  · exact ps_41_prime x (List.contains_iff_mem.mp h)
  · exact ps_42_prime x (List.contains_iff_mem.mp h)
  · exact ps_43_prime x (List.contains_iff_mem.mp h)
  · exact ps_44_prime x (List.contains_iff_mem.mp h)
  · exact ps_45_prime x (List.contains_iff_mem.mp h)
  · exact ps_46_prime x (List.contains_iff_mem.mp h)
  · exact ps_47_prime x (List.contains_iff_mem.mp h)
  · exact ps_48_prime x (List.contains_iff_mem.mp h)
  · exact ps_49_prime x (List.contains_iff_mem.mp h)
  · exact ps_50_prime x (List.contains_iff_mem.mp h)
  · exact ps_51_prime x (List.contains_iff_mem.mp h)
  · exact ps_52_prime x (List.contains_iff_mem.mp h)
  · exact ps_53_prime x (List.contains_iff_mem.mp h)
  · exact ps_54_prime x (List.contains_iff_mem.mp h)
  · exact ps_55_prime x (List.contains_iff_mem.mp h)
  · exact ps_56_prime x (List.contains_iff_mem.mp h)
  · exact ps_57_prime x (List.contains_iff_mem.mp h)
  · exact ps_58_prime x (List.contains_iff_mem.mp h)
  · exact ps_59_prime x (List.contains_iff_mem.mp h)

private def okTerm (x : ℕ) : Bool := x == 1 || inPrimeBucket x

private lemma okTerm_spec {x : ℕ} (h : okTerm x = true) : x = 1 ∨ x.Prime := by
  unfold okTerm at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | hb
  · exact Or.inl rfl
  · exact Or.inr (inPrimeBucket_prime hb)

private def okTriple (target : ℕ) : ℕ × ℕ × ℕ → Bool
  | (a, 0, 0) => a == target && okTerm a
  | (a, b, 0) => a < b && a + b == target && okTerm a && okTerm b
  | (a, b, c) => a < b && b < c && a + b + c == target && okTerm a && okTerm b && okTerm c

private lemma okTriple_spec {target : ℕ} {t : ℕ × ℕ × ℕ} (h : okTriple target t = true) :
    Goal218 target := by
  rcases t with ⟨a, b, c⟩
  cases b with
  | zero =>
    cases c with
    | zero =>
      simp only [okTriple, Bool.and_eq_true, beq_iff_eq] at h
      refine ⟨{a}, by simp, by simp, ?_, by simp [h.1]⟩
      intro x hx; simp at hx; exact hx ▸ okTerm_spec h.2
    | succ c' =>
      simp only [okTriple, Bool.and_eq_true, decide_eq_true_eq] at h
      omega
  | succ b' =>
    cases c with
    | zero =>
      simp only [okTriple, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      have hab : a ≠ b' + 1 := h.1.1.1.ne
      refine ⟨{a, b' + 1}, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_pair hab]; norm_num
      · rw [Finset.card_pair hab]; norm_num
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact okTerm_spec h.1.2
        · exact okTerm_spec h.2
      · rw [Finset.sum_pair hab]; exact h.1.1.2
    | succ c' =>
      simp only [okTriple, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      have hab : a < b' + 1 := h.1.1.1.1.1
      have hbc : b' + 1 < c' + 1 := h.1.1.1.1.2
      have hne1 : a ≠ b' + 1 := hab.ne
      have hne2 : a ≠ c' + 1 := (lt_trans hab hbc).ne
      have hne3 : b' + 1 ≠ c' + 1 := hbc.ne
      have hnot : a ∉ ({b' + 1, c' + 1} : Finset ℕ) := by simp [hne1, hne2]
      refine ⟨{a, b' + 1, c' + 1}, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hnot, Finset.card_pair hne3]; norm_num
      · rw [Finset.card_insert_of_notMem hnot, Finset.card_pair hne3]
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact okTerm_spec h.1.1.2
        · exact okTerm_spec h.1.2
        · exact okTerm_spec h.2
      · rw [Finset.sum_insert hnot, Finset.sum_pair hne3, ← add_assoc]; exact h.1.1.1.2

private def checkList (lo : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | t :: ts => okTriple lo t && checkList (lo + 1) ts

private lemma checkList_spec (w : List (ℕ × ℕ × ℕ)) (lo : ℕ) (hw : checkList lo w = true)
    (n : ℕ) (h1 : lo ≤ n) (h2 : n < lo + w.length) : Goal218 n := by
  induction w generalizing lo with
  | nil => simp at h2; omega
  | cons t ts ih =>
    simp only [checkList, Bool.and_eq_true] at hw
    by_cases h : n = lo
    · exact h ▸ okTriple_spec hw.1
    · apply ih (lo + 1) hw.2 (by omega)
      simp only [List.length_cons] at h2
      omega

private def w_0 : List (ℕ × ℕ × ℕ) := [(1,0,0), (2,0,0), (3,0,0), (1,3,0), (5,0,0), (1,5,0), (7,0,0), (1,7,0), (2,7,0), (3,7,0), (11,0,0), (1,11,0), (13,0,0), (1,13,0), (1,3,11), (3,13,0), (17,0,0), (1,17,0), (19,0,0), (1,19,0), (1,3,17), (3,19,0), (23,0,0), (1,23,0), (1,5,19), (3,23,0), (1,3,23), (5,23,0), (29,0,0), (1,29,0), (31,0,0), (1,31,0), (1,3,29), (3,31,0), (1,3,31), (5,31,0), (37,0,0), (1,37,0), (1,7,31), (3,37,0), (41,0,0), (1,41,0), (43,0,0), (1,43,0), (1,3,41), (3,43,0), (47,0,0), (1,47,0), (1,5,43), (3,47,0)]
private lemma c_0 (n : ℕ) (h1 : 1 ≤ n) (h2 : n < 51) : Goal218 n :=
  checkList_spec w_0 1 (by decide) n h1 (by simpa [w_0] using h2)

private def w_1 : List (ℕ × ℕ × ℕ) := [(1,3,47), (5,47,0), (53,0,0), (1,53,0), (1,7,47), (3,53,0), (1,3,53), (5,53,0), (59,0,0), (1,59,0), (61,0,0), (1,61,0), (1,3,59), (3,61,0), (1,3,61), (5,61,0), (67,0,0), (1,67,0), (1,7,61), (3,67,0), (71,0,0), (1,71,0), (73,0,0), (1,73,0), (1,3,71), (3,73,0), (1,3,73), (5,73,0), (79,0,0), (1,79,0), (1,7,73), (3,79,0), (83,0,0), (1,83,0), (1,5,79), (3,83,0), (1,3,83), (5,83,0), (89,0,0), (1,89,0), (1,7,83), (3,89,0), (1,3,89), (5,89,0), (1,5,89), (7,89,0), (97,0,0), (1,97,0), (1,19,79), (3,97,0)]
private lemma c_1 (n : ℕ) (h1 : 51 ≤ n) (h2 : n < 101) : Goal218 n :=
  checkList_spec w_1 51 (by decide) n h1 (by simpa [w_1] using h2)

private def w_2 : List (ℕ × ℕ × ℕ) := [(101,0,0), (1,101,0), (103,0,0), (1,103,0), (1,3,101), (3,103,0), (107,0,0), (1,107,0), (109,0,0), (1,109,0), (1,3,107), (3,109,0), (113,0,0), (1,113,0), (1,5,109), (3,113,0), (1,3,113), (5,113,0), (1,5,113), (7,113,0), (1,7,113), (13,109,0), (1,13,109), (11,113,0), (1,11,113), (13,113,0), (127,0,0), (1,127,0), (1,19,109), (3,127,0), (131,0,0), (1,131,0), (1,5,127), (3,131,0), (1,3,131), (5,131,0), (137,0,0), (1,137,0), (139,0,0), (1,139,0), (1,3,137), (3,139,0), (1,3,139), (5,139,0), (1,5,139), (7,139,0), (1,7,139), (11,137,0), (149,0,0), (1,149,0)]
private lemma c_2 (n : ℕ) (h1 : 101 ≤ n) (h2 : n < 151) : Goal218 n :=
  checkList_spec w_2 101 (by decide) n h1 (by simpa [w_2] using h2)

private def w_3 : List (ℕ × ℕ × ℕ) := [(151,0,0), (1,151,0), (1,3,149), (3,151,0), (1,3,151), (5,151,0), (157,0,0), (1,157,0), (1,7,151), (3,157,0), (1,3,157), (5,157,0), (163,0,0), (1,163,0), (1,7,157), (3,163,0), (167,0,0), (1,167,0), (1,5,163), (3,167,0), (1,3,167), (5,167,0), (173,0,0), (1,173,0), (1,7,167), (3,173,0), (1,3,173), (5,173,0), (179,0,0), (1,179,0), (181,0,0), (1,181,0), (1,3,179), (3,181,0), (1,3,181), (5,181,0), (1,5,181), (7,181,0), (1,7,181), (11,179,0), (191,0,0), (1,191,0), (193,0,0), (1,193,0), (1,3,191), (3,193,0), (197,0,0), (1,197,0), (199,0,0), (1,199,0)]
private lemma c_3 (n : ℕ) (h1 : 151 ≤ n) (h2 : n < 201) : Goal218 n :=
  checkList_spec w_3 151 (by decide) n h1 (by simpa [w_3] using h2)

private def w_4 : List (ℕ × ℕ × ℕ) := [(1,3,197), (3,199,0), (1,3,199), (5,199,0), (1,5,199), (7,199,0), (1,7,199), (11,197,0), (1,11,197), (11,199,0), (211,0,0), (1,211,0), (1,13,199), (3,211,0), (1,3,211), (5,211,0), (1,5,211), (7,211,0), (1,7,211), (23,197,0), (1,23,197), (11,211,0), (223,0,0), (1,223,0), (1,13,211), (3,223,0), (227,0,0), (1,227,0), (229,0,0), (1,229,0), (1,3,227), (3,229,0), (233,0,0), (1,233,0), (1,5,229), (3,233,0), (1,3,233), (5,233,0), (239,0,0), (1,239,0), (241,0,0), (1,241,0), (1,3,239), (3,241,0), (1,3,241), (5,241,0), (1,5,241), (7,241,0), (1,7,241), (11,239,0)]
private lemma c_4 (n : ℕ) (h1 : 201 ≤ n) (h2 : n < 251) : Goal218 n :=
  checkList_spec w_4 201 (by decide) n h1 (by simpa [w_4] using h2)

private def w_5 : List (ℕ × ℕ × ℕ) := [(251,0,0), (1,251,0), (1,11,241), (3,251,0), (1,3,251), (5,251,0), (257,0,0), (1,257,0), (1,7,251), (3,257,0), (1,3,257), (5,257,0), (263,0,0), (1,263,0), (1,7,257), (3,263,0), (1,3,263), (5,263,0), (269,0,0), (1,269,0), (271,0,0), (1,271,0), (1,3,269), (3,271,0), (1,3,271), (5,271,0), (277,0,0), (1,277,0), (1,7,271), (3,277,0), (281,0,0), (1,281,0), (283,0,0), (1,283,0), (1,3,281), (3,283,0), (1,3,283), (5,283,0), (1,5,283), (7,283,0), (1,7,283), (11,281,0), (293,0,0), (1,293,0), (1,11,283), (3,293,0), (1,3,293), (5,293,0), (1,5,293), (7,293,0)]
private lemma c_5 (n : ℕ) (h1 : 251 ≤ n) (h2 : n < 301) : Goal218 n :=
  checkList_spec w_5 251 (by decide) n h1 (by simpa [w_5] using h2)

private def w_6 : List (ℕ × ℕ × ℕ) := [(1,7,293), (19,283,0), (1,19,283), (11,293,0), (1,11,293), (13,293,0), (307,0,0), (1,307,0), (1,31,277), (3,307,0), (311,0,0), (1,311,0), (313,0,0), (1,313,0), (1,3,311), (3,313,0), (317,0,0), (1,317,0), (1,5,313), (3,317,0), (1,3,317), (5,317,0), (1,5,317), (7,317,0), (1,7,317), (13,313,0), (1,13,313), (11,317,0), (1,11,317), (13,317,0), (331,0,0), (1,331,0), (1,19,313), (3,331,0), (1,3,331), (5,331,0), (337,0,0), (1,337,0), (1,7,331), (3,337,0), (1,3,337), (5,337,0), (1,5,337), (7,337,0), (1,7,337), (29,317,0), (347,0,0), (1,347,0), (349,0,0), (1,349,0)]
private lemma c_6 (n : ℕ) (h1 : 301 ≤ n) (h2 : n < 351) : Goal218 n :=
  checkList_spec w_6 301 (by decide) n h1 (by simpa [w_6] using h2)

private def w_7 : List (ℕ × ℕ × ℕ) := [(1,3,347), (3,349,0), (353,0,0), (1,353,0), (1,5,349), (3,353,0), (1,3,353), (5,353,0), (359,0,0), (1,359,0), (1,7,353), (3,359,0), (1,3,359), (5,359,0), (1,5,359), (7,359,0), (367,0,0), (1,367,0), (1,19,349), (3,367,0), (1,3,367), (5,367,0), (373,0,0), (1,373,0), (1,7,367), (3,373,0), (1,3,373), (5,373,0), (379,0,0), (1,379,0), (1,7,373), (3,379,0), (383,0,0), (1,383,0), (1,5,379), (3,383,0), (1,3,383), (5,383,0), (389,0,0), (1,389,0), (1,7,383), (3,389,0), (1,3,389), (5,389,0), (1,5,389), (7,389,0), (397,0,0), (1,397,0), (1,19,379), (3,397,0)]
private lemma c_7 (n : ℕ) (h1 : 351 ≤ n) (h2 : n < 401) : Goal218 n :=
  checkList_spec w_7 351 (by decide) n h1 (by simpa [w_7] using h2)

private def w_8 : List (ℕ × ℕ × ℕ) := [(401,0,0), (1,401,0), (1,5,397), (3,401,0), (1,3,401), (5,401,0), (1,5,401), (7,401,0), (409,0,0), (1,409,0), (1,13,397), (3,409,0), (1,3,409), (5,409,0), (1,5,409), (7,409,0), (1,7,409), (17,401,0), (419,0,0), (1,419,0), (421,0,0), (1,421,0), (1,3,419), (3,421,0), (1,3,421), (5,421,0), (1,5,421), (7,421,0), (1,7,421), (11,419,0), (431,0,0), (1,431,0), (433,0,0), (1,433,0), (1,3,431), (3,433,0), (1,3,433), (5,433,0), (439,0,0), (1,439,0), (1,7,433), (3,439,0), (443,0,0), (1,443,0), (1,5,439), (3,443,0), (1,3,443), (5,443,0), (449,0,0), (1,449,0)]
private lemma c_8 (n : ℕ) (h1 : 401 ≤ n) (h2 : n < 451) : Goal218 n :=
  checkList_spec w_8 401 (by decide) n h1 (by simpa [w_8] using h2)

private def w_9 : List (ℕ × ℕ × ℕ) := [(1,7,443), (3,449,0), (1,3,449), (5,449,0), (1,5,449), (7,449,0), (457,0,0), (1,457,0), (1,19,439), (3,457,0), (461,0,0), (1,461,0), (463,0,0), (1,463,0), (1,3,461), (3,463,0), (467,0,0), (1,467,0), (1,5,463), (3,467,0), (1,3,467), (5,467,0), (1,5,467), (7,467,0), (1,7,467), (13,463,0), (1,13,463), (11,467,0), (479,0,0), (1,479,0), (1,13,467), (3,479,0), (1,3,479), (5,479,0), (1,5,479), (7,479,0), (487,0,0), (1,487,0), (1,31,457), (3,487,0), (491,0,0), (1,491,0), (1,5,487), (3,491,0), (1,3,491), (5,491,0), (1,5,491), (7,491,0), (499,0,0), (1,499,0)]
private lemma c_9 (n : ℕ) (h1 : 451 ≤ n) (h2 : n < 501) : Goal218 n :=
  checkList_spec w_9 451 (by decide) n h1 (by simpa [w_9] using h2)

private def w_10 : List (ℕ × ℕ × ℕ) := [(1,13,487), (3,499,0), (503,0,0), (1,503,0), (1,5,499), (3,503,0), (1,3,503), (5,503,0), (509,0,0), (1,509,0), (1,7,503), (3,509,0), (1,3,509), (5,509,0), (1,5,509), (7,509,0), (1,7,509), (19,499,0), (1,19,499), (11,509,0), (521,0,0), (1,521,0), (523,0,0), (1,523,0), (1,3,521), (3,523,0), (1,3,523), (5,523,0), (1,5,523), (7,523,0), (1,7,523), (11,521,0), (1,11,521), (11,523,0), (1,11,523), (13,523,0), (1,13,523), (17,521,0), (1,17,521), (17,523,0), (541,0,0), (1,541,0), (1,19,523), (3,541,0), (1,3,541), (5,541,0), (547,0,0), (1,547,0), (1,7,541), (3,547,0)]
private lemma c_10 (n : ℕ) (h1 : 501 ≤ n) (h2 : n < 551) : Goal218 n :=
  checkList_spec w_10 501 (by decide) n h1 (by simpa [w_10] using h2)

private def w_11 : List (ℕ × ℕ × ℕ) := [(1,3,547), (5,547,0), (1,5,547), (7,547,0), (1,7,547), (47,509,0), (557,0,0), (1,557,0), (1,11,547), (3,557,0), (1,3,557), (5,557,0), (563,0,0), (1,563,0), (1,7,557), (3,563,0), (1,3,563), (5,563,0), (569,0,0), (1,569,0), (571,0,0), (1,571,0), (1,3,569), (3,571,0), (1,3,571), (5,571,0), (577,0,0), (1,577,0), (1,7,571), (3,577,0), (1,3,577), (5,577,0), (1,5,577), (7,577,0), (1,7,577), (17,569,0), (587,0,0), (1,587,0), (1,11,577), (3,587,0), (1,3,587), (5,587,0), (593,0,0), (1,593,0), (1,7,587), (3,593,0), (1,3,593), (5,593,0), (599,0,0), (1,599,0)]
private lemma c_11 (n : ℕ) (h1 : 551 ≤ n) (h2 : n < 601) : Goal218 n :=
  checkList_spec w_11 551 (by decide) n h1 (by simpa [w_11] using h2)

private def w_12 : List (ℕ × ℕ × ℕ) := [(601,0,0), (1,601,0), (1,3,599), (3,601,0), (1,3,601), (5,601,0), (607,0,0), (1,607,0), (1,7,601), (3,607,0), (1,3,607), (5,607,0), (613,0,0), (1,613,0), (1,7,607), (3,613,0), (617,0,0), (1,617,0), (619,0,0), (1,619,0), (1,3,617), (3,619,0), (1,3,619), (5,619,0), (1,5,619), (7,619,0), (1,7,619), (11,617,0), (1,11,617), (11,619,0), (631,0,0), (1,631,0), (1,13,619), (3,631,0), (1,3,631), (5,631,0), (1,5,631), (7,631,0), (1,7,631), (23,617,0), (641,0,0), (1,641,0), (643,0,0), (1,643,0), (1,3,641), (3,643,0), (647,0,0), (1,647,0), (1,5,643), (3,647,0)]
private lemma c_12 (n : ℕ) (h1 : 601 ≤ n) (h2 : n < 651) : Goal218 n :=
  checkList_spec w_12 601 (by decide) n h1 (by simpa [w_12] using h2)

private def w_13 : List (ℕ × ℕ × ℕ) := [(1,3,647), (5,647,0), (653,0,0), (1,653,0), (1,7,647), (3,653,0), (1,3,653), (5,653,0), (659,0,0), (1,659,0), (661,0,0), (1,661,0), (1,3,659), (3,661,0), (1,3,661), (5,661,0), (1,5,661), (7,661,0), (1,7,661), (11,659,0), (1,11,659), (11,661,0), (673,0,0), (1,673,0), (1,13,661), (3,673,0), (677,0,0), (1,677,0), (1,5,673), (3,677,0), (1,3,677), (5,677,0), (683,0,0), (1,683,0), (1,7,677), (3,683,0), (1,3,683), (5,683,0), (1,5,683), (7,683,0), (691,0,0), (1,691,0), (1,19,673), (3,691,0), (1,3,691), (5,691,0), (1,5,691), (7,691,0), (1,7,691), (17,683,0)]
private lemma c_13 (n : ℕ) (h1 : 651 ≤ n) (h2 : n < 701) : Goal218 n :=
  checkList_spec w_13 651 (by decide) n h1 (by simpa [w_13] using h2)

private def w_14 : List (ℕ × ℕ × ℕ) := [(701,0,0), (1,701,0), (1,11,691), (3,701,0), (1,3,701), (5,701,0), (1,5,701), (7,701,0), (709,0,0), (1,709,0), (1,19,691), (3,709,0), (1,3,709), (5,709,0), (1,5,709), (7,709,0), (1,7,709), (17,701,0), (719,0,0), (1,719,0), (1,11,709), (3,719,0), (1,3,719), (5,719,0), (1,5,719), (7,719,0), (727,0,0), (1,727,0), (1,19,709), (3,727,0), (1,3,727), (5,727,0), (733,0,0), (1,733,0), (1,7,727), (3,733,0), (1,3,733), (5,733,0), (739,0,0), (1,739,0), (1,7,733), (3,739,0), (743,0,0), (1,743,0), (1,5,739), (3,743,0), (1,3,743), (5,743,0), (1,5,743), (7,743,0)]
private lemma c_14 (n : ℕ) (h1 : 701 ≤ n) (h2 : n < 751) : Goal218 n :=
  checkList_spec w_14 701 (by decide) n h1 (by simpa [w_14] using h2)

private def w_15 : List (ℕ × ℕ × ℕ) := [(751,0,0), (1,751,0), (1,13,739), (3,751,0), (1,3,751), (5,751,0), (757,0,0), (1,757,0), (1,7,751), (3,757,0), (761,0,0), (1,761,0), (1,5,757), (3,761,0), (1,3,761), (5,761,0), (1,5,761), (7,761,0), (769,0,0), (1,769,0), (1,13,757), (3,769,0), (773,0,0), (1,773,0), (1,5,769), (3,773,0), (1,3,773), (5,773,0), (1,5,773), (7,773,0), (1,7,773), (13,769,0), (1,13,769), (11,773,0), (1,11,773), (13,773,0), (787,0,0), (1,787,0), (1,19,769), (3,787,0), (1,3,787), (5,787,0), (1,5,787), (7,787,0), (1,7,787), (23,773,0), (797,0,0), (1,797,0), (1,11,787), (3,797,0)]
private lemma c_15 (n : ℕ) (h1 : 751 ≤ n) (h2 : n < 801) : Goal218 n :=
  checkList_spec w_15 751 (by decide) n h1 (by simpa [w_15] using h2)

private def w_16 : List (ℕ × ℕ × ℕ) := [(1,3,797), (5,797,0), (1,5,797), (7,797,0), (1,7,797), (19,787,0), (1,19,787), (11,797,0), (809,0,0), (1,809,0), (811,0,0), (1,811,0), (1,3,809), (3,811,0), (1,3,811), (5,811,0), (1,5,811), (7,811,0), (1,7,811), (11,809,0), (821,0,0), (1,821,0), (823,0,0), (1,823,0), (1,3,821), (3,823,0), (827,0,0), (1,827,0), (829,0,0), (1,829,0), (1,3,827), (3,829,0), (1,3,829), (5,829,0), (1,5,829), (7,829,0), (1,7,829), (11,827,0), (839,0,0), (1,839,0), (1,11,829), (3,839,0), (1,3,839), (5,839,0), (1,5,839), (7,839,0), (1,7,839), (19,829,0), (1,19,829), (11,839,0)]
private lemma c_16 (n : ℕ) (h1 : 801 ≤ n) (h2 : n < 851) : Goal218 n :=
  checkList_spec w_16 801 (by decide) n h1 (by simpa [w_16] using h2)

private def w_17 : List (ℕ × ℕ × ℕ) := [(1,11,839), (13,839,0), (853,0,0), (1,853,0), (1,31,823), (3,853,0), (857,0,0), (1,857,0), (859,0,0), (1,859,0), (1,3,857), (3,859,0), (863,0,0), (1,863,0), (1,5,859), (3,863,0), (1,3,863), (5,863,0), (1,5,863), (7,863,0), (1,7,863), (13,859,0), (1,13,859), (11,863,0), (1,11,863), (13,863,0), (877,0,0), (1,877,0), (1,19,859), (3,877,0), (881,0,0), (1,881,0), (883,0,0), (1,883,0), (1,3,881), (3,883,0), (887,0,0), (1,887,0), (1,5,883), (3,887,0), (1,3,887), (5,887,0), (1,5,887), (7,887,0), (1,7,887), (13,883,0), (1,13,883), (11,887,0), (1,11,887), (13,887,0)]
private lemma c_17 (n : ℕ) (h1 : 851 ≤ n) (h2 : n < 901) : Goal218 n :=
  checkList_spec w_17 851 (by decide) n h1 (by simpa [w_17] using h2)

private def w_18 : List (ℕ × ℕ × ℕ) := [(1,13,887), (19,883,0), (1,19,883), (17,887,0), (1,17,887), (19,887,0), (907,0,0), (1,907,0), (1,31,877), (3,907,0), (911,0,0), (1,911,0), (1,5,907), (3,911,0), (1,3,911), (5,911,0), (1,5,911), (7,911,0), (919,0,0), (1,919,0), (1,13,907), (3,919,0), (1,3,919), (5,919,0), (1,5,919), (7,919,0), (1,7,919), (17,911,0), (929,0,0), (1,929,0), (1,11,919), (3,929,0), (1,3,929), (5,929,0), (1,5,929), (7,929,0), (937,0,0), (1,937,0), (1,19,919), (3,937,0), (941,0,0), (1,941,0), (1,5,937), (3,941,0), (1,3,941), (5,941,0), (947,0,0), (1,947,0), (1,7,941), (3,947,0)]
private lemma c_18 (n : ℕ) (h1 : 901 ≤ n) (h2 : n < 951) : Goal218 n :=
  checkList_spec w_18 901 (by decide) n h1 (by simpa [w_18] using h2)

private def w_19 : List (ℕ × ℕ × ℕ) := [(1,3,947), (5,947,0), (953,0,0), (1,953,0), (1,7,947), (3,953,0), (1,3,953), (5,953,0), (1,5,953), (7,953,0), (1,7,953), (43,919,0), (1,43,919), (11,953,0), (1,11,953), (13,953,0), (967,0,0), (1,967,0), (1,31,937), (3,967,0), (971,0,0), (1,971,0), (1,5,967), (3,971,0), (1,3,971), (5,971,0), (977,0,0), (1,977,0), (1,7,971), (3,977,0), (1,3,977), (5,977,0), (983,0,0), (1,983,0), (1,7,977), (3,983,0), (1,3,983), (5,983,0), (1,5,983), (7,983,0), (991,0,0), (1,991,0), (1,73,919), (3,991,0), (1,3,991), (5,991,0), (997,0,0), (1,997,0), (1,7,991), (3,997,0)]
private lemma c_19 (n : ℕ) (h1 : 951 ≤ n) (h2 : n < 1001) : Goal218 n :=
  checkList_spec w_19 951 (by decide) n h1 (by simpa [w_19] using h2)

private def w_20 : List (ℕ × ℕ × ℕ) := [(1,3,997), (5,997,0), (1,5,997), (7,997,0), (1,7,997), (23,983,0), (1,23,983), (11,997,0), (1009,0,0), (1,1009,0), (1,13,997), (3,1009,0), (1013,0,0), (1,1013,0), (1,5,1009), (3,1013,0), (1,3,1013), (5,1013,0), (1019,0,0), (1,1019,0), (1021,0,0), (1,1021,0), (1,3,1019), (3,1021,0), (1,3,1021), (5,1021,0), (1,5,1021), (7,1021,0), (1,7,1021), (11,1019,0), (1031,0,0), (1,1031,0), (1033,0,0), (1,1033,0), (1,3,1031), (3,1033,0), (1,3,1033), (5,1033,0), (1039,0,0), (1,1039,0), (1,7,1033), (3,1039,0), (1,3,1039), (5,1039,0), (1,5,1039), (7,1039,0), (1,7,1039), (17,1031,0), (1049,0,0), (1,1049,0)]
private lemma c_20 (n : ℕ) (h1 : 1001 ≤ n) (h2 : n < 1051) : Goal218 n :=
  checkList_spec w_20 1001 (by decide) n h1 (by simpa [w_20] using h2)

private def w_21 : List (ℕ × ℕ × ℕ) := [(1051,0,0), (1,1051,0), (1,3,1049), (3,1051,0), (1,3,1051), (5,1051,0), (1,5,1051), (7,1051,0), (1,7,1051), (11,1049,0), (1061,0,0), (1,1061,0), (1063,0,0), (1,1063,0), (1,3,1061), (3,1063,0), (1,3,1063), (5,1063,0), (1069,0,0), (1,1069,0), (1,7,1063), (3,1069,0), (1,3,1069), (5,1069,0), (1,5,1069), (7,1069,0), (1,7,1069), (17,1061,0), (1,17,1061), (11,1069,0), (1,11,1069), (13,1069,0), (1,13,1069), (23,1061,0), (1,23,1061), (17,1069,0), (1087,0,0), (1,1087,0), (1,19,1069), (3,1087,0), (1091,0,0), (1,1091,0), (1093,0,0), (1,1093,0), (1,3,1091), (3,1093,0), (1097,0,0), (1,1097,0), (1,5,1093), (3,1097,0)]
private lemma c_21 (n : ℕ) (h1 : 1051 ≤ n) (h2 : n < 1101) : Goal218 n :=
  checkList_spec w_21 1051 (by decide) n h1 (by simpa [w_21] using h2)

private def w_22 : List (ℕ × ℕ × ℕ) := [(1,3,1097), (5,1097,0), (1103,0,0), (1,1103,0), (1,7,1097), (3,1103,0), (1,3,1103), (5,1103,0), (1109,0,0), (1,1109,0), (1,7,1103), (3,1109,0), (1,3,1109), (5,1109,0), (1,5,1109), (7,1109,0), (1117,0,0), (1,1117,0), (1,31,1087), (3,1117,0), (1,3,1117), (5,1117,0), (1123,0,0), (1,1123,0), (1,7,1117), (3,1123,0), (1,3,1123), (5,1123,0), (1129,0,0), (1,1129,0), (1,7,1123), (3,1129,0), (1,3,1129), (5,1129,0), (1,5,1129), (7,1129,0), (1,7,1129), (29,1109,0), (1,29,1109), (11,1129,0), (1,11,1129), (13,1129,0), (1,13,1129), (41,1103,0), (1,41,1103), (17,1129,0), (1,17,1129), (19,1129,0), (1,19,1129), (41,1109,0)]
private lemma c_22 (n : ℕ) (h1 : 1101 ≤ n) (h2 : n < 1151) : Goal218 n :=
  checkList_spec w_22 1101 (by decide) n h1 (by simpa [w_22] using h2)

private def w_23 : List (ℕ × ℕ × ℕ) := [(1151,0,0), (1,1151,0), (1153,0,0), (1,1153,0), (1,3,1151), (3,1153,0), (1,3,1153), (5,1153,0), (1,5,1153), (7,1153,0), (1,7,1153), (11,1151,0), (1163,0,0), (1,1163,0), (1,11,1153), (3,1163,0), (1,3,1163), (5,1163,0), (1,5,1163), (7,1163,0), (1171,0,0), (1,1171,0), (1,19,1153), (3,1171,0), (1,3,1171), (5,1171,0), (1,5,1171), (7,1171,0), (1,7,1171), (17,1163,0), (1181,0,0), (1,1181,0), (1,11,1171), (3,1181,0), (1,3,1181), (5,1181,0), (1187,0,0), (1,1187,0), (1,7,1181), (3,1187,0), (1,3,1187), (5,1187,0), (1193,0,0), (1,1193,0), (1,7,1187), (3,1193,0), (1,3,1193), (5,1193,0), (1,5,1193), (7,1193,0)]
private lemma c_23 (n : ℕ) (h1 : 1151 ≤ n) (h2 : n < 1201) : Goal218 n :=
  checkList_spec w_23 1151 (by decide) n h1 (by simpa [w_23] using h2)

private def w_24 : List (ℕ × ℕ × ℕ) := [(1201,0,0), (1,1201,0), (1,31,1171), (3,1201,0), (1,3,1201), (5,1201,0), (1,5,1201), (7,1201,0), (1,7,1201), (17,1193,0), (1,17,1193), (11,1201,0), (1213,0,0), (1,1213,0), (1,13,1201), (3,1213,0), (1217,0,0), (1,1217,0), (1,5,1213), (3,1217,0), (1,3,1217), (5,1217,0), (1223,0,0), (1,1223,0), (1,7,1217), (3,1223,0), (1,3,1223), (5,1223,0), (1229,0,0), (1,1229,0), (1231,0,0), (1,1231,0), (1,3,1229), (3,1231,0), (1,3,1231), (5,1231,0), (1237,0,0), (1,1237,0), (1,7,1231), (3,1237,0), (1,3,1237), (5,1237,0), (1,5,1237), (7,1237,0), (1,7,1237), (17,1229,0), (1,17,1229), (11,1237,0), (1249,0,0), (1,1249,0)]
private lemma c_24 (n : ℕ) (h1 : 1201 ≤ n) (h2 : n < 1251) : Goal218 n :=
  checkList_spec w_24 1201 (by decide) n h1 (by simpa [w_24] using h2)

private def w_25 : List (ℕ × ℕ × ℕ) := [(1,13,1237), (3,1249,0), (1,3,1249), (5,1249,0), (1,5,1249), (7,1249,0), (1,7,1249), (29,1229,0), (1259,0,0), (1,1259,0), (1,11,1249), (3,1259,0), (1,3,1259), (5,1259,0), (1,5,1259), (7,1259,0), (1,7,1259), (19,1249,0), (1,19,1249), (11,1259,0), (1,11,1259), (13,1259,0), (1,13,1259), (37,1237,0), (1,37,1237), (17,1259,0), (1277,0,0), (1,1277,0), (1279,0,0), (1,1279,0), (1,3,1277), (3,1279,0), (1283,0,0), (1,1283,0), (1,5,1279), (3,1283,0), (1,3,1283), (5,1283,0), (1289,0,0), (1,1289,0), (1291,0,0), (1,1291,0), (1,3,1289), (3,1291,0), (1,3,1291), (5,1291,0), (1297,0,0), (1,1297,0), (1,7,1291), (3,1297,0)]
private lemma c_25 (n : ℕ) (h1 : 1251 ≤ n) (h2 : n < 1301) : Goal218 n :=
  checkList_spec w_25 1251 (by decide) n h1 (by simpa [w_25] using h2)

private def w_26 : List (ℕ × ℕ × ℕ) := [(1301,0,0), (1,1301,0), (1303,0,0), (1,1303,0), (1,3,1301), (3,1303,0), (1307,0,0), (1,1307,0), (1,5,1303), (3,1307,0), (1,3,1307), (5,1307,0), (1,5,1307), (7,1307,0), (1,7,1307), (13,1303,0), (1,13,1303), (11,1307,0), (1319,0,0), (1,1319,0), (1321,0,0), (1,1321,0), (1,3,1319), (3,1321,0), (1,3,1321), (5,1321,0), (1327,0,0), (1,1327,0), (1,7,1321), (3,1327,0), (1,3,1327), (5,1327,0), (1,5,1327), (7,1327,0), (1,7,1327), (17,1319,0), (1,17,1319), (11,1327,0), (1,11,1327), (13,1327,0), (1,13,1327), (23,1319,0), (1,23,1319), (17,1327,0), (1,17,1327), (19,1327,0), (1,19,1327), (29,1319,0), (1,29,1319), (23,1327,0)]
private lemma c_26 (n : ℕ) (h1 : 1301 ≤ n) (h2 : n < 1351) : Goal218 n :=
  checkList_spec w_26 1301 (by decide) n h1 (by simpa [w_26] using h2)

private def w_27 : List (ℕ × ℕ × ℕ) := [(1,23,1327), (31,1321,0), (1,31,1321), (47,1307,0), (1,47,1307), (29,1327,0), (1,29,1327), (31,1327,0), (1,31,1327), (41,1319,0), (1361,0,0), (1,1361,0), (1,41,1321), (3,1361,0), (1,3,1361), (5,1361,0), (1367,0,0), (1,1367,0), (1,7,1361), (3,1367,0), (1,3,1367), (5,1367,0), (1373,0,0), (1,1373,0), (1,7,1367), (3,1373,0), (1,3,1373), (5,1373,0), (1,5,1373), (7,1373,0), (1381,0,0), (1,1381,0), (1,61,1321), (3,1381,0), (1,3,1381), (5,1381,0), (1,5,1381), (7,1381,0), (1,7,1381), (17,1373,0), (1,17,1373), (11,1381,0), (1,11,1381), (13,1381,0), (1,13,1381), (23,1373,0), (1,23,1373), (17,1381,0), (1399,0,0), (1,1399,0)]
private lemma c_27 (n : ℕ) (h1 : 1351 ≤ n) (h2 : n < 1401) : Goal218 n :=
  checkList_spec w_27 1351 (by decide) n h1 (by simpa [w_27] using h2)

private def w_28 : List (ℕ × ℕ × ℕ) := [(1,19,1381), (3,1399,0), (1,3,1399), (5,1399,0), (1,5,1399), (7,1399,0), (1,7,1399), (41,1367,0), (1409,0,0), (1,1409,0), (1,11,1399), (3,1409,0), (1,3,1409), (5,1409,0), (1,5,1409), (7,1409,0), (1,7,1409), (19,1399,0), (1,19,1399), (11,1409,0), (1,11,1409), (13,1409,0), (1423,0,0), (1,1423,0), (1,43,1381), (3,1423,0), (1427,0,0), (1,1427,0), (1429,0,0), (1,1429,0), (1,3,1427), (3,1429,0), (1433,0,0), (1,1433,0), (1,5,1429), (3,1433,0), (1,3,1433), (5,1433,0), (1439,0,0), (1,1439,0), (1,7,1433), (3,1439,0), (1,3,1439), (5,1439,0), (1,5,1439), (7,1439,0), (1447,0,0), (1,1447,0), (1,19,1429), (3,1447,0)]
private lemma c_28 (n : ℕ) (h1 : 1401 ≤ n) (h2 : n < 1451) : Goal218 n :=
  checkList_spec w_28 1401 (by decide) n h1 (by simpa [w_28] using h2)

private def w_29 : List (ℕ × ℕ × ℕ) := [(1451,0,0), (1,1451,0), (1453,0,0), (1,1453,0), (1,3,1451), (3,1453,0), (1,3,1453), (5,1453,0), (1459,0,0), (1,1459,0), (1,7,1453), (3,1459,0), (1,3,1459), (5,1459,0), (1,5,1459), (7,1459,0), (1,7,1459), (17,1451,0), (1,17,1451), (11,1459,0), (1471,0,0), (1,1471,0), (1,13,1459), (3,1471,0), (1,3,1471), (5,1471,0), (1,5,1471), (7,1471,0), (1,7,1471), (29,1451,0), (1481,0,0), (1,1481,0), (1483,0,0), (1,1483,0), (1,3,1481), (3,1483,0), (1487,0,0), (1,1487,0), (1489,0,0), (1,1489,0), (1,3,1487), (3,1489,0), (1493,0,0), (1,1493,0), (1,5,1489), (3,1493,0), (1,3,1493), (5,1493,0), (1499,0,0), (1,1499,0)]
private lemma c_29 (n : ℕ) (h1 : 1451 ≤ n) (h2 : n < 1501) : Goal218 n :=
  checkList_spec w_29 1451 (by decide) n h1 (by simpa [w_29] using h2)

private def w_30 : List (ℕ × ℕ × ℕ) := [(1,7,1493), (3,1499,0), (1,3,1499), (5,1499,0), (1,5,1499), (7,1499,0), (1,7,1499), (19,1489,0), (1,19,1489), (11,1499,0), (1511,0,0), (1,1511,0), (1,13,1499), (3,1511,0), (1,3,1511), (5,1511,0), (1,5,1511), (7,1511,0), (1,7,1511), (31,1489,0), (1,31,1489), (11,1511,0), (1523,0,0), (1,1523,0), (1,13,1511), (3,1523,0), (1,3,1523), (5,1523,0), (1,5,1523), (7,1523,0), (1531,0,0), (1,1531,0), (1,43,1489), (3,1531,0), (1,3,1531), (5,1531,0), (1,5,1531), (7,1531,0), (1,7,1531), (17,1523,0), (1,17,1523), (11,1531,0), (1543,0,0), (1,1543,0), (1,13,1531), (3,1543,0), (1,3,1543), (5,1543,0), (1549,0,0), (1,1549,0)]
private lemma c_30 (n : ℕ) (h1 : 1501 ≤ n) (h2 : n < 1551) : Goal218 n :=
  checkList_spec w_30 1501 (by decide) n h1 (by simpa [w_30] using h2)

private def w_31 : List (ℕ × ℕ × ℕ) := [(1,7,1543), (3,1549,0), (1553,0,0), (1,1553,0), (1,5,1549), (3,1553,0), (1,3,1553), (5,1553,0), (1559,0,0), (1,1559,0), (1,7,1553), (3,1559,0), (1,3,1559), (5,1559,0), (1,5,1559), (7,1559,0), (1567,0,0), (1,1567,0), (1,19,1549), (3,1567,0), (1571,0,0), (1,1571,0), (1,5,1567), (3,1571,0), (1,3,1571), (5,1571,0), (1,5,1571), (7,1571,0), (1579,0,0), (1,1579,0), (1,13,1567), (3,1579,0), (1583,0,0), (1,1583,0), (1,5,1579), (3,1583,0), (1,3,1583), (5,1583,0), (1,5,1583), (7,1583,0), (1,7,1583), (13,1579,0), (1,13,1579), (11,1583,0), (1,11,1583), (13,1583,0), (1597,0,0), (1,1597,0), (1,19,1579), (3,1597,0)]
private lemma c_31 (n : ℕ) (h1 : 1551 ≤ n) (h2 : n < 1601) : Goal218 n :=
  checkList_spec w_31 1551 (by decide) n h1 (by simpa [w_31] using h2)

private def w_32 : List (ℕ × ℕ × ℕ) := [(1601,0,0), (1,1601,0), (1,5,1597), (3,1601,0), (1,3,1601), (5,1601,0), (1607,0,0), (1,1607,0), (1609,0,0), (1,1609,0), (1,3,1607), (3,1609,0), (1613,0,0), (1,1613,0), (1,5,1609), (3,1613,0), (1,3,1613), (5,1613,0), (1619,0,0), (1,1619,0), (1621,0,0), (1,1621,0), (1,3,1619), (3,1621,0), (1,3,1621), (5,1621,0), (1627,0,0), (1,1627,0), (1,7,1621), (3,1627,0), (1,3,1627), (5,1627,0), (1,5,1627), (7,1627,0), (1,7,1627), (17,1619,0), (1637,0,0), (1,1637,0), (1,11,1627), (3,1637,0), (1,3,1637), (5,1637,0), (1,5,1637), (7,1637,0), (1,7,1637), (19,1627,0), (1,19,1627), (11,1637,0), (1,11,1637), (13,1637,0)]
private lemma c_32 (n : ℕ) (h1 : 1601 ≤ n) (h2 : n < 1651) : Goal218 n :=
  checkList_spec w_32 1601 (by decide) n h1 (by simpa [w_32] using h2)

private def w_33 : List (ℕ × ℕ × ℕ) := [(1,13,1637), (31,1621,0), (1,31,1621), (17,1637,0), (1,17,1637), (19,1637,0), (1657,0,0), (1,1657,0), (1,31,1627), (3,1657,0), (1,3,1657), (5,1657,0), (1663,0,0), (1,1663,0), (1,7,1657), (3,1663,0), (1667,0,0), (1,1667,0), (1669,0,0), (1,1669,0), (1,3,1667), (3,1669,0), (1,3,1669), (5,1669,0), (1,5,1669), (7,1669,0), (1,7,1669), (11,1667,0), (1,11,1667), (11,1669,0), (1,11,1669), (13,1669,0), (1,13,1669), (17,1667,0), (1,17,1667), (17,1669,0), (1,17,1669), (19,1669,0), (1,19,1669), (23,1667,0), (1,23,1667), (23,1669,0), (1693,0,0), (1,1693,0), (1,31,1663), (3,1693,0), (1697,0,0), (1,1697,0), (1699,0,0), (1,1699,0)]
private lemma c_33 (n : ℕ) (h1 : 1651 ≤ n) (h2 : n < 1701) : Goal218 n :=
  checkList_spec w_33 1651 (by decide) n h1 (by simpa [w_33] using h2)

private def w_34 : List (ℕ × ℕ × ℕ) := [(1,3,1697), (3,1699,0), (1,3,1699), (5,1699,0), (1,5,1699), (7,1699,0), (1,7,1699), (11,1697,0), (1709,0,0), (1,1709,0), (1,11,1699), (3,1709,0), (1,3,1709), (5,1709,0), (1,5,1709), (7,1709,0), (1,7,1709), (19,1699,0), (1,19,1699), (11,1709,0), (1721,0,0), (1,1721,0), (1723,0,0), (1,1723,0), (1,3,1721), (3,1723,0), (1,3,1723), (5,1723,0), (1,5,1723), (7,1723,0), (1,7,1723), (11,1721,0), (1733,0,0), (1,1733,0), (1,11,1723), (3,1733,0), (1,3,1733), (5,1733,0), (1,5,1733), (7,1733,0), (1741,0,0), (1,1741,0), (1,19,1723), (3,1741,0), (1,3,1741), (5,1741,0), (1747,0,0), (1,1747,0), (1,7,1741), (3,1747,0)]
private lemma c_34 (n : ℕ) (h1 : 1701 ≤ n) (h2 : n < 1751) : Goal218 n :=
  checkList_spec w_34 1701 (by decide) n h1 (by simpa [w_34] using h2)

private def w_35 : List (ℕ × ℕ × ℕ) := [(1,3,1747), (5,1747,0), (1753,0,0), (1,1753,0), (1,7,1747), (3,1753,0), (1,3,1753), (5,1753,0), (1759,0,0), (1,1759,0), (1,7,1753), (3,1759,0), (1,3,1759), (5,1759,0), (1,5,1759), (7,1759,0), (1,7,1759), (47,1721,0), (1,47,1721), (11,1759,0), (1,11,1759), (13,1759,0), (1,13,1759), (41,1733,0), (1,41,1733), (17,1759,0), (1777,0,0), (1,1777,0), (1,19,1759), (3,1777,0), (1,3,1777), (5,1777,0), (1783,0,0), (1,1783,0), (1,7,1777), (3,1783,0), (1787,0,0), (1,1787,0), (1789,0,0), (1,1789,0), (1,3,1787), (3,1789,0), (1,3,1789), (5,1789,0), (1,5,1789), (7,1789,0), (1,7,1789), (11,1787,0), (1,11,1787), (11,1789,0)]
private lemma c_35 (n : ℕ) (h1 : 1751 ≤ n) (h2 : n < 1801) : Goal218 n :=
  checkList_spec w_35 1751 (by decide) n h1 (by simpa [w_35] using h2)

private def w_36 : List (ℕ × ℕ × ℕ) := [(1801,0,0), (1,1801,0), (1,13,1789), (3,1801,0), (1,3,1801), (5,1801,0), (1,5,1801), (7,1801,0), (1,7,1801), (23,1787,0), (1811,0,0), (1,1811,0), (1,11,1801), (3,1811,0), (1,3,1811), (5,1811,0), (1,5,1811), (7,1811,0), (1,7,1811), (19,1801,0), (1,19,1801), (11,1811,0), (1823,0,0), (1,1823,0), (1,13,1811), (3,1823,0), (1,3,1823), (5,1823,0), (1,5,1823), (7,1823,0), (1831,0,0), (1,1831,0), (1,31,1801), (3,1831,0), (1,3,1831), (5,1831,0), (1,5,1831), (7,1831,0), (1,7,1831), (17,1823,0), (1,17,1823), (11,1831,0), (1,11,1831), (13,1831,0), (1,13,1831), (23,1823,0), (1847,0,0), (1,1847,0), (1,17,1831), (3,1847,0)]
private lemma c_36 (n : ℕ) (h1 : 1801 ≤ n) (h2 : n < 1851) : Goal218 n :=
  checkList_spec w_36 1801 (by decide) n h1 (by simpa [w_36] using h2)

private def w_37 : List (ℕ × ℕ × ℕ) := [(1,3,1847), (5,1847,0), (1,5,1847), (7,1847,0), (1,7,1847), (67,1789,0), (1,67,1789), (11,1847,0), (1,11,1847), (13,1847,0), (1861,0,0), (1,1861,0), (1,31,1831), (3,1861,0), (1,3,1861), (5,1861,0), (1867,0,0), (1,1867,0), (1,7,1861), (3,1867,0), (1871,0,0), (1,1871,0), (1873,0,0), (1,1873,0), (1,3,1871), (3,1873,0), (1877,0,0), (1,1877,0), (1879,0,0), (1,1879,0), (1,3,1877), (3,1879,0), (1,3,1879), (5,1879,0), (1,5,1879), (7,1879,0), (1,7,1879), (11,1877,0), (1889,0,0), (1,1889,0), (1,11,1879), (3,1889,0), (1,3,1889), (5,1889,0), (1,5,1889), (7,1889,0), (1,7,1889), (19,1879,0), (1,19,1879), (11,1889,0)]
private lemma c_37 (n : ℕ) (h1 : 1851 ≤ n) (h2 : n < 1901) : Goal218 n :=
  checkList_spec w_37 1851 (by decide) n h1 (by simpa [w_37] using h2)

private def w_38 : List (ℕ × ℕ × ℕ) := [(1901,0,0), (1,1901,0), (1,13,1889), (3,1901,0), (1,3,1901), (5,1901,0), (1907,0,0), (1,1907,0), (1,7,1901), (3,1907,0), (1,3,1907), (5,1907,0), (1913,0,0), (1,1913,0), (1,7,1907), (3,1913,0), (1,3,1913), (5,1913,0), (1,5,1913), (7,1913,0), (1,7,1913), (43,1879,0), (1,43,1879), (11,1913,0), (1,11,1913), (13,1913,0), (1,13,1913), (61,1867,0), (1,61,1867), (17,1913,0), (1931,0,0), (1,1931,0), (1933,0,0), (1,1933,0), (1,3,1931), (3,1933,0), (1,3,1933), (5,1933,0), (1,5,1933), (7,1933,0), (1,7,1933), (11,1931,0), (1,11,1931), (11,1933,0), (1,11,1933), (13,1933,0), (1,13,1933), (17,1931,0), (1949,0,0), (1,1949,0)]
private lemma c_38 (n : ℕ) (h1 : 1901 ≤ n) (h2 : n < 1951) : Goal218 n :=
  checkList_spec w_38 1901 (by decide) n h1 (by simpa [w_38] using h2)

private def w_39 : List (ℕ × ℕ × ℕ) := [(1951,0,0), (1,1951,0), (1,3,1949), (3,1951,0), (1,3,1951), (5,1951,0), (1,5,1951), (7,1951,0), (1,7,1951), (11,1949,0), (1,11,1949), (11,1951,0), (1,11,1951), (13,1951,0), (1,13,1951), (17,1949,0), (1,17,1949), (17,1951,0), (1,17,1951), (19,1951,0), (1,19,1951), (23,1949,0), (1973,0,0), (1,1973,0), (1,23,1951), (3,1973,0), (1,3,1973), (5,1973,0), (1979,0,0), (1,1979,0), (1,7,1973), (3,1979,0), (1,3,1979), (5,1979,0), (1,5,1979), (7,1979,0), (1987,0,0), (1,1987,0), (1,37,1951), (3,1987,0), (1,3,1987), (5,1987,0), (1993,0,0), (1,1993,0), (1,7,1987), (3,1993,0), (1997,0,0), (1,1997,0), (1999,0,0), (1,1999,0)]
private lemma c_39 (n : ℕ) (h1 : 1951 ≤ n) (h2 : n < 2001) : Goal218 n :=
  checkList_spec w_39 1951 (by decide) n h1 (by simpa [w_39] using h2)

private def w_40 : List (ℕ × ℕ × ℕ) := [(1,3,1997), (3,1999,0), (2003,0,0), (1,2003,0), (1,5,1999), (3,2003,0), (1,3,2003), (5,2003,0), (1,5,2003), (7,2003,0), (2011,0,0), (1,2011,0), (1,13,1999), (3,2011,0), (1,3,2011), (5,2011,0), (2017,0,0), (1,2017,0), (1,7,2011), (3,2017,0), (1,3,2017), (5,2017,0), (1,5,2017), (7,2017,0), (1,7,2017), (23,2003,0), (2027,0,0), (1,2027,0), (2029,0,0), (1,2029,0), (1,3,2027), (3,2029,0), (1,3,2029), (5,2029,0), (1,5,2029), (7,2029,0), (1,7,2029), (11,2027,0), (2039,0,0), (1,2039,0), (1,11,2029), (3,2039,0), (1,3,2039), (5,2039,0), (1,5,2039), (7,2039,0), (1,7,2039), (19,2029,0), (1,19,2029), (11,2039,0)]
private lemma c_40 (n : ℕ) (h1 : 2001 ≤ n) (h2 : n < 2051) : Goal218 n :=
  checkList_spec w_40 2001 (by decide) n h1 (by simpa [w_40] using h2)

private def w_41 : List (ℕ × ℕ × ℕ) := [(1,11,2039), (13,2039,0), (2053,0,0), (1,2053,0), (1,37,2017), (3,2053,0), (1,3,2053), (5,2053,0), (1,5,2053), (7,2053,0), (1,7,2053), (23,2039,0), (2063,0,0), (1,2063,0), (1,11,2053), (3,2063,0), (1,3,2063), (5,2063,0), (2069,0,0), (1,2069,0), (1,7,2063), (3,2069,0), (1,3,2069), (5,2069,0), (1,5,2069), (7,2069,0), (1,7,2069), (61,2017,0), (1,61,2017), (11,2069,0), (2081,0,0), (1,2081,0), (2083,0,0), (1,2083,0), (1,3,2081), (3,2083,0), (2087,0,0), (1,2087,0), (2089,0,0), (1,2089,0), (1,3,2087), (3,2089,0), (1,3,2089), (5,2089,0), (1,5,2089), (7,2089,0), (1,7,2089), (11,2087,0), (2099,0,0), (1,2099,0)]
private lemma c_41 (n : ℕ) (h1 : 2051 ≤ n) (h2 : n < 2101) : Goal218 n :=
  checkList_spec w_41 2051 (by decide) n h1 (by simpa [w_41] using h2)

private def w_42 : List (ℕ × ℕ × ℕ) := [(1,11,2089), (3,2099,0), (1,3,2099), (5,2099,0), (1,5,2099), (7,2099,0), (1,7,2099), (19,2089,0), (1,19,2089), (11,2099,0), (2111,0,0), (1,2111,0), (2113,0,0), (1,2113,0), (1,3,2111), (3,2113,0), (1,3,2113), (5,2113,0), (1,5,2113), (7,2113,0), (1,7,2113), (11,2111,0), (1,11,2111), (11,2113,0), (1,11,2113), (13,2113,0), (1,13,2113), (17,2111,0), (2129,0,0), (1,2129,0), (2131,0,0), (1,2131,0), (1,3,2129), (3,2131,0), (1,3,2131), (5,2131,0), (2137,0,0), (1,2137,0), (1,7,2131), (3,2137,0), (2141,0,0), (1,2141,0), (2143,0,0), (1,2143,0), (1,3,2141), (3,2143,0), (1,3,2143), (5,2143,0), (1,5,2143), (7,2143,0)]
private lemma c_42 (n : ℕ) (h1 : 2101 ≤ n) (h2 : n < 2151) : Goal218 n :=
  checkList_spec w_42 2101 (by decide) n h1 (by simpa [w_42] using h2)

private def w_43 : List (ℕ × ℕ × ℕ) := [(1,7,2143), (11,2141,0), (2153,0,0), (1,2153,0), (1,11,2143), (3,2153,0), (1,3,2153), (5,2153,0), (1,5,2153), (7,2153,0), (2161,0,0), (1,2161,0), (1,19,2143), (3,2161,0), (1,3,2161), (5,2161,0), (1,5,2161), (7,2161,0), (1,7,2161), (17,2153,0), (1,17,2153), (11,2161,0), (1,11,2161), (13,2161,0), (1,13,2161), (23,2153,0), (1,23,2153), (17,2161,0), (2179,0,0), (1,2179,0), (1,19,2161), (3,2179,0), (1,3,2179), (5,2179,0), (1,5,2179), (7,2179,0), (1,7,2179), (47,2141,0), (1,47,2141), (11,2179,0), (1,11,2179), (13,2179,0), (1,13,2179), (41,2153,0), (1,41,2153), (17,2179,0), (1,17,2179), (19,2179,0), (1,19,2179), (47,2153,0)]
private lemma c_43 (n : ℕ) (h1 : 2151 ≤ n) (h2 : n < 2201) : Goal218 n :=
  checkList_spec w_43 2151 (by decide) n h1 (by simpa [w_43] using h2)

private def w_44 : List (ℕ × ℕ × ℕ) := [(1,47,2153), (23,2179,0), (2203,0,0), (1,2203,0), (1,43,2161), (3,2203,0), (2207,0,0), (1,2207,0), (1,5,2203), (3,2207,0), (1,3,2207), (5,2207,0), (2213,0,0), (1,2213,0), (1,7,2207), (3,2213,0), (1,3,2213), (5,2213,0), (1,5,2213), (7,2213,0), (2221,0,0), (1,2221,0), (1,19,2203), (3,2221,0), (1,3,2221), (5,2221,0), (1,5,2221), (7,2221,0), (1,7,2221), (17,2213,0), (1,17,2213), (11,2221,0), (1,11,2221), (13,2221,0), (1,13,2221), (23,2213,0), (2237,0,0), (1,2237,0), (2239,0,0), (1,2239,0), (1,3,2237), (3,2239,0), (2243,0,0), (1,2243,0), (1,5,2239), (3,2243,0), (1,3,2243), (5,2243,0), (1,5,2243), (7,2243,0)]
private lemma c_44 (n : ℕ) (h1 : 2201 ≤ n) (h2 : n < 2251) : Goal218 n :=
  checkList_spec w_44 2201 (by decide) n h1 (by simpa [w_44] using h2)

private def w_45 : List (ℕ × ℕ × ℕ) := [(2251,0,0), (1,2251,0), (1,13,2239), (3,2251,0), (1,3,2251), (5,2251,0), (1,5,2251), (7,2251,0), (1,7,2251), (17,2243,0), (1,17,2243), (11,2251,0), (1,11,2251), (13,2251,0), (1,13,2251), (23,2243,0), (2267,0,0), (1,2267,0), (2269,0,0), (1,2269,0), (1,3,2267), (3,2269,0), (2273,0,0), (1,2273,0), (1,5,2269), (3,2273,0), (1,3,2273), (5,2273,0), (1,5,2273), (7,2273,0), (2281,0,0), (1,2281,0), (1,13,2269), (3,2281,0), (1,3,2281), (5,2281,0), (2287,0,0), (1,2287,0), (1,7,2281), (3,2287,0), (1,3,2287), (5,2287,0), (2293,0,0), (1,2293,0), (1,7,2287), (3,2293,0), (2297,0,0), (1,2297,0), (1,5,2293), (3,2297,0)]
private lemma c_45 (n : ℕ) (h1 : 2251 ≤ n) (h2 : n < 2301) : Goal218 n :=
  checkList_spec w_45 2251 (by decide) n h1 (by simpa [w_45] using h2)

private def w_46 : List (ℕ × ℕ × ℕ) := [(1,3,2297), (5,2297,0), (1,5,2297), (7,2297,0), (1,7,2297), (13,2293,0), (1,13,2293), (11,2297,0), (2309,0,0), (1,2309,0), (2311,0,0), (1,2311,0), (1,3,2309), (3,2311,0), (1,3,2311), (5,2311,0), (1,5,2311), (7,2311,0), (1,7,2311), (11,2309,0), (1,11,2309), (11,2311,0), (1,11,2311), (13,2311,0), (1,13,2311), (17,2309,0), (1,17,2309), (17,2311,0), (1,17,2311), (19,2311,0), (1,19,2311), (23,2309,0), (2333,0,0), (1,2333,0), (1,23,2311), (3,2333,0), (1,3,2333), (5,2333,0), (2339,0,0), (1,2339,0), (2341,0,0), (1,2341,0), (1,3,2339), (3,2341,0), (1,3,2341), (5,2341,0), (2347,0,0), (1,2347,0), (1,7,2341), (3,2347,0)]
private lemma c_46 (n : ℕ) (h1 : 2301 ≤ n) (h2 : n < 2351) : Goal218 n :=
  checkList_spec w_46 2301 (by decide) n h1 (by simpa [w_46] using h2)

private def w_47 : List (ℕ × ℕ × ℕ) := [(2351,0,0), (1,2351,0), (1,5,2347), (3,2351,0), (1,3,2351), (5,2351,0), (2357,0,0), (1,2357,0), (1,7,2351), (3,2357,0), (1,3,2357), (5,2357,0), (1,5,2357), (7,2357,0), (1,7,2357), (19,2347,0), (1,19,2347), (11,2357,0), (1,11,2357), (13,2357,0), (2371,0,0), (1,2371,0), (1,31,2341), (3,2371,0), (1,3,2371), (5,2371,0), (2377,0,0), (1,2377,0), (1,7,2371), (3,2377,0), (2381,0,0), (1,2381,0), (2383,0,0), (1,2383,0), (1,3,2381), (3,2383,0), (1,3,2383), (5,2383,0), (2389,0,0), (1,2389,0), (1,7,2383), (3,2389,0), (2393,0,0), (1,2393,0), (1,5,2389), (3,2393,0), (1,3,2393), (5,2393,0), (2399,0,0), (1,2399,0)]
private lemma c_47 (n : ℕ) (h1 : 2351 ≤ n) (h2 : n < 2401) : Goal218 n :=
  checkList_spec w_47 2351 (by decide) n h1 (by simpa [w_47] using h2)

private def w_48 : List (ℕ × ℕ × ℕ) := [(1,7,2393), (3,2399,0), (1,3,2399), (5,2399,0), (1,5,2399), (7,2399,0), (1,7,2399), (19,2389,0), (1,19,2389), (11,2399,0), (2411,0,0), (1,2411,0), (1,13,2399), (3,2411,0), (1,3,2411), (5,2411,0), (2417,0,0), (1,2417,0), (1,7,2411), (3,2417,0), (1,3,2417), (5,2417,0), (2423,0,0), (1,2423,0), (1,7,2417), (3,2423,0), (1,3,2423), (5,2423,0), (1,5,2423), (7,2423,0), (1,7,2423), (43,2389,0), (1,43,2389), (11,2423,0), (1,11,2423), (13,2423,0), (2437,0,0), (1,2437,0), (1,61,2377), (3,2437,0), (2441,0,0), (1,2441,0), (1,5,2437), (3,2441,0), (1,3,2441), (5,2441,0), (2447,0,0), (1,2447,0), (1,7,2441), (3,2447,0)]
private lemma c_48 (n : ℕ) (h1 : 2401 ≤ n) (h2 : n < 2451) : Goal218 n :=
  checkList_spec w_48 2401 (by decide) n h1 (by simpa [w_48] using h2)

private def w_49 : List (ℕ × ℕ × ℕ) := [(1,3,2447), (5,2447,0), (1,5,2447), (7,2447,0), (1,7,2447), (19,2437,0), (1,19,2437), (11,2447,0), (2459,0,0), (1,2459,0), (1,13,2447), (3,2459,0), (1,3,2459), (5,2459,0), (1,5,2459), (7,2459,0), (2467,0,0), (1,2467,0), (1,31,2437), (3,2467,0), (1,3,2467), (5,2467,0), (2473,0,0), (1,2473,0), (1,7,2467), (3,2473,0), (2477,0,0), (1,2477,0), (1,5,2473), (3,2477,0), (1,3,2477), (5,2477,0), (1,5,2477), (7,2477,0), (1,7,2477), (13,2473,0), (1,13,2473), (11,2477,0), (1,11,2477), (13,2477,0), (1,13,2477), (19,2473,0), (1,19,2473), (17,2477,0), (1,17,2477), (19,2477,0), (1,19,2477), (31,2467,0), (1,31,2467), (23,2477,0)]
private lemma c_49 (n : ℕ) (h1 : 2451 ≤ n) (h2 : n < 2501) : Goal218 n :=
  checkList_spec w_49 2451 (by decide) n h1 (by simpa [w_49] using h2)

private def w_50 : List (ℕ × ℕ × ℕ) := [(1,23,2477), (29,2473,0), (2503,0,0), (1,2503,0), (1,31,2473), (3,2503,0), (1,3,2503), (5,2503,0), (1,5,2503), (7,2503,0), (1,7,2503), (53,2459,0), (1,53,2459), (11,2503,0), (1,11,2503), (13,2503,0), (1,13,2503), (41,2477,0), (1,41,2477), (17,2503,0), (2521,0,0), (1,2521,0), (1,19,2503), (3,2521,0), (1,3,2521), (5,2521,0), (1,5,2521), (7,2521,0), (1,7,2521), (53,2477,0), (2531,0,0), (1,2531,0), (1,11,2521), (3,2531,0), (1,3,2531), (5,2531,0), (1,5,2531), (7,2531,0), (2539,0,0), (1,2539,0), (1,19,2521), (3,2539,0), (2543,0,0), (1,2543,0), (1,5,2539), (3,2543,0), (1,3,2543), (5,2543,0), (2549,0,0), (1,2549,0)]
private lemma c_50 (n : ℕ) (h1 : 2501 ≤ n) (h2 : n < 2551) : Goal218 n :=
  checkList_spec w_50 2501 (by decide) n h1 (by simpa [w_50] using h2)

private def w_51 : List (ℕ × ℕ × ℕ) := [(2551,0,0), (1,2551,0), (1,3,2549), (3,2551,0), (1,3,2551), (5,2551,0), (2557,0,0), (1,2557,0), (1,7,2551), (3,2557,0), (1,3,2557), (5,2557,0), (1,5,2557), (7,2557,0), (1,7,2557), (17,2549,0), (1,17,2549), (11,2557,0), (1,11,2557), (13,2557,0), (1,13,2557), (23,2549,0), (1,23,2549), (17,2557,0), (1,17,2557), (19,2557,0), (1,19,2557), (29,2549,0), (2579,0,0), (1,2579,0), (1,23,2557), (3,2579,0), (1,3,2579), (5,2579,0), (1,5,2579), (7,2579,0), (1,7,2579), (31,2557,0), (1,31,2557), (11,2579,0), (2591,0,0), (1,2591,0), (2593,0,0), (1,2593,0), (1,3,2591), (3,2593,0), (1,3,2593), (5,2593,0), (1,5,2593), (7,2593,0)]
private lemma c_51 (n : ℕ) (h1 : 2551 ≤ n) (h2 : n < 2601) : Goal218 n :=
  checkList_spec w_51 2551 (by decide) n h1 (by simpa [w_51] using h2)

private def w_52 : List (ℕ × ℕ × ℕ) := [(1,7,2593), (11,2591,0), (1,11,2591), (11,2593,0), (1,11,2593), (13,2593,0), (1,13,2593), (17,2591,0), (2609,0,0), (1,2609,0), (1,17,2593), (3,2609,0), (1,3,2609), (5,2609,0), (1,5,2609), (7,2609,0), (2617,0,0), (1,2617,0), (1,61,2557), (3,2617,0), (2621,0,0), (1,2621,0), (1,5,2617), (3,2621,0), (1,3,2621), (5,2621,0), (1,5,2621), (7,2621,0), (1,7,2621), (13,2617,0), (1,13,2617), (11,2621,0), (2633,0,0), (1,2633,0), (1,13,2621), (3,2633,0), (1,3,2633), (5,2633,0), (1,5,2633), (7,2633,0), (1,7,2633), (103,2539,0), (1,103,2539), (11,2633,0), (1,11,2633), (13,2633,0), (2647,0,0), (1,2647,0), (1,31,2617), (3,2647,0)]
private lemma c_52 (n : ℕ) (h1 : 2601 ≤ n) (h2 : n < 2651) : Goal218 n :=
  checkList_spec w_52 2601 (by decide) n h1 (by simpa [w_52] using h2)

private def w_53 : List (ℕ × ℕ × ℕ) := [(1,3,2647), (5,2647,0), (1,5,2647), (7,2647,0), (1,7,2647), (23,2633,0), (2657,0,0), (1,2657,0), (2659,0,0), (1,2659,0), (1,3,2657), (3,2659,0), (2663,0,0), (1,2663,0), (1,5,2659), (3,2663,0), (1,3,2663), (5,2663,0), (1,5,2663), (7,2663,0), (2671,0,0), (1,2671,0), (1,13,2659), (3,2671,0), (1,3,2671), (5,2671,0), (2677,0,0), (1,2677,0), (1,7,2671), (3,2677,0), (1,3,2677), (5,2677,0), (2683,0,0), (1,2683,0), (1,7,2677), (3,2683,0), (2687,0,0), (1,2687,0), (2689,0,0), (1,2689,0), (1,3,2687), (3,2689,0), (2693,0,0), (1,2693,0), (1,5,2689), (3,2693,0), (1,3,2693), (5,2693,0), (2699,0,0), (1,2699,0)]
private lemma c_53 (n : ℕ) (h1 : 2651 ≤ n) (h2 : n < 2701) : Goal218 n :=
  checkList_spec w_53 2651 (by decide) n h1 (by simpa [w_53] using h2)

private def w_54 : List (ℕ × ℕ × ℕ) := [(1,7,2693), (3,2699,0), (1,3,2699), (5,2699,0), (1,5,2699), (7,2699,0), (2707,0,0), (1,2707,0), (1,19,2689), (3,2707,0), (2711,0,0), (1,2711,0), (2713,0,0), (1,2713,0), (1,3,2711), (3,2713,0), (1,3,2713), (5,2713,0), (2719,0,0), (1,2719,0), (1,7,2713), (3,2719,0), (1,3,2719), (5,2719,0), (1,5,2719), (7,2719,0), (1,7,2719), (17,2711,0), (2729,0,0), (1,2729,0), (2731,0,0), (1,2731,0), (1,3,2729), (3,2731,0), (1,3,2731), (5,2731,0), (1,5,2731), (7,2731,0), (1,7,2731), (11,2729,0), (2741,0,0), (1,2741,0), (1,11,2731), (3,2741,0), (1,3,2741), (5,2741,0), (1,5,2741), (7,2741,0), (2749,0,0), (1,2749,0)]
private lemma c_54 (n : ℕ) (h1 : 2701 ≤ n) (h2 : n < 2751) : Goal218 n :=
  checkList_spec w_54 2701 (by decide) n h1 (by simpa [w_54] using h2)

private def w_55 : List (ℕ × ℕ × ℕ) := [(1,19,2731), (3,2749,0), (2753,0,0), (1,2753,0), (1,5,2749), (3,2753,0), (1,3,2753), (5,2753,0), (1,5,2753), (7,2753,0), (1,7,2753), (13,2749,0), (1,13,2749), (11,2753,0), (1,11,2753), (13,2753,0), (2767,0,0), (1,2767,0), (1,19,2749), (3,2767,0), (1,3,2767), (5,2767,0), (1,5,2767), (7,2767,0), (1,7,2767), (23,2753,0), (2777,0,0), (1,2777,0), (1,11,2767), (3,2777,0), (1,3,2777), (5,2777,0), (1,5,2777), (7,2777,0), (1,7,2777), (19,2767,0), (1,19,2767), (11,2777,0), (2789,0,0), (1,2789,0), (2791,0,0), (1,2791,0), (1,3,2789), (3,2791,0), (1,3,2791), (5,2791,0), (2797,0,0), (1,2797,0), (1,7,2791), (3,2797,0)]
private lemma c_55 (n : ℕ) (h1 : 2751 ≤ n) (h2 : n < 2801) : Goal218 n :=
  checkList_spec w_55 2751 (by decide) n h1 (by simpa [w_55] using h2)

private def w_56 : List (ℕ × ℕ × ℕ) := [(2801,0,0), (1,2801,0), (2803,0,0), (1,2803,0), (1,3,2801), (3,2803,0), (1,3,2803), (5,2803,0), (1,5,2803), (7,2803,0), (1,7,2803), (11,2801,0), (1,11,2801), (11,2803,0), (1,11,2803), (13,2803,0), (1,13,2803), (17,2801,0), (2819,0,0), (1,2819,0), (1,17,2803), (3,2819,0), (1,3,2819), (5,2819,0), (1,5,2819), (7,2819,0), (1,7,2819), (31,2797,0), (1,31,2797), (11,2819,0), (1,11,2819), (13,2819,0), (2833,0,0), (1,2833,0), (1,31,2803), (3,2833,0), (2837,0,0), (1,2837,0), (1,5,2833), (3,2837,0), (1,3,2837), (5,2837,0), (2843,0,0), (1,2843,0), (1,7,2837), (3,2843,0), (1,3,2843), (5,2843,0), (1,5,2843), (7,2843,0)]
private lemma c_56 (n : ℕ) (h1 : 2801 ≤ n) (h2 : n < 2851) : Goal218 n :=
  checkList_spec w_56 2801 (by decide) n h1 (by simpa [w_56] using h2)

private def w_57 : List (ℕ × ℕ × ℕ) := [(2851,0,0), (1,2851,0), (1,19,2833), (3,2851,0), (1,3,2851), (5,2851,0), (2857,0,0), (1,2857,0), (1,7,2851), (3,2857,0), (2861,0,0), (1,2861,0), (1,5,2857), (3,2861,0), (1,3,2861), (5,2861,0), (1,5,2861), (7,2861,0), (1,7,2861), (13,2857,0), (1,13,2857), (11,2861,0), (1,11,2861), (13,2861,0), (1,13,2861), (19,2857,0), (1,19,2857), (17,2861,0), (2879,0,0), (1,2879,0), (1,19,2861), (3,2879,0), (1,3,2879), (5,2879,0), (1,5,2879), (7,2879,0), (2887,0,0), (1,2887,0), (1,31,2857), (3,2887,0), (1,3,2887), (5,2887,0), (1,5,2887), (7,2887,0), (1,7,2887), (17,2879,0), (2897,0,0), (1,2897,0), (1,11,2887), (3,2897,0)]
private lemma c_57 (n : ℕ) (h1 : 2851 ≤ n) (h2 : n < 2901) : Goal218 n :=
  checkList_spec w_57 2851 (by decide) n h1 (by simpa [w_57] using h2)

private def w_58 : List (ℕ × ℕ × ℕ) := [(1,3,2897), (5,2897,0), (2903,0,0), (1,2903,0), (1,7,2897), (3,2903,0), (1,3,2903), (5,2903,0), (2909,0,0), (1,2909,0), (1,7,2903), (3,2909,0), (1,3,2909), (5,2909,0), (1,5,2909), (7,2909,0), (2917,0,0), (1,2917,0), (1,31,2887), (3,2917,0), (1,3,2917), (5,2917,0), (1,5,2917), (7,2917,0), (1,7,2917), (17,2909,0), (2927,0,0), (1,2927,0), (1,11,2917), (3,2927,0), (1,3,2927), (5,2927,0), (1,5,2927), (7,2927,0), (1,7,2927), (19,2917,0), (1,19,2917), (11,2927,0), (2939,0,0), (1,2939,0), (1,13,2927), (3,2939,0), (1,3,2939), (5,2939,0), (1,5,2939), (7,2939,0), (1,7,2939), (31,2917,0), (1,31,2917), (11,2939,0)]
private lemma c_58 (n : ℕ) (h1 : 2901 ≤ n) (h2 : n < 2951) : Goal218 n :=
  checkList_spec w_58 2901 (by decide) n h1 (by simpa [w_58] using h2)

private def w_59 : List (ℕ × ℕ × ℕ) := [(1,11,2939), (13,2939,0), (2953,0,0), (1,2953,0), (1,37,2917), (3,2953,0), (2957,0,0), (1,2957,0), (1,5,2953), (3,2957,0), (1,3,2957), (5,2957,0), (2963,0,0), (1,2963,0), (1,7,2957), (3,2963,0), (1,3,2963), (5,2963,0), (2969,0,0), (1,2969,0), (2971,0,0), (1,2971,0), (1,3,2969), (3,2971,0), (1,3,2971), (5,2971,0), (1,5,2971), (7,2971,0), (1,7,2971), (11,2969,0), (1,11,2969), (11,2971,0), (1,11,2971), (13,2971,0), (1,13,2971), (17,2969,0), (1,17,2969), (17,2971,0), (1,17,2971), (19,2971,0), (1,19,2971), (23,2969,0), (1,23,2969), (23,2971,0), (1,23,2971), (43,2953,0), (1,43,2953), (29,2969,0), (2999,0,0), (1,2999,0)]
private lemma c_59 (n : ℕ) (h1 : 2951 ≤ n) (h2 : n < 3001) : Goal218 n :=
  checkList_spec w_59 2951 (by decide) n h1 (by simpa [w_59] using h2)

theorem OMA.solution : OMA.R_oeis_a218007_R1.H1 := by
  intro n hlo hhi
  have hlt : n < 3001 := Nat.lt_succ_of_le hhi
  rcases Nat.lt_or_ge n 1501 with t0l | t0r
  ·
    rcases Nat.lt_or_ge n 751 with t1l | t1r
    ·
      rcases Nat.lt_or_ge n 351 with t2l | t2r
      ·
        rcases Nat.lt_or_ge n 151 with t3l | t3r
        ·
          rcases Nat.lt_or_ge n 51 with t4l | t4r
          ·
            exact c_0 n hlo t4l
          ·
            rcases Nat.lt_or_ge n 101 with t5l | t5r
            ·
              exact c_1 n t4r t5l
            ·
              exact c_2 n t5r t3l
        ·
          rcases Nat.lt_or_ge n 251 with t6l | t6r
          ·
            rcases Nat.lt_or_ge n 201 with t7l | t7r
            ·
              exact c_3 n t3r t7l
            ·
              exact c_4 n t7r t6l
          ·
            rcases Nat.lt_or_ge n 301 with t8l | t8r
            ·
              exact c_5 n t6r t8l
            ·
              exact c_6 n t8r t2l
      ·
        rcases Nat.lt_or_ge n 551 with t9l | t9r
        ·
          rcases Nat.lt_or_ge n 451 with t10l | t10r
          ·
            rcases Nat.lt_or_ge n 401 with t11l | t11r
            ·
              exact c_7 n t2r t11l
            ·
              exact c_8 n t11r t10l
          ·
            rcases Nat.lt_or_ge n 501 with t12l | t12r
            ·
              exact c_9 n t10r t12l
            ·
              exact c_10 n t12r t9l
        ·
          rcases Nat.lt_or_ge n 651 with t13l | t13r
          ·
            rcases Nat.lt_or_ge n 601 with t14l | t14r
            ·
              exact c_11 n t9r t14l
            ·
              exact c_12 n t14r t13l
          ·
            rcases Nat.lt_or_ge n 701 with t15l | t15r
            ·
              exact c_13 n t13r t15l
            ·
              exact c_14 n t15r t1l
    ·
      rcases Nat.lt_or_ge n 1101 with t16l | t16r
      ·
        rcases Nat.lt_or_ge n 901 with t17l | t17r
        ·
          rcases Nat.lt_or_ge n 801 with t18l | t18r
          ·
            exact c_15 n t1r t18l
          ·
            rcases Nat.lt_or_ge n 851 with t19l | t19r
            ·
              exact c_16 n t18r t19l
            ·
              exact c_17 n t19r t17l
        ·
          rcases Nat.lt_or_ge n 1001 with t20l | t20r
          ·
            rcases Nat.lt_or_ge n 951 with t21l | t21r
            ·
              exact c_18 n t17r t21l
            ·
              exact c_19 n t21r t20l
          ·
            rcases Nat.lt_or_ge n 1051 with t22l | t22r
            ·
              exact c_20 n t20r t22l
            ·
              exact c_21 n t22r t16l
      ·
        rcases Nat.lt_or_ge n 1301 with t23l | t23r
        ·
          rcases Nat.lt_or_ge n 1201 with t24l | t24r
          ·
            rcases Nat.lt_or_ge n 1151 with t25l | t25r
            ·
              exact c_22 n t16r t25l
            ·
              exact c_23 n t25r t24l
          ·
            rcases Nat.lt_or_ge n 1251 with t26l | t26r
            ·
              exact c_24 n t24r t26l
            ·
              exact c_25 n t26r t23l
        ·
          rcases Nat.lt_or_ge n 1401 with t27l | t27r
          ·
            rcases Nat.lt_or_ge n 1351 with t28l | t28r
            ·
              exact c_26 n t23r t28l
            ·
              exact c_27 n t28r t27l
          ·
            rcases Nat.lt_or_ge n 1451 with t29l | t29r
            ·
              exact c_28 n t27r t29l
            ·
              exact c_29 n t29r t0l
  ·
    rcases Nat.lt_or_ge n 2251 with t30l | t30r
    ·
      rcases Nat.lt_or_ge n 1851 with t31l | t31r
      ·
        rcases Nat.lt_or_ge n 1651 with t32l | t32r
        ·
          rcases Nat.lt_or_ge n 1551 with t33l | t33r
          ·
            exact c_30 n t0r t33l
          ·
            rcases Nat.lt_or_ge n 1601 with t34l | t34r
            ·
              exact c_31 n t33r t34l
            ·
              exact c_32 n t34r t32l
        ·
          rcases Nat.lt_or_ge n 1751 with t35l | t35r
          ·
            rcases Nat.lt_or_ge n 1701 with t36l | t36r
            ·
              exact c_33 n t32r t36l
            ·
              exact c_34 n t36r t35l
          ·
            rcases Nat.lt_or_ge n 1801 with t37l | t37r
            ·
              exact c_35 n t35r t37l
            ·
              exact c_36 n t37r t31l
      ·
        rcases Nat.lt_or_ge n 2051 with t38l | t38r
        ·
          rcases Nat.lt_or_ge n 1951 with t39l | t39r
          ·
            rcases Nat.lt_or_ge n 1901 with t40l | t40r
            ·
              exact c_37 n t31r t40l
            ·
              exact c_38 n t40r t39l
          ·
            rcases Nat.lt_or_ge n 2001 with t41l | t41r
            ·
              exact c_39 n t39r t41l
            ·
              exact c_40 n t41r t38l
        ·
          rcases Nat.lt_or_ge n 2151 with t42l | t42r
          ·
            rcases Nat.lt_or_ge n 2101 with t43l | t43r
            ·
              exact c_41 n t38r t43l
            ·
              exact c_42 n t43r t42l
          ·
            rcases Nat.lt_or_ge n 2201 with t44l | t44r
            ·
              exact c_43 n t42r t44l
            ·
              exact c_44 n t44r t30l
    ·
      rcases Nat.lt_or_ge n 2601 with t45l | t45r
      ·
        rcases Nat.lt_or_ge n 2401 with t46l | t46r
        ·
          rcases Nat.lt_or_ge n 2301 with t47l | t47r
          ·
            exact c_45 n t30r t47l
          ·
            rcases Nat.lt_or_ge n 2351 with t48l | t48r
            ·
              exact c_46 n t47r t48l
            ·
              exact c_47 n t48r t46l
        ·
          rcases Nat.lt_or_ge n 2501 with t49l | t49r
          ·
            rcases Nat.lt_or_ge n 2451 with t50l | t50r
            ·
              exact c_48 n t46r t50l
            ·
              exact c_49 n t50r t49l
          ·
            rcases Nat.lt_or_ge n 2551 with t51l | t51r
            ·
              exact c_50 n t49r t51l
            ·
              exact c_51 n t51r t45l
      ·
        rcases Nat.lt_or_ge n 2801 with t52l | t52r
        ·
          rcases Nat.lt_or_ge n 2701 with t53l | t53r
          ·
            rcases Nat.lt_or_ge n 2651 with t54l | t54r
            ·
              exact c_52 n t45r t54l
            ·
              exact c_53 n t54r t53l
          ·
            rcases Nat.lt_or_ge n 2751 with t55l | t55r
            ·
              exact c_54 n t53r t55l
            ·
              exact c_55 n t55r t52l
        ·
          rcases Nat.lt_or_ge n 2901 with t56l | t56r
          ·
            rcases Nat.lt_or_ge n 2851 with t57l | t57r
            ·
              exact c_56 n t52r t57l
            ·
              exact c_57 n t57r t56l
          ·
            rcases Nat.lt_or_ge n 2951 with t58l | t58r
            ·
              exact c_58 n t56r t58l
            ·
              exact c_59 n t58r hlt
