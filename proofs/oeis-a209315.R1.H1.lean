import OMAReductions.R_oeis_a209315_R1

-- Step oeis-a209315.R1.H1: hypothesis H1 of reduction oeis-a209315.R1
-- Credit: @brennanmceachran
-- H1 := ∀ n : ℕ, 8 < n → n ≤ 3000 → 0 < a n



-- The finite range of Zhi-Wei Sun's practical-number conjecture.
-- @JeremyDevs formalized it; @goldjoshua81-dev supplied the reduction and finite computation.
namespace OMA.S_oeis_a209315


private def coverTest : List ℕ → Bool
  | [] => true
  | d :: ds => decide (d ≤ ds.sum + 1) && coverTest ds

private theorem covers_subsums (ds : List ℕ) (unique : ds.Nodup) (hc : coverTest ds = true) :
    ∀ k : ℕ, k ≤ ds.sum → ∃ s : Finset ℕ, s ⊆ ds.toFinset ∧ ∑ d ∈ s, d = k := by
  induction ds with
  | nil =>
    intro k hk
    have hk' : k = 0 := by simpa using hk
    subst k
    exact ⟨∅, by simp, by simp⟩
  | cons d ds ih =>
    have htest : d ≤ ds.sum + 1 ∧ coverTest ds = true := by simpa [coverTest] using hc
    have hnd := List.nodup_cons.mp unique
    intro k hk
    by_cases small : k ≤ ds.sum
    · obtain ⟨s, hs, hsum⟩ := ih hnd.2 htest.2 k small
      exact ⟨s, Finset.Subset.trans hs (by simp), hsum⟩
    · have hk' : k ≤ d + ds.sum := by simpa using hk
      have hd : d ≤ k := by omega
      obtain ⟨s, hs, hsum⟩ := ih hnd.2 htest.2 (k-d) (by omega)
      have hnot : d ∉ s := fun h => hnd.1 (List.mem_toFinset.mp (hs h))
      refine ⟨insert d s, ?_, ?_⟩
      · simpa using Finset.insert_subset_insert d hs
      · rw [Finset.sum_insert hnot, hsum]
        omega

private theorem practical_from_list (m : ℕ) (ds : List ℕ)
    (hm : 0 < m) (unique : ds.Nodup) (hc : coverTest ds = true)
    (eq : ds.toFinset = m.divisors) :
    0 < m ∧ ∀ k : ℕ, k ≤ ∑ d ∈ m.divisors, d → ∃ s : Finset ℕ, s ⊆ m.divisors ∧ ∑ d ∈ s, d = k := by
  refine ⟨hm, ?_⟩
  rw [← eq]
  intro k hk
  apply covers_subsums ds unique hc k
  simpa [List.sum_toFinset _ unique] using hk


private theorem from_witness {n p q : ℕ} (he : p+q+1 = 2*n) (hq : Practical q)
    (hp : p.Prime) (hd : (q-p).Prime) : 0 < a n := by
  classical
  have hf : {t : ℕ × ℕ | P n t.1 t.2}.Finite := by
    apply ((Set.finite_Iic (2*n)).prod (Set.finite_Iic (2*n))).subset
    intro t ht
    obtain ⟨i,j⟩ := t
    have hij : i+j+1=2*n := ht.1
    exact ⟨by change i ≤ 2*n; omega, by change j ≤ 2*n; omega⟩
  exact (Set.ncard_pos hf).mpr ⟨(p,q),he,hq,hp,hd⟩

set_option maxRecDepth 16384 in
private theorem practical_2730 : Practical 2730 :=
  practical_from_list 2730 [2730, 1365, 910, 546, 455, 390, 273, 210, 195, 182, 130, 105, 91, 78, 70, 65, 42, 39, 35, 30, 26, 21, 15, 14, 13, 10, 7, 6, 5, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_2940 : Practical 2940 :=
  practical_from_list 2940 [2940, 1470, 980, 735, 588, 490, 420, 294, 245, 210, 196, 147, 140, 105, 98, 84, 70, 60, 49, 42, 35, 30, 28, 21, 20, 15, 14, 12, 10, 7, 6, 5, 4, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_2970 : Practical 2970 :=
  practical_from_list 2970 [2970, 1485, 990, 594, 495, 330, 297, 270, 198, 165, 135, 110, 99, 90, 66, 55, 54, 45, 33, 30, 27, 22, 18, 15, 11, 10, 9, 6, 5, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_1260 : Practical 1260 :=
  practical_from_list 1260 [1260, 630, 420, 315, 252, 210, 180, 140, 126, 105, 90, 84, 70, 63, 60, 45, 42, 36, 35, 30, 28, 21, 20, 18, 15, 14, 12, 10, 9, 7, 6, 5, 4, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_2860 : Practical 2860 :=
  practical_from_list 2860 [2860, 1430, 715, 572, 286, 260, 220, 143, 130, 110, 65, 55, 52, 44, 26, 22, 20, 13, 11, 10, 5, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_3066 : Practical 3066 :=
  practical_from_list 3066 [3066, 1533, 1022, 511, 438, 219, 146, 73, 42, 21, 14, 7, 6, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_1470 : Practical 1470 :=
  practical_from_list 1470 [1470, 735, 490, 294, 245, 210, 147, 105, 98, 70, 49, 42, 35, 30, 21, 15, 14, 10, 7, 6, 5, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_2380 : Practical 2380 :=
  practical_from_list 2380 [2380, 1190, 595, 476, 340, 238, 170, 140, 119, 85, 70, 68, 35, 34, 28, 20, 17, 14, 10, 7, 5, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_2574 : Practical 2574 :=
  practical_from_list 2574 [2574, 1287, 858, 429, 286, 234, 198, 143, 117, 99, 78, 66, 39, 33, 26, 22, 18, 13, 11, 9, 6, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_630 : Practical 630 :=
  practical_from_list 630 [630, 315, 210, 126, 105, 90, 70, 63, 45, 42, 35, 30, 21, 18, 15, 14, 10, 9, 7, 6, 5, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_2992 : Practical 2992 :=
  practical_from_list 2992 [2992, 1496, 748, 374, 272, 187, 176, 136, 88, 68, 44, 34, 22, 17, 16, 11, 8, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_1518 : Practical 1518 :=
  practical_from_list 1518 [1518, 759, 506, 253, 138, 69, 66, 46, 33, 23, 22, 11, 6, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_1540 : Practical 1540 :=
  practical_from_list 1540 [1540, 770, 385, 308, 220, 154, 140, 110, 77, 70, 55, 44, 35, 28, 22, 20, 14, 11, 10, 7, 5, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_3234 : Practical 3234 :=
  practical_from_list 3234 [3234, 1617, 1078, 539, 462, 294, 231, 154, 147, 98, 77, 66, 49, 42, 33, 22, 21, 14, 11, 7, 6, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_2968 : Practical 2968 :=
  practical_from_list 2968 [2968, 1484, 742, 424, 371, 212, 106, 56, 53, 28, 14, 8, 7, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_1332 : Practical 1332 :=
  practical_from_list 1332 [1332, 666, 444, 333, 222, 148, 111, 74, 37, 36, 18, 12, 9, 6, 4, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_2886 : Practical 2886 :=
  practical_from_list 2886 [2886, 1443, 962, 481, 222, 111, 78, 74, 39, 37, 26, 13, 6, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_660 : Practical 660 :=
  practical_from_list 660 [660, 330, 220, 165, 132, 110, 66, 60, 55, 44, 33, 30, 22, 20, 15, 12, 11, 10, 6, 5, 4, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_700 : Practical 700 :=
  practical_from_list 700 [700, 350, 175, 140, 100, 70, 50, 35, 28, 25, 20, 14, 10, 7, 5, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_3040 : Practical 3040 :=
  practical_from_list 3040 [3040, 1520, 760, 608, 380, 304, 190, 160, 152, 95, 80, 76, 40, 38, 32, 20, 19, 16, 10, 8, 5, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_330 : Practical 330 :=
  practical_from_list 330 [330, 165, 110, 66, 55, 33, 30, 22, 15, 11, 10, 6, 5, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_1456 : Practical 1456 :=
  practical_from_list 1456 [1456, 728, 364, 208, 182, 112, 104, 91, 56, 52, 28, 26, 16, 14, 13, 8, 7, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_3120 : Practical 3120 :=
  practical_from_list 3120 [3120, 1560, 1040, 780, 624, 520, 390, 312, 260, 240, 208, 195, 156, 130, 120, 104, 80, 78, 65, 60, 52, 48, 40, 39, 30, 26, 24, 20, 16, 15, 13, 12, 10, 8, 6, 5, 4, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_1632 : Practical 1632 :=
  practical_from_list 1632 [1632, 816, 544, 408, 272, 204, 136, 102, 96, 68, 51, 48, 34, 32, 24, 17, 16, 12, 8, 6, 4, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_768 : Practical 768 :=
  practical_from_list 768 [768, 384, 256, 192, 128, 96, 64, 48, 32, 24, 16, 12, 8, 6, 4, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_1204 : Practical 1204 :=
  practical_from_list 1204 [1204, 602, 301, 172, 86, 43, 28, 14, 7, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_3388 : Practical 3388 :=
  practical_from_list 3388 [3388, 1694, 847, 484, 308, 242, 154, 121, 77, 44, 28, 22, 14, 11, 7, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_2982 : Practical 2982 :=
  practical_from_list 2982 [2982, 1491, 994, 497, 426, 213, 142, 71, 42, 21, 14, 7, 6, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_210 : Practical 210 :=
  practical_from_list 210 [210, 105, 70, 42, 35, 30, 21, 15, 14, 10, 7, 6, 5, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_1770 : Practical 1770 :=
  practical_from_list 1770 [1770, 885, 590, 354, 295, 177, 118, 59, 30, 15, 10, 6, 5, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_378 : Practical 378 :=
  practical_from_list 378 [378, 189, 126, 63, 54, 42, 27, 21, 18, 14, 9, 7, 6, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_1360 : Practical 1360 :=
  practical_from_list 1360 [1360, 680, 340, 272, 170, 136, 85, 80, 68, 40, 34, 20, 17, 16, 10, 8, 5, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_280 : Practical 280 :=
  practical_from_list 280 [280, 140, 70, 56, 40, 35, 28, 20, 14, 10, 8, 7, 5, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_3400 : Practical 3400 :=
  practical_from_list 3400 [3400, 1700, 850, 680, 425, 340, 200, 170, 136, 100, 85, 68, 50, 40, 34, 25, 20, 17, 10, 8, 5, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_616 : Practical 616 :=
  practical_from_list 616 [616, 308, 154, 88, 77, 56, 44, 28, 22, 14, 11, 8, 7, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_1056 : Practical 1056 :=
  practical_from_list 1056 [1056, 528, 352, 264, 176, 132, 96, 88, 66, 48, 44, 33, 32, 24, 22, 16, 12, 11, 8, 6, 4, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_744 : Practical 744 :=
  practical_from_list 744 [744, 372, 248, 186, 124, 93, 62, 31, 24, 12, 8, 6, 4, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_2220 : Practical 2220 :=
  practical_from_list 2220 [2220, 1110, 740, 555, 444, 370, 222, 185, 148, 111, 74, 60, 37, 30, 20, 15, 12, 10, 6, 5, 4, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_2392 : Practical 2392 :=
  practical_from_list 2392 [2392, 1196, 598, 299, 184, 104, 92, 52, 46, 26, 23, 13, 8, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_120 : Practical 120 :=
  practical_from_list 120 [120, 60, 40, 30, 24, 20, 15, 12, 10, 8, 6, 5, 4, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_1496 : Practical 1496 :=
  practical_from_list 1496 [1496, 748, 374, 187, 136, 88, 68, 44, 34, 22, 17, 11, 8, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_2400 : Practical 2400 :=
  practical_from_list 2400 [2400, 1200, 800, 600, 480, 400, 300, 240, 200, 160, 150, 120, 100, 96, 80, 75, 60, 50, 48, 40, 32, 30, 25, 24, 20, 16, 15, 12, 10, 8, 6, 5, 4, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_520 : Practical 520 :=
  practical_from_list 520 [520, 260, 130, 104, 65, 52, 40, 26, 20, 13, 10, 8, 5, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_3552 : Practical 3552 :=
  practical_from_list 3552 [3552, 1776, 1184, 888, 592, 444, 296, 222, 148, 111, 96, 74, 48, 37, 32, 24, 16, 12, 8, 6, 4, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_324 : Practical 324 :=
  practical_from_list 324 [324, 162, 108, 81, 54, 36, 27, 18, 12, 9, 6, 4, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_3380 : Practical 3380 :=
  practical_from_list 3380 [3380, 1690, 845, 676, 338, 260, 169, 130, 65, 52, 26, 20, 13, 10, 5, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_880 : Practical 880 :=
  practical_from_list 880 [880, 440, 220, 176, 110, 88, 80, 55, 44, 40, 22, 20, 16, 11, 10, 8, 5, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_304 : Practical 304 :=
  practical_from_list 304 [304, 152, 76, 38, 19, 16, 8, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_1638 : Practical 1638 :=
  practical_from_list 1638 [1638, 819, 546, 273, 234, 182, 126, 117, 91, 78, 63, 42, 39, 26, 21, 18, 14, 13, 9, 7, 6, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_3186 : Practical 3186 :=
  practical_from_list 3186 [3186, 1593, 1062, 531, 354, 177, 118, 59, 54, 27, 18, 9, 6, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_3608 : Practical 3608 :=
  practical_from_list 3608 [3608, 1804, 902, 451, 328, 164, 88, 82, 44, 41, 22, 11, 8, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_112 : Practical 112 :=
  practical_from_list 112 [112, 56, 28, 16, 14, 8, 7, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_60 : Practical 60 :=
  practical_from_list 60 [60, 30, 20, 15, 12, 10, 6, 5, 4, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_594 : Practical 594 :=
  practical_from_list 594 [594, 297, 198, 99, 66, 54, 33, 27, 22, 18, 11, 9, 6, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_1904 : Practical 1904 :=
  practical_from_list 1904 [1904, 952, 476, 272, 238, 136, 119, 112, 68, 56, 34, 28, 17, 16, 14, 8, 7, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_168 : Practical 168 :=
  practical_from_list 168 [168, 84, 56, 42, 28, 24, 21, 14, 12, 8, 7, 6, 4, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_306 : Practical 306 :=
  practical_from_list 306 [306, 153, 102, 51, 34, 18, 17, 9, 6, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_532 : Practical 532 :=
  practical_from_list 532 [532, 266, 133, 76, 38, 28, 19, 14, 7, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_832 : Practical 832 :=
  practical_from_list 832 [832, 416, 208, 104, 64, 52, 32, 26, 16, 13, 8, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_840 : Practical 840 :=
  practical_from_list 840 [840, 420, 280, 210, 168, 140, 120, 105, 84, 70, 60, 56, 42, 40, 35, 30, 28, 24, 21, 20, 15, 14, 12, 10, 8, 7, 6, 5, 4, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_256 : Practical 256 :=
  practical_from_list 256 [256, 128, 64, 32, 16, 8, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_1344 : Practical 1344 :=
  practical_from_list 1344 [1344, 672, 448, 336, 224, 192, 168, 112, 96, 84, 64, 56, 48, 42, 32, 28, 24, 21, 16, 14, 12, 8, 7, 6, 4, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_3024 : Practical 3024 :=
  practical_from_list 3024 [3024, 1512, 1008, 756, 504, 432, 378, 336, 252, 216, 189, 168, 144, 126, 112, 108, 84, 72, 63, 56, 54, 48, 42, 36, 28, 27, 24, 21, 18, 16, 14, 12, 9, 8, 7, 6, 4, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_3392 : Practical 3392 :=
  practical_from_list 3392 [3392, 1696, 848, 424, 212, 106, 64, 53, 32, 16, 8, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_96 : Practical 96 :=
  practical_from_list 96 [96, 48, 32, 24, 16, 12, 8, 6, 4, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_1600 : Practical 1600 :=
  practical_from_list 1600 [1600, 800, 400, 320, 200, 160, 100, 80, 64, 50, 40, 32, 25, 20, 16, 10, 8, 5, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_36 : Practical 36 :=
  practical_from_list 36 [36, 18, 12, 9, 6, 4, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_4428 : Practical 4428 :=
  practical_from_list 4428 [4428, 2214, 1476, 1107, 738, 492, 369, 246, 164, 123, 108, 82, 54, 41, 36, 27, 18, 12, 9, 6, 4, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_4592 : Practical 4592 :=
  practical_from_list 4592 [4592, 2296, 1148, 656, 574, 328, 287, 164, 112, 82, 56, 41, 28, 16, 14, 8, 7, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_64 : Practical 64 :=
  practical_from_list 64 [64, 32, 16, 8, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_140 : Practical 140 :=
  practical_from_list 140 [140, 70, 35, 28, 20, 14, 10, 7, 5, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_204 : Practical 204 :=
  practical_from_list 204 [204, 102, 68, 51, 34, 17, 12, 6, 4, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_680 : Practical 680 :=
  practical_from_list 680 [680, 340, 170, 136, 85, 68, 40, 34, 20, 17, 10, 8, 5, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_1188 : Practical 1188 :=
  practical_from_list 1188 [1188, 594, 396, 297, 198, 132, 108, 99, 66, 54, 44, 36, 33, 27, 22, 18, 12, 11, 9, 6, 4, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_928 : Practical 928 :=
  practical_from_list 928 [928, 464, 232, 116, 58, 32, 29, 16, 8, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_3168 : Practical 3168 :=
  practical_from_list 3168 [3168, 1584, 1056, 792, 528, 396, 352, 288, 264, 198, 176, 144, 132, 99, 96, 88, 72, 66, 48, 44, 36, 33, 32, 24, 22, 18, 16, 12, 11, 9, 8, 6, 4, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_4732 : Practical 4732 :=
  practical_from_list 4732 [4732, 2366, 1183, 676, 364, 338, 182, 169, 91, 52, 28, 26, 14, 13, 7, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_16 : Practical 16 :=
  practical_from_list 16 [16, 8, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_28 : Practical 28 :=
  practical_from_list 28 [28, 14, 7, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_54 : Practical 54 :=
  practical_from_list 54 [54, 27, 18, 9, 6, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_88 : Practical 88 :=
  practical_from_list 88 [88, 44, 22, 11, 8, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_1230 : Practical 1230 :=
  practical_from_list 1230 [1230, 615, 410, 246, 205, 123, 82, 41, 30, 15, 10, 6, 5, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_1700 : Practical 1700 :=
  practical_from_list 1700 [1700, 850, 425, 340, 170, 100, 85, 68, 50, 34, 25, 20, 17, 10, 5, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_3450 : Practical 3450 :=
  practical_from_list 3450 [3450, 1725, 1150, 690, 575, 345, 230, 150, 138, 115, 75, 69, 50, 46, 30, 25, 23, 15, 10, 6, 5, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_18 : Practical 18 :=
  practical_from_list 18 [18, 9, 6, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_150 : Practical 150 :=
  practical_from_list 150 [150, 75, 50, 30, 25, 15, 10, 6, 5, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_360 : Practical 360 :=
  practical_from_list 360 [360, 180, 120, 90, 72, 60, 45, 40, 36, 30, 24, 20, 18, 15, 12, 10, 9, 8, 6, 5, 4, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_368 : Practical 368 :=
  practical_from_list 368 [368, 184, 92, 46, 23, 16, 8, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_456 : Practical 456 :=
  practical_from_list 456 [456, 228, 152, 114, 76, 57, 38, 24, 19, 12, 8, 6, 4, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_704 : Practical 704 :=
  practical_from_list 704 [704, 352, 176, 88, 64, 44, 32, 22, 16, 11, 8, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_1482 : Practical 1482 :=
  practical_from_list 1482 [1482, 741, 494, 247, 114, 78, 57, 39, 38, 26, 19, 13, 6, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_3180 : Practical 3180 :=
  practical_from_list 3180 [3180, 1590, 1060, 795, 636, 530, 318, 265, 212, 159, 106, 60, 53, 30, 20, 15, 12, 10, 6, 5, 4, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_24 : Practical 24 :=
  practical_from_list 24 [24, 12, 8, 6, 4, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_40 : Practical 40 :=
  practical_from_list 40 [40, 20, 10, 8, 5, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_84 : Practical 84 :=
  practical_from_list 84 [84, 42, 28, 21, 14, 12, 7, 6, 4, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_128 : Practical 128 :=
  practical_from_list 128 [128, 64, 32, 16, 8, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_522 : Practical 522 :=
  practical_from_list 522 [522, 261, 174, 87, 58, 29, 18, 9, 6, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_620 : Practical 620 :=
  practical_from_list 620 [620, 310, 155, 124, 62, 31, 20, 10, 5, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_1840 : Practical 1840 :=
  practical_from_list 1840 [1840, 920, 460, 368, 230, 184, 115, 92, 80, 46, 40, 23, 20, 16, 10, 8, 5, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_2752 : Practical 2752 :=
  practical_from_list 2752 [2752, 1376, 688, 344, 172, 86, 64, 43, 32, 16, 8, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_2816 : Practical 2816 :=
  practical_from_list 2816 [2816, 1408, 704, 352, 256, 176, 128, 88, 64, 44, 32, 22, 16, 11, 8, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_12 : Practical 12 :=
  practical_from_list 12 [12, 6, 4, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_30 : Practical 30 :=
  practical_from_list 30 [30, 15, 10, 6, 5, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_56 : Practical 56 :=
  practical_from_list 56 [56, 28, 14, 8, 7, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_160 : Practical 160 :=
  practical_from_list 160 [160, 80, 40, 32, 20, 16, 10, 8, 5, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_176 : Practical 176 :=
  practical_from_list 176 [176, 88, 44, 22, 16, 11, 8, 4, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_696 : Practical 696 :=
  practical_from_list 696 [696, 348, 232, 174, 116, 87, 58, 29, 24, 12, 8, 6, 4, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 16384 in
private theorem practical_2754 : Practical 2754 :=
  practical_from_list 2754 [2754, 1377, 918, 459, 306, 162, 153, 102, 81, 54, 51, 34, 27, 18, 17, 9, 6, 3, 2, 1] (by decide) (by decide) (by decide) (by decide +kernel)

private theorem pr_3 : Nat.Prime 3 := by norm_num

private theorem pr_5 : Nat.Prime 5 := by norm_num

private theorem pr_7 : Nat.Prime 7 := by norm_num

private theorem pr_11 : Nat.Prime 11 := by norm_num

private theorem pr_13 : Nat.Prime 13 := by norm_num

private theorem pr_17 : Nat.Prime 17 := by norm_num

private theorem pr_19 : Nat.Prime 19 := by norm_num

private theorem pr_23 : Nat.Prime 23 := by norm_num

private theorem pr_29 : Nat.Prime 29 := by norm_num

private theorem pr_31 : Nat.Prime 31 := by norm_num

private theorem pr_37 : Nat.Prime 37 := by norm_num

private theorem pr_41 : Nat.Prime 41 := by norm_num

private theorem pr_43 : Nat.Prime 43 := by norm_num

private theorem pr_47 : Nat.Prime 47 := by norm_num

private theorem pr_53 : Nat.Prime 53 := by norm_num

private theorem pr_59 : Nat.Prime 59 := by norm_num

private theorem pr_61 : Nat.Prime 61 := by norm_num

private theorem pr_67 : Nat.Prime 67 := by norm_num

private theorem pr_71 : Nat.Prime 71 := by norm_num

private theorem pr_73 : Nat.Prime 73 := by norm_num

private theorem pr_79 : Nat.Prime 79 := by norm_num

private theorem pr_83 : Nat.Prime 83 := by norm_num

private theorem pr_89 : Nat.Prime 89 := by norm_num

private theorem pr_97 : Nat.Prime 97 := by norm_num

private theorem pr_101 : Nat.Prime 101 := by norm_num

private theorem pr_103 : Nat.Prime 103 := by norm_num

private theorem pr_107 : Nat.Prime 107 := by norm_num

private theorem pr_109 : Nat.Prime 109 := by norm_num

private theorem pr_113 : Nat.Prime 113 := by norm_num

private theorem pr_127 : Nat.Prime 127 := by norm_num

private theorem pr_131 : Nat.Prime 131 := by norm_num

private theorem pr_137 : Nat.Prime 137 := by norm_num

private theorem pr_139 : Nat.Prime 139 := by norm_num

private theorem pr_149 : Nat.Prime 149 := by norm_num

private theorem pr_151 : Nat.Prime 151 := by norm_num

private theorem pr_157 : Nat.Prime 157 := by norm_num

private theorem pr_163 : Nat.Prime 163 := by norm_num

private theorem pr_167 : Nat.Prime 167 := by norm_num

private theorem pr_173 : Nat.Prime 173 := by norm_num

private theorem pr_179 : Nat.Prime 179 := by norm_num

private theorem pr_181 : Nat.Prime 181 := by norm_num

private theorem pr_191 : Nat.Prime 191 := by norm_num

private theorem pr_193 : Nat.Prime 193 := by norm_num

private theorem pr_197 : Nat.Prime 197 := by norm_num

private theorem pr_199 : Nat.Prime 199 := by norm_num

private theorem pr_211 : Nat.Prime 211 := by norm_num

private theorem pr_223 : Nat.Prime 223 := by norm_num

private theorem pr_227 : Nat.Prime 227 := by norm_num

private theorem pr_229 : Nat.Prime 229 := by norm_num

private theorem pr_233 : Nat.Prime 233 := by norm_num

private theorem pr_239 : Nat.Prime 239 := by norm_num

private theorem pr_241 : Nat.Prime 241 := by norm_num

private theorem pr_251 : Nat.Prime 251 := by norm_num

private theorem pr_257 : Nat.Prime 257 := by norm_num

private theorem pr_263 : Nat.Prime 263 := by norm_num

private theorem pr_269 : Nat.Prime 269 := by norm_num

private theorem pr_271 : Nat.Prime 271 := by norm_num

private theorem pr_277 : Nat.Prime 277 := by norm_num

private theorem pr_281 : Nat.Prime 281 := by norm_num

private theorem pr_283 : Nat.Prime 283 := by norm_num

private theorem pr_293 : Nat.Prime 293 := by norm_num

private theorem pr_307 : Nat.Prime 307 := by norm_num

private theorem pr_311 : Nat.Prime 311 := by norm_num

private theorem pr_313 : Nat.Prime 313 := by norm_num

private theorem pr_317 : Nat.Prime 317 := by norm_num

private theorem pr_331 : Nat.Prime 331 := by norm_num

private theorem pr_337 : Nat.Prime 337 := by norm_num

private theorem pr_347 : Nat.Prime 347 := by norm_num

private theorem pr_349 : Nat.Prime 349 := by norm_num

private theorem pr_353 : Nat.Prime 353 := by norm_num

private theorem pr_359 : Nat.Prime 359 := by norm_num

private theorem pr_367 : Nat.Prime 367 := by norm_num

private theorem pr_373 : Nat.Prime 373 := by norm_num

private theorem pr_379 : Nat.Prime 379 := by norm_num

private theorem pr_383 : Nat.Prime 383 := by norm_num

private theorem pr_389 : Nat.Prime 389 := by norm_num

private theorem pr_397 : Nat.Prime 397 := by norm_num

private theorem pr_401 : Nat.Prime 401 := by norm_num

private theorem pr_409 : Nat.Prime 409 := by norm_num

private theorem pr_419 : Nat.Prime 419 := by norm_num

private theorem pr_421 : Nat.Prime 421 := by norm_num

private theorem pr_431 : Nat.Prime 431 := by norm_num

private theorem pr_433 : Nat.Prime 433 := by norm_num

private theorem pr_439 : Nat.Prime 439 := by norm_num

private theorem pr_443 : Nat.Prime 443 := by norm_num

private theorem pr_449 : Nat.Prime 449 := by norm_num

private theorem pr_457 : Nat.Prime 457 := by norm_num

private theorem pr_461 : Nat.Prime 461 := by norm_num

private theorem pr_463 : Nat.Prime 463 := by norm_num

private theorem pr_467 : Nat.Prime 467 := by norm_num

private theorem pr_479 : Nat.Prime 479 := by norm_num

private theorem pr_487 : Nat.Prime 487 := by norm_num

private theorem pr_491 : Nat.Prime 491 := by norm_num

private theorem pr_499 : Nat.Prime 499 := by norm_num

private theorem pr_503 : Nat.Prime 503 := by norm_num

private theorem pr_509 : Nat.Prime 509 := by norm_num

private theorem pr_521 : Nat.Prime 521 := by norm_num

private theorem pr_523 : Nat.Prime 523 := by norm_num

private theorem pr_541 : Nat.Prime 541 := by norm_num

private theorem pr_547 : Nat.Prime 547 := by norm_num

private theorem pr_557 : Nat.Prime 557 := by norm_num

private theorem pr_563 : Nat.Prime 563 := by norm_num

private theorem pr_569 : Nat.Prime 569 := by norm_num

private theorem pr_571 : Nat.Prime 571 := by norm_num

private theorem pr_577 : Nat.Prime 577 := by norm_num

private theorem pr_587 : Nat.Prime 587 := by norm_num

private theorem pr_593 : Nat.Prime 593 := by norm_num

private theorem pr_599 : Nat.Prime 599 := by norm_num

private theorem pr_601 : Nat.Prime 601 := by norm_num

private theorem pr_607 : Nat.Prime 607 := by norm_num

private theorem pr_613 : Nat.Prime 613 := by norm_num

private theorem pr_617 : Nat.Prime 617 := by norm_num

private theorem pr_619 : Nat.Prime 619 := by norm_num

private theorem pr_631 : Nat.Prime 631 := by norm_num

private theorem pr_641 : Nat.Prime 641 := by norm_num

private theorem pr_643 : Nat.Prime 643 := by norm_num

private theorem pr_647 : Nat.Prime 647 := by norm_num

private theorem pr_653 : Nat.Prime 653 := by norm_num

private theorem pr_659 : Nat.Prime 659 := by norm_num

private theorem pr_661 : Nat.Prime 661 := by norm_num

private theorem pr_673 : Nat.Prime 673 := by norm_num

private theorem pr_677 : Nat.Prime 677 := by norm_num

private theorem pr_683 : Nat.Prime 683 := by norm_num

private theorem pr_691 : Nat.Prime 691 := by norm_num

private theorem pr_701 : Nat.Prime 701 := by norm_num

private theorem pr_709 : Nat.Prime 709 := by norm_num

private theorem pr_719 : Nat.Prime 719 := by norm_num

private theorem pr_727 : Nat.Prime 727 := by norm_num

private theorem pr_733 : Nat.Prime 733 := by norm_num

private theorem pr_739 : Nat.Prime 739 := by norm_num

private theorem pr_743 : Nat.Prime 743 := by norm_num

private theorem pr_751 : Nat.Prime 751 := by norm_num

private theorem pr_757 : Nat.Prime 757 := by norm_num

private theorem pr_761 : Nat.Prime 761 := by norm_num

private theorem pr_769 : Nat.Prime 769 := by norm_num

private theorem pr_773 : Nat.Prime 773 := by norm_num

private theorem pr_787 : Nat.Prime 787 := by norm_num

private theorem pr_797 : Nat.Prime 797 := by norm_num

private theorem pr_809 : Nat.Prime 809 := by norm_num

private theorem pr_811 : Nat.Prime 811 := by norm_num

private theorem pr_821 : Nat.Prime 821 := by norm_num

private theorem pr_823 : Nat.Prime 823 := by norm_num

private theorem pr_827 : Nat.Prime 827 := by norm_num

private theorem pr_829 : Nat.Prime 829 := by norm_num

private theorem pr_839 : Nat.Prime 839 := by norm_num

private theorem pr_853 : Nat.Prime 853 := by norm_num

private theorem pr_857 : Nat.Prime 857 := by norm_num

private theorem pr_859 : Nat.Prime 859 := by norm_num

private theorem pr_863 : Nat.Prime 863 := by norm_num

private theorem pr_877 : Nat.Prime 877 := by norm_num

private theorem pr_881 : Nat.Prime 881 := by norm_num

private theorem pr_883 : Nat.Prime 883 := by norm_num

private theorem pr_887 : Nat.Prime 887 := by norm_num

private theorem pr_907 : Nat.Prime 907 := by norm_num

private theorem pr_911 : Nat.Prime 911 := by norm_num

private theorem pr_919 : Nat.Prime 919 := by norm_num

private theorem pr_929 : Nat.Prime 929 := by norm_num

private theorem pr_937 : Nat.Prime 937 := by norm_num

private theorem pr_941 : Nat.Prime 941 := by norm_num

private theorem pr_947 : Nat.Prime 947 := by norm_num

private theorem pr_953 : Nat.Prime 953 := by norm_num

private theorem pr_967 : Nat.Prime 967 := by norm_num

private theorem pr_971 : Nat.Prime 971 := by norm_num

private theorem pr_977 : Nat.Prime 977 := by norm_num

private theorem pr_983 : Nat.Prime 983 := by norm_num

private theorem pr_991 : Nat.Prime 991 := by norm_num

private theorem pr_997 : Nat.Prime 997 := by norm_num

private theorem pr_1009 : Nat.Prime 1009 := by norm_num

private theorem pr_1013 : Nat.Prime 1013 := by norm_num

private theorem pr_1019 : Nat.Prime 1019 := by norm_num

private theorem pr_1021 : Nat.Prime 1021 := by norm_num

private theorem pr_1031 : Nat.Prime 1031 := by norm_num

private theorem pr_1033 : Nat.Prime 1033 := by norm_num

private theorem pr_1039 : Nat.Prime 1039 := by norm_num

private theorem pr_1049 : Nat.Prime 1049 := by norm_num

private theorem pr_1051 : Nat.Prime 1051 := by norm_num

private theorem pr_1061 : Nat.Prime 1061 := by norm_num

private theorem pr_1063 : Nat.Prime 1063 := by norm_num

private theorem pr_1069 : Nat.Prime 1069 := by norm_num

private theorem pr_1087 : Nat.Prime 1087 := by norm_num

private theorem pr_1091 : Nat.Prime 1091 := by norm_num

private theorem pr_1093 : Nat.Prime 1093 := by norm_num

private theorem pr_1097 : Nat.Prime 1097 := by norm_num

private theorem pr_1103 : Nat.Prime 1103 := by norm_num

private theorem pr_1109 : Nat.Prime 1109 := by norm_num

private theorem pr_1117 : Nat.Prime 1117 := by norm_num

private theorem pr_1123 : Nat.Prime 1123 := by norm_num

private theorem pr_1129 : Nat.Prime 1129 := by norm_num

private theorem pr_1151 : Nat.Prime 1151 := by norm_num

private theorem pr_1153 : Nat.Prime 1153 := by norm_num

private theorem pr_1163 : Nat.Prime 1163 := by norm_num

private theorem pr_1171 : Nat.Prime 1171 := by norm_num

private theorem pr_1181 : Nat.Prime 1181 := by norm_num

private theorem pr_1187 : Nat.Prime 1187 := by norm_num

private theorem pr_1193 : Nat.Prime 1193 := by norm_num

private theorem pr_1201 : Nat.Prime 1201 := by norm_num

private theorem pr_1213 : Nat.Prime 1213 := by norm_num

private theorem pr_1217 : Nat.Prime 1217 := by norm_num

private theorem pr_1223 : Nat.Prime 1223 := by norm_num

private theorem pr_1229 : Nat.Prime 1229 := by norm_num

private theorem pr_1231 : Nat.Prime 1231 := by norm_num

private theorem pr_1237 : Nat.Prime 1237 := by norm_num

private theorem pr_1249 : Nat.Prime 1249 := by norm_num

private theorem pr_1259 : Nat.Prime 1259 := by norm_num

private theorem pr_1277 : Nat.Prime 1277 := by norm_num

private theorem pr_1279 : Nat.Prime 1279 := by norm_num

private theorem pr_1283 : Nat.Prime 1283 := by norm_num

private theorem pr_1289 : Nat.Prime 1289 := by norm_num

private theorem pr_1291 : Nat.Prime 1291 := by norm_num

private theorem pr_1297 : Nat.Prime 1297 := by norm_num

private theorem pr_1301 : Nat.Prime 1301 := by norm_num

private theorem pr_1303 : Nat.Prime 1303 := by norm_num

private theorem pr_1307 : Nat.Prime 1307 := by norm_num

private theorem pr_1319 : Nat.Prime 1319 := by norm_num

private theorem pr_1321 : Nat.Prime 1321 := by norm_num

private theorem pr_1327 : Nat.Prime 1327 := by norm_num

private theorem pr_1361 : Nat.Prime 1361 := by norm_num

private theorem pr_1367 : Nat.Prime 1367 := by norm_num

private theorem pr_1373 : Nat.Prime 1373 := by norm_num

private theorem pr_1381 : Nat.Prime 1381 := by norm_num

private theorem pr_1399 : Nat.Prime 1399 := by norm_num

private theorem pr_1409 : Nat.Prime 1409 := by norm_num

private theorem pr_1423 : Nat.Prime 1423 := by norm_num

private theorem pr_1427 : Nat.Prime 1427 := by norm_num

private theorem pr_1429 : Nat.Prime 1429 := by norm_num

private theorem pr_1433 : Nat.Prime 1433 := by norm_num

private theorem pr_1439 : Nat.Prime 1439 := by norm_num

private theorem pr_1447 : Nat.Prime 1447 := by norm_num

private theorem pr_1451 : Nat.Prime 1451 := by norm_num

private theorem pr_1453 : Nat.Prime 1453 := by norm_num

private theorem pr_1459 : Nat.Prime 1459 := by norm_num

private theorem pr_1471 : Nat.Prime 1471 := by norm_num

private theorem pr_1481 : Nat.Prime 1481 := by norm_num

private theorem pr_1483 : Nat.Prime 1483 := by norm_num

private theorem pr_1487 : Nat.Prime 1487 := by norm_num

private theorem pr_1489 : Nat.Prime 1489 := by norm_num

private theorem pr_1493 : Nat.Prime 1493 := by norm_num

private theorem pr_1499 : Nat.Prime 1499 := by norm_num

private theorem pr_1511 : Nat.Prime 1511 := by norm_num

private theorem pr_1523 : Nat.Prime 1523 := by norm_num

private theorem pr_1531 : Nat.Prime 1531 := by norm_num

private theorem pr_1543 : Nat.Prime 1543 := by norm_num

private theorem pr_1549 : Nat.Prime 1549 := by norm_num

private theorem pr_1553 : Nat.Prime 1553 := by norm_num

private theorem pr_1559 : Nat.Prime 1559 := by norm_num

private theorem pr_1567 : Nat.Prime 1567 := by norm_num

private theorem pr_1571 : Nat.Prime 1571 := by norm_num

private theorem pr_1579 : Nat.Prime 1579 := by norm_num

private theorem pr_1583 : Nat.Prime 1583 := by norm_num

private theorem pr_1597 : Nat.Prime 1597 := by norm_num

private theorem pr_1601 : Nat.Prime 1601 := by norm_num

private theorem pr_1607 : Nat.Prime 1607 := by norm_num

private theorem pr_1609 : Nat.Prime 1609 := by norm_num

private theorem pr_1613 : Nat.Prime 1613 := by norm_num

private theorem pr_1619 : Nat.Prime 1619 := by norm_num

private theorem pr_1621 : Nat.Prime 1621 := by norm_num

private theorem pr_1627 : Nat.Prime 1627 := by norm_num

private theorem pr_1637 : Nat.Prime 1637 := by norm_num

private theorem pr_1657 : Nat.Prime 1657 := by norm_num

private theorem pr_1663 : Nat.Prime 1663 := by norm_num

private theorem pr_1667 : Nat.Prime 1667 := by norm_num

private theorem pr_1669 : Nat.Prime 1669 := by norm_num

private theorem pr_1693 : Nat.Prime 1693 := by norm_num

private theorem pr_1697 : Nat.Prime 1697 := by norm_num

private theorem pr_1699 : Nat.Prime 1699 := by norm_num

private theorem pr_1709 : Nat.Prime 1709 := by norm_num

private theorem pr_1721 : Nat.Prime 1721 := by norm_num

private theorem pr_1723 : Nat.Prime 1723 := by norm_num

private theorem pr_1733 : Nat.Prime 1733 := by norm_num

private theorem pr_1741 : Nat.Prime 1741 := by norm_num

private theorem pr_1747 : Nat.Prime 1747 := by norm_num

private theorem pr_1753 : Nat.Prime 1753 := by norm_num

private theorem pr_1759 : Nat.Prime 1759 := by norm_num

private theorem pr_1777 : Nat.Prime 1777 := by norm_num

private theorem pr_1783 : Nat.Prime 1783 := by norm_num

private theorem pr_1787 : Nat.Prime 1787 := by norm_num

private theorem pr_1789 : Nat.Prime 1789 := by norm_num

private theorem pr_1801 : Nat.Prime 1801 := by norm_num

private theorem pr_1811 : Nat.Prime 1811 := by norm_num

private theorem pr_1823 : Nat.Prime 1823 := by norm_num

private theorem pr_1831 : Nat.Prime 1831 := by norm_num

private theorem pr_1847 : Nat.Prime 1847 := by norm_num

private theorem pr_1861 : Nat.Prime 1861 := by norm_num

private theorem pr_1867 : Nat.Prime 1867 := by norm_num

private theorem pr_1871 : Nat.Prime 1871 := by norm_num

private theorem pr_1873 : Nat.Prime 1873 := by norm_num

private theorem pr_1877 : Nat.Prime 1877 := by norm_num

private theorem pr_1879 : Nat.Prime 1879 := by norm_num

private theorem pr_1889 : Nat.Prime 1889 := by norm_num

private theorem pr_1901 : Nat.Prime 1901 := by norm_num

private theorem pr_1907 : Nat.Prime 1907 := by norm_num

private theorem pr_1913 : Nat.Prime 1913 := by norm_num

private theorem pr_1931 : Nat.Prime 1931 := by norm_num

private theorem pr_1933 : Nat.Prime 1933 := by norm_num

private theorem pr_1949 : Nat.Prime 1949 := by norm_num

private theorem pr_1951 : Nat.Prime 1951 := by norm_num

private theorem pr_1973 : Nat.Prime 1973 := by norm_num

private theorem pr_1979 : Nat.Prime 1979 := by norm_num

private theorem pr_1987 : Nat.Prime 1987 := by norm_num

private theorem pr_1993 : Nat.Prime 1993 := by norm_num

private theorem pr_1997 : Nat.Prime 1997 := by norm_num

private theorem pr_1999 : Nat.Prime 1999 := by norm_num

private theorem pr_2003 : Nat.Prime 2003 := by norm_num

private theorem pr_2011 : Nat.Prime 2011 := by norm_num

private theorem pr_2017 : Nat.Prime 2017 := by norm_num

private theorem pr_2027 : Nat.Prime 2027 := by norm_num

private theorem pr_2029 : Nat.Prime 2029 := by norm_num

private theorem pr_2039 : Nat.Prime 2039 := by norm_num

private theorem pr_2053 : Nat.Prime 2053 := by norm_num

private theorem pr_2063 : Nat.Prime 2063 := by norm_num

private theorem pr_2069 : Nat.Prime 2069 := by norm_num

private theorem pr_2081 : Nat.Prime 2081 := by norm_num

private theorem pr_2083 : Nat.Prime 2083 := by norm_num

private theorem pr_2087 : Nat.Prime 2087 := by norm_num

private theorem pr_2089 : Nat.Prime 2089 := by norm_num

private theorem pr_2099 : Nat.Prime 2099 := by norm_num

private theorem pr_2111 : Nat.Prime 2111 := by norm_num

private theorem pr_2113 : Nat.Prime 2113 := by norm_num

private theorem pr_2129 : Nat.Prime 2129 := by norm_num

private theorem pr_2131 : Nat.Prime 2131 := by norm_num

private theorem pr_2137 : Nat.Prime 2137 := by norm_num

private theorem pr_2141 : Nat.Prime 2141 := by norm_num

private theorem pr_2143 : Nat.Prime 2143 := by norm_num

private theorem pr_2153 : Nat.Prime 2153 := by norm_num

private theorem pr_2161 : Nat.Prime 2161 := by norm_num

private theorem pr_2179 : Nat.Prime 2179 := by norm_num

private theorem pr_2203 : Nat.Prime 2203 := by norm_num

private theorem pr_2207 : Nat.Prime 2207 := by norm_num

private theorem pr_2213 : Nat.Prime 2213 := by norm_num

private theorem pr_2221 : Nat.Prime 2221 := by norm_num

private theorem pr_2237 : Nat.Prime 2237 := by norm_num

private theorem pr_2239 : Nat.Prime 2239 := by norm_num

private theorem pr_2243 : Nat.Prime 2243 := by norm_num

private theorem pr_2251 : Nat.Prime 2251 := by norm_num

private theorem pr_2267 : Nat.Prime 2267 := by norm_num

private theorem pr_2269 : Nat.Prime 2269 := by norm_num

private theorem pr_2273 : Nat.Prime 2273 := by norm_num

private theorem pr_2281 : Nat.Prime 2281 := by norm_num

private theorem pr_2287 : Nat.Prime 2287 := by norm_num

private theorem pr_2293 : Nat.Prime 2293 := by norm_num

private theorem pr_2297 : Nat.Prime 2297 := by norm_num

private theorem pr_2309 : Nat.Prime 2309 := by norm_num

private theorem pr_2311 : Nat.Prime 2311 := by norm_num

private theorem pr_2333 : Nat.Prime 2333 := by norm_num

private theorem pr_2339 : Nat.Prime 2339 := by norm_num

private theorem pr_2341 : Nat.Prime 2341 := by norm_num

private theorem pr_2347 : Nat.Prime 2347 := by norm_num

private theorem pr_2351 : Nat.Prime 2351 := by norm_num

private theorem pr_2357 : Nat.Prime 2357 := by norm_num

private theorem pr_2371 : Nat.Prime 2371 := by norm_num

private theorem pr_2377 : Nat.Prime 2377 := by norm_num

private theorem pr_2381 : Nat.Prime 2381 := by norm_num

private theorem pr_2383 : Nat.Prime 2383 := by norm_num

private theorem pr_2389 : Nat.Prime 2389 := by norm_num

private theorem pr_2393 : Nat.Prime 2393 := by norm_num

private theorem pr_2399 : Nat.Prime 2399 := by norm_num

private theorem pr_2411 : Nat.Prime 2411 := by norm_num

private theorem pr_2417 : Nat.Prime 2417 := by norm_num

private theorem pr_2423 : Nat.Prime 2423 := by norm_num

private theorem pr_2437 : Nat.Prime 2437 := by norm_num

private theorem pr_2441 : Nat.Prime 2441 := by norm_num

private theorem pr_2447 : Nat.Prime 2447 := by norm_num

private theorem pr_2459 : Nat.Prime 2459 := by norm_num

private theorem pr_2467 : Nat.Prime 2467 := by norm_num

private theorem pr_2473 : Nat.Prime 2473 := by norm_num

private theorem pr_2477 : Nat.Prime 2477 := by norm_num

private theorem pr_2503 : Nat.Prime 2503 := by norm_num

private theorem pr_2521 : Nat.Prime 2521 := by norm_num

private theorem pr_2531 : Nat.Prime 2531 := by norm_num

private theorem pr_2539 : Nat.Prime 2539 := by norm_num

private theorem pr_2543 : Nat.Prime 2543 := by norm_num

private theorem pr_2549 : Nat.Prime 2549 := by norm_num

private theorem pr_2551 : Nat.Prime 2551 := by norm_num

private theorem pr_2557 : Nat.Prime 2557 := by norm_num

private theorem pr_2579 : Nat.Prime 2579 := by norm_num

private theorem pr_2591 : Nat.Prime 2591 := by norm_num

private theorem pr_2593 : Nat.Prime 2593 := by norm_num

private theorem pr_2609 : Nat.Prime 2609 := by norm_num

private theorem pr_2617 : Nat.Prime 2617 := by norm_num

private theorem pr_2621 : Nat.Prime 2621 := by norm_num

private theorem pr_2633 : Nat.Prime 2633 := by norm_num

private theorem pr_2647 : Nat.Prime 2647 := by norm_num

private theorem pr_2657 : Nat.Prime 2657 := by norm_num

private theorem pr_2659 : Nat.Prime 2659 := by norm_num

private theorem pr_2663 : Nat.Prime 2663 := by norm_num

private theorem pr_2671 : Nat.Prime 2671 := by norm_num

private theorem pr_2677 : Nat.Prime 2677 := by norm_num

private theorem pr_2683 : Nat.Prime 2683 := by norm_num

private theorem pr_2687 : Nat.Prime 2687 := by norm_num

private theorem pr_2689 : Nat.Prime 2689 := by norm_num

private theorem pr_2693 : Nat.Prime 2693 := by norm_num

private theorem pr_2699 : Nat.Prime 2699 := by norm_num

private theorem pr_2707 : Nat.Prime 2707 := by norm_num

private theorem pr_2711 : Nat.Prime 2711 := by norm_num

private theorem pr_2713 : Nat.Prime 2713 := by norm_num

private theorem pr_2719 : Nat.Prime 2719 := by norm_num

private theorem pr_2729 : Nat.Prime 2729 := by norm_num

private theorem pr_2731 : Nat.Prime 2731 := by norm_num

private theorem pr_2741 : Nat.Prime 2741 := by norm_num

private theorem pr_2749 : Nat.Prime 2749 := by norm_num

private theorem pr_2753 : Nat.Prime 2753 := by norm_num

private theorem pr_2767 : Nat.Prime 2767 := by norm_num

private theorem pr_2777 : Nat.Prime 2777 := by norm_num

private theorem pr_2789 : Nat.Prime 2789 := by norm_num

private theorem pr_2791 : Nat.Prime 2791 := by norm_num

private theorem pr_2797 : Nat.Prime 2797 := by norm_num

private theorem pr_2801 : Nat.Prime 2801 := by norm_num

private theorem pr_2803 : Nat.Prime 2803 := by norm_num

private theorem pr_2819 : Nat.Prime 2819 := by norm_num

private theorem pr_2833 : Nat.Prime 2833 := by norm_num

private theorem pr_2837 : Nat.Prime 2837 := by norm_num

private theorem pr_2843 : Nat.Prime 2843 := by norm_num

private theorem pr_2851 : Nat.Prime 2851 := by norm_num

private theorem pr_2857 : Nat.Prime 2857 := by norm_num

private theorem pr_2861 : Nat.Prime 2861 := by norm_num

private theorem pr_2879 : Nat.Prime 2879 := by norm_num

private theorem pr_2887 : Nat.Prime 2887 := by norm_num

private theorem pr_2897 : Nat.Prime 2897 := by norm_num

private theorem pr_2903 : Nat.Prime 2903 := by norm_num

private theorem pr_2909 : Nat.Prime 2909 := by norm_num

private theorem pr_2917 : Nat.Prime 2917 := by norm_num

private theorem pr_2927 : Nat.Prime 2927 := by norm_num

private theorem pr_2939 : Nat.Prime 2939 := by norm_num

private theorem pr_2953 : Nat.Prime 2953 := by norm_num

private theorem pr_2957 : Nat.Prime 2957 := by norm_num

private theorem pr_2963 : Nat.Prime 2963 := by norm_num

private theorem pr_2969 : Nat.Prime 2969 := by norm_num

private theorem pr_2971 : Nat.Prime 2971 := by norm_num

private theorem pr_2999 : Nat.Prime 2999 := by norm_num

private theorem pr_3001 : Nat.Prime 3001 := by norm_num

private theorem pr_3011 : Nat.Prime 3011 := by norm_num

private theorem pr_3037 : Nat.Prime 3037 := by norm_num

private theorem pr_3041 : Nat.Prime 3041 := by norm_num

private theorem pr_3061 : Nat.Prime 3061 := by norm_num

private theorem pr_3083 : Nat.Prime 3083 := by norm_num

private theorem pr_3109 : Nat.Prime 3109 := by norm_num

private theorem pr_3119 : Nat.Prime 3119 := by norm_num

private theorem pr_3163 : Nat.Prime 3163 := by norm_num

private theorem pr_3169 : Nat.Prime 3169 := by norm_num

private theorem pr_3203 : Nat.Prime 3203 := by norm_num

private theorem pr_3257 : Nat.Prime 3257 := by norm_num

private theorem pr_3259 : Nat.Prime 3259 := by norm_num

private theorem pr_3271 : Nat.Prime 3271 := by norm_num

private theorem pr_3301 : Nat.Prime 3301 := by norm_num

private theorem pr_3319 : Nat.Prime 3319 := by norm_num

private theorem pr_3331 : Nat.Prime 3331 := by norm_num

private theorem pr_3347 : Nat.Prime 3347 := by norm_num

private theorem pr_3359 : Nat.Prime 3359 := by norm_num

private theorem pr_3371 : Nat.Prime 3371 := by norm_num

private theorem pr_3389 : Nat.Prime 3389 := by norm_num

private theorem pr_3469 : Nat.Prime 3469 := by norm_num

private theorem pr_3511 : Nat.Prime 3511 := by norm_num

private theorem pr_3541 : Nat.Prime 3541 := by norm_num

private theorem pr_3823 : Nat.Prime 3823 := by norm_num

private theorem pr_4049 : Nat.Prime 4049 := by norm_num

private theorem pr_4159 : Nat.Prime 4159 := by norm_num

private theorem pr_4201 : Nat.Prime 4201 := by norm_num

private theorem pr_4241 : Nat.Prime 4241 := by norm_num

private theorem pr_4243 : Nat.Prime 4243 := by norm_num

private theorem pr_4363 : Nat.Prime 4363 := by norm_num

private theorem pr_4421 : Nat.Prime 4421 := by norm_num

private theorem pr_4481 : Nat.Prime 4481 := by norm_num

private theorem pr_4649 : Nat.Prime 4649 := by norm_num

private theorem pr_4679 : Nat.Prime 4679 := by norm_num

private theorem rows_9 (n : ℕ) (hl : 9 ≤ n) (hh : n ≤ 40) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_12 pr_5 pr_7
  · exact from_witness (by decide) practical_16 pr_3 pr_13
  · exact from_witness (by decide) practical_16 pr_5 pr_11
  · exact from_witness (by decide) practical_18 pr_5 pr_13
  · exact from_witness (by decide) practical_18 pr_7 pr_11
  · exact from_witness (by decide) practical_16 pr_11 pr_5
  · exact from_witness (by decide) practical_16 pr_13 pr_3
  · exact from_witness (by decide) practical_18 pr_13 pr_5
  · exact from_witness (by decide) practical_28 pr_5 pr_23
  · exact from_witness (by decide) practical_24 pr_11 pr_13
  · exact from_witness (by decide) practical_24 pr_13 pr_11
  · exact from_witness (by decide) practical_28 pr_11 pr_17
  · exact from_witness (by decide) practical_36 pr_5 pr_31
  · exact from_witness (by decide) practical_36 pr_7 pr_29
  · exact from_witness (by decide) practical_28 pr_17 pr_11
  · exact from_witness (by decide) practical_30 pr_17 pr_13
  · exact from_witness (by decide) practical_36 pr_13 pr_23
  · exact from_witness (by decide) practical_28 pr_23 pr_5
  · exact from_witness (by decide) practical_36 pr_17 pr_19
  · exact from_witness (by decide) practical_36 pr_19 pr_17
  · exact from_witness (by decide) practical_40 pr_17 pr_23
  · exact from_witness (by decide) practical_36 pr_23 pr_13
  · exact from_witness (by decide) practical_54 pr_7 pr_47
  · exact from_witness (by decide) practical_40 pr_23 pr_17
  · exact from_witness (by decide) practical_36 pr_29 pr_7
  · exact from_witness (by decide) practical_60 pr_7 pr_53
  · exact from_witness (by decide) practical_64 pr_5 pr_59
  · exact from_witness (by decide) practical_54 pr_17 pr_37
  · exact from_witness (by decide) practical_60 pr_13 pr_47
  · exact from_witness (by decide) practical_64 pr_11 pr_53
  · exact from_witness (by decide) practical_60 pr_17 pr_43
  · exact from_witness (by decide) practical_60 pr_19 pr_41

private theorem rows_41 (n : ℕ) (hl : 41 ≤ n) (hh : n ≤ 72) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_64 pr_17 pr_47
  · exact from_witness (by decide) practical_60 pr_23 pr_37
  · exact from_witness (by decide) practical_54 pr_31 pr_23
  · exact from_witness (by decide) practical_64 pr_23 pr_41
  · exact from_witness (by decide) practical_60 pr_29 pr_31
  · exact from_witness (by decide) practical_60 pr_31 pr_29
  · exact from_witness (by decide) practical_88 pr_5 pr_83
  · exact from_witness (by decide) practical_54 pr_41 pr_13
  · exact from_witness (by decide) practical_60 pr_37 pr_23
  · exact from_witness (by decide) practical_56 pr_43 pr_13
  · exact from_witness (by decide) practical_60 pr_41 pr_19
  · exact from_witness (by decide) practical_60 pr_43 pr_17
  · exact from_witness (by decide) practical_64 pr_41 pr_23
  · exact from_witness (by decide) practical_60 pr_47 pr_13
  · exact from_witness (by decide) practical_96 pr_13 pr_83
  · exact from_witness (by decide) practical_64 pr_47 pr_17
  · exact from_witness (by decide) practical_60 pr_53 pr_7
  · exact from_witness (by decide) practical_112 pr_3 pr_109
  · exact from_witness (by decide) practical_112 pr_5 pr_107
  · exact from_witness (by decide) practical_96 pr_23 pr_73
  · exact from_witness (by decide) practical_84 pr_37 pr_47
  · exact from_witness (by decide) practical_112 pr_11 pr_101
  · exact from_witness (by decide) practical_96 pr_29 pr_67
  · exact from_witness (by decide) practical_120 pr_7 pr_113
  · exact from_witness (by decide) practical_88 pr_41 pr_47
  · exact from_witness (by decide) practical_120 pr_11 pr_109
  · exact from_witness (by decide) practical_120 pr_13 pr_107
  · exact from_witness (by decide) practical_112 pr_23 pr_89
  · exact from_witness (by decide) practical_120 pr_17 pr_103
  · exact from_witness (by decide) practical_120 pr_19 pr_101
  · exact from_witness (by decide) practical_112 pr_29 pr_83
  · exact from_witness (by decide) practical_120 pr_23 pr_97

private theorem rows_73 (n : ℕ) (hl : 73 ≤ n) (hh : n ≤ 104) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_84 pr_61 pr_23
  · exact from_witness (by decide) practical_88 pr_59 pr_29
  · exact from_witness (by decide) practical_96 pr_53 pr_43
  · exact from_witness (by decide) practical_120 pr_31 pr_89
  · exact from_witness (by decide) practical_112 pr_41 pr_71
  · exact from_witness (by decide) practical_96 pr_59 pr_37
  · exact from_witness (by decide) practical_120 pr_37 pr_83
  · exact from_witness (by decide) practical_88 pr_71 pr_17
  · exact from_witness (by decide) practical_120 pr_41 pr_79
  · exact from_witness (by decide) practical_96 pr_67 pr_29
  · exact from_witness (by decide) practical_112 pr_53 pr_59
  · exact from_witness (by decide) practical_120 pr_47 pr_73
  · exact from_witness (by decide) practical_96 pr_73 pr_23
  · exact from_witness (by decide) practical_112 pr_59 pr_53
  · exact from_witness (by decide) practical_120 pr_53 pr_67
  · exact from_witness (by decide) practical_96 pr_79 pr_17
  · exact from_witness (by decide) practical_140 pr_37 pr_103
  · exact from_witness (by decide) practical_120 pr_59 pr_61
  · exact from_witness (by decide) practical_120 pr_61 pr_59
  · exact from_witness (by decide) practical_112 pr_71 pr_41
  · exact from_witness (by decide) practical_168 pr_17 pr_151
  · exact from_witness (by decide) practical_120 pr_67 pr_53
  · exact from_witness (by decide) practical_128 pr_61 pr_67
  · exact from_witness (by decide) practical_150 pr_41 pr_109
  · exact from_witness (by decide) practical_120 pr_73 pr_47
  · exact from_witness (by decide) practical_112 pr_83 pr_29
  · exact from_witness (by decide) practical_168 pr_29 pr_139
  · exact from_witness (by decide) practical_120 pr_79 pr_41
  · exact from_witness (by decide) practical_112 pr_89 pr_23
  · exact from_witness (by decide) practical_120 pr_83 pr_37
  · exact from_witness (by decide) practical_168 pr_37 pr_131
  · exact from_witness (by decide) practical_140 pr_67 pr_73

private theorem rows_105 (n : ℕ) (hl : 105 ≤ n) (hh : n ≤ 136) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_120 pr_89 pr_31
  · exact from_witness (by decide) practical_204 pr_7 pr_197
  · exact from_witness (by decide) practical_112 pr_101 pr_11
  · exact from_witness (by decide) practical_204 pr_11 pr_193
  · exact from_witness (by decide) practical_120 pr_97 pr_23
  · exact from_witness (by decide) practical_112 pr_107 pr_5
  · exact from_witness (by decide) practical_210 pr_11 pr_199
  · exact from_witness (by decide) practical_210 pr_13 pr_197
  · exact from_witness (by decide) practical_128 pr_97 pr_31
  · exact from_witness (by decide) practical_210 pr_17 pr_193
  · exact from_witness (by decide) practical_210 pr_19 pr_191
  · exact from_witness (by decide) practical_160 pr_71 pr_89
  · exact from_witness (by decide) practical_120 pr_113 pr_7
  · exact from_witness (by decide) practical_168 pr_67 pr_101
  · exact from_witness (by decide) practical_140 pr_97 pr_43
  · exact from_witness (by decide) practical_210 pr_29 pr_181
  · exact from_witness (by decide) practical_210 pr_31 pr_179
  · exact from_witness (by decide) practical_140 pr_103 pr_37
  · exact from_witness (by decide) practical_204 pr_41 pr_163
  · exact from_witness (by decide) practical_210 pr_37 pr_173
  · exact from_witness (by decide) practical_140 pr_109 pr_31
  · exact from_witness (by decide) practical_204 pr_47 pr_157
  · exact from_witness (by decide) practical_210 pr_43 pr_167
  · exact from_witness (by decide) practical_176 pr_79 pr_97
  · exact from_witness (by decide) practical_210 pr_47 pr_163
  · exact from_witness (by decide) practical_150 pr_109 pr_41
  · exact from_witness (by decide) practical_256 pr_5 pr_251
  · exact from_witness (by decide) practical_210 pr_53 pr_157
  · exact from_witness (by decide) practical_168 pr_97 pr_71
  · exact from_witness (by decide) practical_140 pr_127 pr_13
  · exact from_witness (by decide) practical_210 pr_59 pr_151
  · exact from_witness (by decide) practical_210 pr_61 pr_149

private theorem rows_137 (n : ℕ) (hl : 137 ≤ n) (hh : n ≤ 168) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_256 pr_17 pr_239
  · exact from_witness (by decide) practical_168 pr_107 pr_61
  · exact from_witness (by decide) practical_168 pr_109 pr_59
  · exact from_witness (by decide) practical_256 pr_23 pr_233
  · exact from_witness (by decide) practical_210 pr_71 pr_139
  · exact from_witness (by decide) practical_210 pr_73 pr_137
  · exact from_witness (by decide) practical_256 pr_29 pr_227
  · exact from_witness (by decide) practical_150 pr_137 pr_13
  · exact from_witness (by decide) practical_210 pr_79 pr_131
  · exact from_witness (by decide) practical_280 pr_11 pr_269
  · exact from_witness (by decide) practical_210 pr_83 pr_127
  · exact from_witness (by decide) practical_168 pr_127 pr_41
  · exact from_witness (by decide) practical_280 pr_17 pr_263
  · exact from_witness (by decide) practical_168 pr_131 pr_37
  · exact from_witness (by decide) practical_204 pr_97 pr_107
  · exact from_witness (by decide) practical_280 pr_23 pr_257
  · exact from_witness (by decide) practical_168 pr_137 pr_31
  · exact from_witness (by decide) practical_210 pr_97 pr_113
  · exact from_witness (by decide) practical_280 pr_29 pr_251
  · exact from_witness (by decide) practical_210 pr_101 pr_109
  · exact from_witness (by decide) practical_210 pr_103 pr_107
  · exact from_witness (by decide) practical_304 pr_11 pr_293
  · exact from_witness (by decide) practical_210 pr_107 pr_103
  · exact from_witness (by decide) practical_210 pr_109 pr_101
  · exact from_witness (by decide) practical_280 pr_41 pr_239
  · exact from_witness (by decide) practical_210 pr_113 pr_97
  · exact from_witness (by decide) practical_168 pr_157 pr_11
  · exact from_witness (by decide) practical_280 pr_47 pr_233
  · exact from_witness (by decide) practical_306 pr_23 pr_283
  · exact from_witness (by decide) practical_324 pr_7 pr_317
  · exact from_witness (by decide) practical_280 pr_53 pr_227
  · exact from_witness (by decide) practical_324 pr_11 pr_313

private theorem rows_169 (n : ℕ) (hl : 169 ≤ n) (hh : n ≤ 200) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_210 pr_127 pr_83
  · exact from_witness (by decide) practical_256 pr_83 pr_173
  · exact from_witness (by decide) practical_210 pr_131 pr_79
  · exact from_witness (by decide) practical_330 pr_13 pr_317
  · exact from_witness (by decide) practical_304 pr_41 pr_263
  · exact from_witness (by decide) practical_330 pr_17 pr_313
  · exact from_witness (by decide) practical_330 pr_19 pr_311
  · exact from_witness (by decide) practical_304 pr_47 pr_257
  · exact from_witness (by decide) practical_330 pr_23 pr_307
  · exact from_witness (by decide) practical_324 pr_31 pr_293
  · exact from_witness (by decide) practical_304 pr_53 pr_251
  · exact from_witness (by decide) practical_210 pr_149 pr_61
  · exact from_witness (by decide) practical_210 pr_151 pr_59
  · exact from_witness (by decide) practical_280 pr_83 pr_197
  · exact from_witness (by decide) practical_324 pr_41 pr_283
  · exact from_witness (by decide) practical_330 pr_37 pr_293
  · exact from_witness (by decide) practical_280 pr_89 pr_191
  · exact from_witness (by decide) practical_324 pr_47 pr_277
  · exact from_witness (by decide) practical_210 pr_163 pr_47
  · exact from_witness (by decide) practical_304 pr_71 pr_233
  · exact from_witness (by decide) practical_330 pr_47 pr_283
  · exact from_witness (by decide) practical_306 pr_73 pr_233
  · exact from_witness (by decide) practical_280 pr_101 pr_179
  · exact from_witness (by decide) practical_330 pr_53 pr_277
  · exact from_witness (by decide) practical_324 pr_61 pr_263
  · exact from_witness (by decide) practical_280 pr_107 pr_173
  · exact from_witness (by decide) practical_330 pr_59 pr_271
  · exact from_witness (by decide) practical_330 pr_61 pr_269
  · exact from_witness (by decide) practical_280 pr_113 pr_167
  · exact from_witness (by decide) practical_204 pr_191 pr_13
  · exact from_witness (by decide) practical_330 pr_67 pr_263
  · exact from_witness (by decide) practical_368 pr_31 pr_337

private theorem rows_201 (n : ℕ) (hl : 201 ≤ n) (hh : n ≤ 232) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_210 pr_191 pr_19
  · exact from_witness (by decide) practical_330 pr_73 pr_257
  · exact from_witness (by decide) practical_256 pr_149 pr_107
  · exact from_witness (by decide) practical_210 pr_197 pr_13
  · exact from_witness (by decide) practical_330 pr_79 pr_251
  · exact from_witness (by decide) practical_280 pr_131 pr_149
  · exact from_witness (by decide) practical_306 pr_107 pr_199
  · exact from_witness (by decide) practical_306 pr_109 pr_197
  · exact from_witness (by decide) practical_304 pr_113 pr_191
  · exact from_witness (by decide) practical_330 pr_89 pr_241
  · exact from_witness (by decide) practical_324 pr_97 pr_227
  · exact from_witness (by decide) practical_256 pr_167 pr_89
  · exact from_witness (by decide) practical_378 pr_47 pr_331
  · exact from_witness (by decide) practical_330 pr_97 pr_233
  · exact from_witness (by decide) practical_280 pr_149 pr_131
  · exact from_witness (by decide) practical_330 pr_101 pr_229
  · exact from_witness (by decide) practical_330 pr_103 pr_227
  · exact from_witness (by decide) practical_304 pr_131 pr_173
  · exact from_witness (by decide) practical_330 pr_107 pr_223
  · exact from_witness (by decide) practical_378 pr_61 pr_317
  · exact from_witness (by decide) practical_304 pr_137 pr_167
  · exact from_witness (by decide) practical_360 pr_83 pr_277
  · exact from_witness (by decide) practical_378 pr_67 pr_311
  · exact from_witness (by decide) practical_280 pr_167 pr_113
  · exact from_witness (by decide) practical_378 pr_71 pr_307
  · exact from_witness (by decide) practical_324 pr_127 pr_197
  · exact from_witness (by decide) practical_280 pr_173 pr_107
  · exact from_witness (by decide) practical_324 pr_131 pr_193
  · exact from_witness (by decide) practical_360 pr_97 pr_263
  · exact from_witness (by decide) practical_280 pr_179 pr_101
  · exact from_witness (by decide) practical_330 pr_131 pr_199
  · exact from_witness (by decide) practical_306 pr_157 pr_149

private theorem rows_233 (n : ℕ) (hl : 233 ≤ n) (hh : n ≤ 264) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_368 pr_97 pr_271
  · exact from_witness (by decide) practical_330 pr_137 pr_193
  · exact from_witness (by decide) practical_330 pr_139 pr_191
  · exact from_witness (by decide) practical_280 pr_191 pr_89
  · exact from_witness (by decide) practical_306 pr_167 pr_139
  · exact from_witness (by decide) practical_378 pr_97 pr_281
  · exact from_witness (by decide) practical_280 pr_197 pr_83
  · exact from_witness (by decide) practical_330 pr_149 pr_181
  · exact from_witness (by decide) practical_330 pr_151 pr_179
  · exact from_witness (by decide) practical_256 pr_227 pr_29
  · exact from_witness (by decide) practical_378 pr_107 pr_271
  · exact from_witness (by decide) practical_330 pr_157 pr_173
  · exact from_witness (by decide) practical_256 pr_233 pr_23
  · exact from_witness (by decide) practical_324 pr_167 pr_157
  · exact from_witness (by decide) practical_330 pr_163 pr_167
  · exact from_witness (by decide) practical_304 pr_191 pr_113
  · exact from_witness (by decide) practical_330 pr_167 pr_163
  · exact from_witness (by decide) practical_306 pr_193 pr_113
  · exact from_witness (by decide) practical_304 pr_197 pr_107
  · exact from_witness (by decide) practical_330 pr_173 pr_157
  · exact from_witness (by decide) practical_378 pr_127 pr_251
  · exact from_witness (by decide) practical_280 pr_227 pr_53
  · exact from_witness (by decide) practical_330 pr_179 pr_151
  · exact from_witness (by decide) practical_330 pr_181 pr_149
  · exact from_witness (by decide) practical_280 pr_233 pr_47
  · exact from_witness (by decide) practical_378 pr_137 pr_241
  · exact from_witness (by decide) practical_378 pr_139 pr_239
  · exact from_witness (by decide) practical_280 pr_239 pr_41
  · exact from_witness (by decide) practical_330 pr_191 pr_139
  · exact from_witness (by decide) practical_330 pr_193 pr_137
  · exact from_witness (by decide) practical_368 pr_157 pr_211
  · exact from_witness (by decide) practical_378 pr_149 pr_229

private theorem rows_265 (n : ℕ) (hl : 265 ≤ n) (hh : n ≤ 296) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_330 pr_199 pr_131
  · exact from_witness (by decide) practical_280 pr_251 pr_29
  · exact from_witness (by decide) practical_306 pr_227 pr_79
  · exact from_witness (by decide) practical_324 pr_211 pr_113
  · exact from_witness (by decide) practical_280 pr_257 pr_23
  · exact from_witness (by decide) practical_306 pr_233 pr_73
  · exact from_witness (by decide) practical_360 pr_181 pr_179
  · exact from_witness (by decide) practical_280 pr_263 pr_17
  · exact from_witness (by decide) practical_378 pr_167 pr_211
  · exact from_witness (by decide) practical_324 pr_223 pr_101
  · exact from_witness (by decide) practical_280 pr_269 pr_11
  · exact from_witness (by decide) practical_324 pr_227 pr_97
  · exact from_witness (by decide) practical_330 pr_223 pr_107
  · exact from_witness (by decide) practical_304 pr_251 pr_53
  · exact from_witness (by decide) practical_330 pr_227 pr_103
  · exact from_witness (by decide) practical_330 pr_229 pr_101
  · exact from_witness (by decide) practical_520 pr_41 pr_479
  · exact from_witness (by decide) practical_330 pr_233 pr_97
  · exact from_witness (by decide) practical_324 pr_241 pr_83
  · exact from_witness (by decide) practical_304 pr_263 pr_41
  · exact from_witness (by decide) practical_306 pr_263 pr_43
  · exact from_witness (by decide) practical_330 pr_241 pr_89
  · exact from_witness (by decide) practical_520 pr_53 pr_467
  · exact from_witness (by decide) practical_378 pr_197 pr_181
  · exact from_witness (by decide) practical_378 pr_199 pr_179
  · exact from_witness (by decide) practical_520 pr_59 pr_461
  · exact from_witness (by decide) practical_330 pr_251 pr_79
  · exact from_witness (by decide) practical_306 pr_277 pr_29
  · exact from_witness (by decide) practical_304 pr_281 pr_23
  · exact from_witness (by decide) practical_330 pr_257 pr_73
  · exact from_witness (by decide) practical_378 pr_211 pr_167
  · exact from_witness (by decide) practical_520 pr_71 pr_449

private theorem rows_297 (n : ℕ) (hl : 297 ≤ n) (hh : n ≤ 328) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_330 pr_263 pr_67
  · exact from_witness (by decide) practical_324 pr_271 pr_53
  · exact from_witness (by decide) practical_304 pr_293 pr_11
  · exact from_witness (by decide) practical_330 pr_269 pr_61
  · exact from_witness (by decide) practical_330 pr_271 pr_59
  · exact from_witness (by decide) practical_532 pr_71 pr_461
  · exact from_witness (by decide) practical_378 pr_227 pr_151
  · exact from_witness (by decide) practical_330 pr_277 pr_53
  · exact from_witness (by decide) practical_520 pr_89 pr_431
  · exact from_witness (by decide) practical_594 pr_17 pr_577
  · exact from_witness (by decide) practical_330 pr_283 pr_47
  · exact from_witness (by decide) practical_532 pr_83 pr_449
  · exact from_witness (by decide) practical_378 pr_239 pr_139
  · exact from_witness (by decide) practical_378 pr_241 pr_137
  · exact from_witness (by decide) practical_520 pr_101 pr_419
  · exact from_witness (by decide) practical_330 pr_293 pr_37
  · exact from_witness (by decide) practical_594 pr_31 pr_563
  · exact from_witness (by decide) practical_620 pr_7 pr_613
  · exact from_witness (by decide) practical_378 pr_251 pr_127
  · exact from_witness (by decide) practical_324 pr_307 pr_17
  · exact from_witness (by decide) practical_616 pr_17 pr_599
  · exact from_witness (by decide) practical_324 pr_311 pr_13
  · exact from_witness (by decide) practical_330 pr_307 pr_23
  · exact from_witness (by decide) practical_616 pr_23 pr_593
  · exact from_witness (by decide) practical_630 pr_11 pr_619
  · exact from_witness (by decide) practical_630 pr_13 pr_617
  · exact from_witness (by decide) practical_616 pr_29 pr_587
  · exact from_witness (by decide) practical_630 pr_17 pr_613
  · exact from_witness (by decide) practical_378 pr_271 pr_107
  · exact from_witness (by decide) practical_520 pr_131 pr_389
  · exact from_witness (by decide) practical_630 pr_23 pr_607
  · exact from_witness (by decide) practical_378 pr_277 pr_101

private theorem rows_329 (n : ℕ) (hl : 329 ≤ n) (hh : n ≤ 360) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_520 pr_137 pr_383
  · exact from_witness (by decide) practical_630 pr_29 pr_601
  · exact from_witness (by decide) practical_630 pr_31 pr_599
  · exact from_witness (by decide) practical_616 pr_47 pr_569
  · exact from_witness (by decide) practical_594 pr_71 pr_523
  · exact from_witness (by decide) practical_630 pr_37 pr_593
  · exact from_witness (by decide) practical_616 pr_53 pr_563
  · exact from_witness (by decide) practical_522 pr_149 pr_373
  · exact from_witness (by decide) practical_630 pr_43 pr_587
  · exact from_witness (by decide) practical_616 pr_59 pr_557
  · exact from_witness (by decide) practical_660 pr_17 pr_643
  · exact from_witness (by decide) practical_660 pr_19 pr_641
  · exact from_witness (by decide) practical_532 pr_149 pr_383
  · exact from_witness (by decide) practical_630 pr_53 pr_577
  · exact from_witness (by decide) practical_378 pr_307 pr_71
  · exact from_witness (by decide) practical_520 pr_167 pr_353
  · exact from_witness (by decide) practical_630 pr_59 pr_571
  · exact from_witness (by decide) practical_630 pr_61 pr_569
  · exact from_witness (by decide) practical_520 pr_173 pr_347
  · exact from_witness (by decide) practical_378 pr_317 pr_61
  · exact from_witness (by decide) practical_630 pr_67 pr_563
  · exact from_witness (by decide) practical_680 pr_19 pr_661
  · exact from_witness (by decide) practical_660 pr_41 pr_619
  · exact from_witness (by decide) practical_630 pr_73 pr_557
  · exact from_witness (by decide) practical_532 pr_173 pr_359
  · exact from_witness (by decide) practical_660 pr_47 pr_613
  · exact from_witness (by decide) practical_378 pr_331 pr_47
  · exact from_witness (by decide) practical_532 pr_179 pr_353
  · exact from_witness (by decide) practical_630 pr_83 pr_547
  · exact from_witness (by decide) practical_378 pr_337 pr_41
  · exact from_witness (by decide) practical_700 pr_17 pr_683
  · exact from_witness (by decide) practical_630 pr_89 pr_541

private theorem rows_361 (n : ℕ) (hl : 361 ≤ n) (hh : n ≤ 392) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_660 pr_61 pr_599
  · exact from_witness (by decide) practical_700 pr_23 pr_677
  · exact from_witness (by decide) practical_378 pr_347 pr_31
  · exact from_witness (by decide) practical_660 pr_67 pr_593
  · exact from_witness (by decide) practical_616 pr_113 pr_503
  · exact from_witness (by decide) practical_594 pr_137 pr_457
  · exact from_witness (by decide) practical_660 pr_73 pr_587
  · exact from_witness (by decide) practical_704 pr_31 pr_673
  · exact from_witness (by decide) practical_630 pr_107 pr_523
  · exact from_witness (by decide) practical_630 pr_109 pr_521
  · exact from_witness (by decide) practical_700 pr_41 pr_659
  · exact from_witness (by decide) practical_660 pr_83 pr_577
  · exact from_witness (by decide) practical_378 pr_367 pr_11
  · exact from_witness (by decide) practical_700 pr_47 pr_653
  · exact from_witness (by decide) practical_660 pr_89 pr_571
  · exact from_witness (by decide) practical_378 pr_373 pr_5
  · exact from_witness (by decide) practical_700 pr_53 pr_647
  · exact from_witness (by decide) practical_744 pr_11 pr_733
  · exact from_witness (by decide) practical_630 pr_127 pr_503
  · exact from_witness (by decide) practical_700 pr_59 pr_641
  · exact from_witness (by decide) practical_630 pr_131 pr_499
  · exact from_witness (by decide) practical_660 pr_103 pr_557
  · exact from_witness (by decide) practical_616 pr_149 pr_467
  · exact from_witness (by decide) practical_594 pr_173 pr_421
  · exact from_witness (by decide) practical_630 pr_139 pr_491
  · exact from_witness (by decide) practical_520 pr_251 pr_269
  · exact from_witness (by decide) practical_660 pr_113 pr_547
  · exact from_witness (by decide) practical_768 pr_7 pr_761
  · exact from_witness (by decide) practical_520 pr_257 pr_263
  · exact from_witness (by decide) practical_768 pr_11 pr_757
  · exact from_witness (by decide) practical_630 pr_151 pr_479
  · exact from_witness (by decide) practical_700 pr_83 pr_617

private theorem rows_393 (n : ℕ) (hl : 393 ≤ n) (hh : n ≤ 424) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_768 pr_17 pr_751
  · exact from_witness (by decide) practical_744 pr_43 pr_701
  · exact from_witness (by decide) practical_616 pr_173 pr_443
  · exact from_witness (by decide) practical_594 pr_197 pr_397
  · exact from_witness (by decide) practical_630 pr_163 pr_467
  · exact from_witness (by decide) practical_532 pr_263 pr_269
  · exact from_witness (by decide) practical_630 pr_167 pr_463
  · exact from_witness (by decide) practical_660 pr_139 pr_521
  · exact from_witness (by decide) practical_700 pr_101 pr_599
  · exact from_witness (by decide) practical_630 pr_173 pr_457
  · exact from_witness (by decide) practical_744 pr_61 pr_683
  · exact from_witness (by decide) practical_700 pr_107 pr_593
  · exact from_witness (by decide) practical_768 pr_41 pr_727
  · exact from_witness (by decide) practical_630 pr_181 pr_449
  · exact from_witness (by decide) practical_700 pr_113 pr_587
  · exact from_witness (by decide) practical_744 pr_71 pr_673
  · exact from_witness (by decide) practical_660 pr_157 pr_503
  · exact from_witness (by decide) practical_680 pr_139 pr_541
  · exact from_witness (by decide) practical_630 pr_191 pr_439
  · exact from_witness (by decide) practical_456 pr_367 pr_89
  · exact from_witness (by decide) practical_532 pr_293 pr_239
  · exact from_witness (by decide) practical_630 pr_197 pr_433
  · exact from_witness (by decide) practical_630 pr_199 pr_431
  · exact from_witness (by decide) practical_700 pr_131 pr_569
  · exact from_witness (by decide) practical_660 pr_173 pr_487
  · exact from_witness (by decide) practical_768 pr_67 pr_701
  · exact from_witness (by decide) practical_700 pr_137 pr_563
  · exact from_witness (by decide) practical_456 pr_383 pr_73
  · exact from_witness (by decide) practical_630 pr_211 pr_419
  · exact from_witness (by decide) practical_616 pr_227 pr_389
  · exact from_witness (by decide) practical_744 pr_101 pr_643
  · exact from_witness (by decide) practical_744 pr_103 pr_641

private theorem rows_425 (n : ℕ) (hl : 425 ≤ n) (hh : n ≤ 456) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_616 pr_233 pr_383
  · exact from_witness (by decide) practical_594 pr_257 pr_337
  · exact from_witness (by decide) practical_660 pr_193 pr_467
  · exact from_witness (by decide) practical_832 pr_23 pr_809
  · exact from_witness (by decide) practical_660 pr_197 pr_463
  · exact from_witness (by decide) practical_630 pr_229 pr_401
  · exact from_witness (by decide) practical_680 pr_181 pr_499
  · exact from_witness (by decide) practical_630 pr_233 pr_397
  · exact from_witness (by decide) practical_456 pr_409 pr_47
  · exact from_witness (by decide) practical_520 pr_347 pr_173
  · exact from_witness (by decide) practical_840 pr_29 pr_811
  · exact from_witness (by decide) practical_630 pr_241 pr_389
  · exact from_witness (by decide) practical_616 pr_257 pr_359
  · exact from_witness (by decide) practical_768 pr_107 pr_661
  · exact from_witness (by decide) practical_768 pr_109 pr_659
  · exact from_witness (by decide) practical_700 pr_179 pr_521
  · exact from_witness (by decide) practical_630 pr_251 pr_379
  · exact from_witness (by decide) practical_880 pr_3 pr_877
  · exact from_witness (by decide) practical_616 pr_269 pr_347
  · exact from_witness (by decide) practical_630 pr_257 pr_373
  · exact from_witness (by decide) practical_660 pr_229 pr_431
  · exact from_witness (by decide) practical_700 pr_191 pr_509
  · exact from_witness (by decide) practical_630 pr_263 pr_367
  · exact from_witness (by decide) practical_768 pr_127 pr_641
  · exact from_witness (by decide) practical_700 pr_197 pr_503
  · exact from_witness (by decide) practical_660 pr_239 pr_421
  · exact from_witness (by decide) practical_630 pr_271 pr_359
  · exact from_witness (by decide) practical_520 pr_383 pr_137
  · exact from_witness (by decide) practical_768 pr_137 pr_631
  · exact from_witness (by decide) practical_630 pr_277 pr_353
  · exact from_witness (by decide) practical_520 pr_389 pr_131
  · exact from_witness (by decide) practical_630 pr_281 pr_349

private theorem rows_457 (n : ℕ) (hl : 457 ≤ n) (hh : n ≤ 488) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_630 pr_283 pr_347
  · exact from_witness (by decide) practical_532 pr_383 pr_149
  · exact from_witness (by decide) practical_768 pr_149 pr_619
  · exact from_witness (by decide) practical_768 pr_151 pr_617
  · exact from_witness (by decide) practical_880 pr_41 pr_839
  · exact from_witness (by decide) practical_630 pr_293 pr_337
  · exact from_witness (by decide) practical_744 pr_181 pr_563
  · exact from_witness (by decide) practical_620 pr_307 pr_313
  · exact from_witness (by decide) practical_840 pr_89 pr_751
  · exact from_witness (by decide) practical_660 pr_271 pr_389
  · exact from_witness (by decide) practical_700 pr_233 pr_467
  · exact from_witness (by decide) practical_768 pr_167 pr_601
  · exact from_witness (by decide) practical_660 pr_277 pr_383
  · exact from_witness (by decide) practical_700 pr_239 pr_461
  · exact from_witness (by decide) practical_660 pr_281 pr_379
  · exact from_witness (by decide) practical_630 pr_313 pr_317
  · exact from_witness (by decide) practical_832 pr_113 pr_719
  · exact from_witness (by decide) practical_630 pr_317 pr_313
  · exact from_witness (by decide) practical_768 pr_181 pr_587
  · exact from_witness (by decide) practical_700 pr_251 pr_449
  · exact from_witness (by decide) practical_660 pr_293 pr_367
  · exact from_witness (by decide) practical_522 pr_433 pr_89
  · exact from_witness (by decide) practical_700 pr_257 pr_443
  · exact from_witness (by decide) practical_768 pr_191 pr_577
  · exact from_witness (by decide) practical_594 pr_367 pr_227
  · exact from_witness (by decide) practical_616 pr_347 pr_269
  · exact from_witness (by decide) practical_768 pr_197 pr_571
  · exact from_witness (by decide) practical_630 pr_337 pr_293
  · exact from_witness (by decide) practical_700 pr_269 pr_431
  · exact from_witness (by decide) practical_660 pr_311 pr_349
  · exact from_witness (by decide) practical_660 pr_313 pr_347
  · exact from_witness (by decide) practical_616 pr_359 pr_257

private theorem rows_489 (n : ℕ) (hl : 489 ≤ n) (hh : n ≤ 520) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_630 pr_347 pr_283
  · exact from_witness (by decide) practical_630 pr_349 pr_281
  · exact from_witness (by decide) practical_700 pr_281 pr_419
  · exact from_witness (by decide) practical_630 pr_353 pr_277
  · exact from_witness (by decide) practical_744 pr_241 pr_503
  · exact from_witness (by decide) practical_520 pr_467 pr_53
  · exact from_witness (by decide) practical_630 pr_359 pr_271
  · exact from_witness (by decide) practical_594 pr_397 pr_197
  · exact from_witness (by decide) practical_532 pr_461 pr_71
  · exact from_witness (by decide) practical_768 pr_227 pr_541
  · exact from_witness (by decide) practical_630 pr_367 pr_263
  · exact from_witness (by decide) practical_616 pr_383 pr_233
  · exact from_witness (by decide) practical_744 pr_257 pr_487
  · exact from_witness (by decide) practical_630 pr_373 pr_257
  · exact from_witness (by decide) practical_616 pr_389 pr_227
  · exact from_witness (by decide) practical_660 pr_347 pr_313
  · exact from_witness (by decide) practical_630 pr_379 pr_251
  · exact from_witness (by decide) practical_700 pr_311 pr_389
  · exact from_witness (by decide) practical_660 pr_353 pr_307
  · exact from_witness (by decide) practical_594 pr_421 pr_173
  · exact from_witness (by decide) practical_700 pr_317 pr_383
  · exact from_witness (by decide) practical_630 pr_389 pr_241
  · exact from_witness (by decide) practical_744 pr_277 pr_467
  · exact from_witness (by decide) practical_520 pr_503 pr_17
  · exact from_witness (by decide) practical_744 pr_281 pr_463
  · exact from_witness (by decide) practical_630 pr_397 pr_233
  · exact from_witness (by decide) practical_520 pr_509 pr_11
  · exact from_witness (by decide) practical_630 pr_401 pr_229
  · exact from_witness (by decide) practical_840 pr_193 pr_647
  · exact from_witness (by decide) practical_616 pr_419 pr_197
  · exact from_witness (by decide) practical_768 pr_269 pr_499
  · exact from_witness (by decide) practical_660 pr_379 pr_281

private theorem rows_521 (n : ℕ) (hl : 521 ≤ n) (hh : n ≤ 552) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_532 pr_509 pr_23
  · exact from_witness (by decide) practical_660 pr_383 pr_277
  · exact from_witness (by decide) practical_768 pr_277 pr_491
  · exact from_witness (by decide) practical_700 pr_347 pr_353
  · exact from_witness (by decide) practical_630 pr_419 pr_211
  · exact from_witness (by decide) practical_594 pr_457 pr_137
  · exact from_witness (by decide) practical_700 pr_353 pr_347
  · exact from_witness (by decide) practical_744 pr_311 pr_433
  · exact from_witness (by decide) practical_660 pr_397 pr_263
  · exact from_witness (by decide) practical_616 pr_443 pr_173
  · exact from_witness (by decide) practical_630 pr_431 pr_199
  · exact from_witness (by decide) practical_630 pr_433 pr_197
  · exact from_witness (by decide) practical_616 pr_449 pr_167
  · exact from_witness (by decide) practical_840 pr_227 pr_613
  · exact from_witness (by decide) practical_630 pr_439 pr_191
  · exact from_witness (by decide) practical_832 pr_239 pr_593
  · exact from_witness (by decide) practical_1056 pr_17 pr_1039
  · exact from_witness (by decide) practical_768 pr_307 pr_461
  · exact from_witness (by decide) practical_880 pr_197 pr_683
  · exact from_witness (by decide) practical_630 pr_449 pr_181
  · exact from_witness (by decide) practical_660 pr_421 pr_239
  · exact from_witness (by decide) practical_700 pr_383 pr_317
  · exact from_witness (by decide) practical_594 pr_491 pr_103
  · exact from_witness (by decide) practical_630 pr_457 pr_173
  · exact from_witness (by decide) practical_700 pr_389 pr_311
  · exact from_witness (by decide) practical_660 pr_431 pr_229
  · exact from_witness (by decide) practical_630 pr_463 pr_167
  · exact from_witness (by decide) practical_616 pr_479 pr_137
  · exact from_witness (by decide) practical_630 pr_467 pr_163
  · exact from_witness (by decide) practical_1056 pr_43 pr_1013
  · exact from_witness (by decide) practical_832 pr_269 pr_563
  · exact from_witness (by decide) practical_1056 pr_47 pr_1009

private theorem rows_553 (n : ℕ) (hl : 553 ≤ n) (hh : n ≤ 584) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_768 pr_337 pr_431
  · exact from_witness (by decide) practical_880 pr_227 pr_653
  · exact from_witness (by decide) practical_630 pr_479 pr_151
  · exact from_witness (by decide) practical_840 pr_271 pr_569
  · exact from_witness (by decide) practical_880 pr_233 pr_647
  · exact from_witness (by decide) practical_768 pr_347 pr_421
  · exact from_witness (by decide) practical_768 pr_349 pr_419
  · exact from_witness (by decide) practical_700 pr_419 pr_281
  · exact from_witness (by decide) practical_630 pr_491 pr_139
  · exact from_witness (by decide) practical_660 pr_463 pr_197
  · exact from_witness (by decide) practical_616 pr_509 pr_107
  · exact from_witness (by decide) practical_660 pr_467 pr_193
  · exact from_witness (by decide) practical_630 pr_499 pr_131
  · exact from_witness (by decide) practical_700 pr_431 pr_269
  · exact from_witness (by decide) practical_630 pr_503 pr_127
  · exact from_witness (by decide) practical_768 pr_367 pr_401
  · exact from_witness (by decide) practical_680 pr_457 pr_223
  · exact from_witness (by decide) practical_660 pr_479 pr_181
  · exact from_witness (by decide) practical_744 pr_397 pr_347
  · exact from_witness (by decide) practical_700 pr_443 pr_257
  · exact from_witness (by decide) practical_1056 pr_89 pr_967
  · exact from_witness (by decide) practical_660 pr_487 pr_173
  · exact from_witness (by decide) practical_700 pr_449 pr_251
  · exact from_witness (by decide) practical_630 pr_521 pr_109
  · exact from_witness (by decide) practical_630 pr_523 pr_107
  · exact from_witness (by decide) practical_928 pr_227 pr_701
  · exact from_witness (by decide) practical_768 pr_389 pr_379
  · exact from_witness (by decide) practical_1056 pr_103 pr_953
  · exact from_witness (by decide) practical_700 pr_461 pr_239
  · exact from_witness (by decide) practical_660 pr_503 pr_157
  · exact from_witness (by decide) practical_1056 pr_109 pr_947
  · exact from_witness (by decide) practical_700 pr_467 pr_233

private theorem rows_585 (n : ℕ) (hl : 585 ≤ n) (hh : n ≤ 616) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_660 pr_509 pr_151
  · exact from_witness (by decide) practical_630 pr_541 pr_89
  · exact from_witness (by decide) practical_616 pr_557 pr_59
  · exact from_witness (by decide) practical_744 pr_431 pr_313
  · exact from_witness (by decide) practical_630 pr_547 pr_83
  · exact from_witness (by decide) practical_616 pr_563 pr_53
  · exact from_witness (by decide) practical_660 pr_521 pr_139
  · exact from_witness (by decide) practical_660 pr_523 pr_137
  · exact from_witness (by decide) practical_616 pr_569 pr_47
  · exact from_witness (by decide) practical_630 pr_557 pr_73
  · exact from_witness (by decide) practical_768 pr_421 pr_347
  · exact from_witness (by decide) practical_880 pr_311 pr_569
  · exact from_witness (by decide) practical_630 pr_563 pr_67
  · exact from_witness (by decide) practical_1188 pr_7 pr_1181
  · exact from_witness (by decide) practical_880 pr_317 pr_563
  · exact from_witness (by decide) practical_630 pr_569 pr_61
  · exact from_witness (by decide) practical_630 pr_571 pr_59
  · exact from_witness (by decide) practical_700 pr_503 pr_197
  · exact from_witness (by decide) practical_1056 pr_149 pr_907
  · exact from_witness (by decide) practical_630 pr_577 pr_53
  · exact from_witness (by decide) practical_700 pr_509 pr_191
  · exact from_witness (by decide) practical_744 pr_467 pr_277
  · exact from_witness (by decide) practical_840 pr_373 pr_467
  · exact from_witness (by decide) practical_1204 pr_11 pr_1193
  · exact from_witness (by decide) practical_630 pr_587 pr_43
  · exact from_witness (by decide) practical_840 pr_379 pr_461
  · exact from_witness (by decide) practical_700 pr_521 pr_179
  · exact from_witness (by decide) practical_630 pr_593 pr_37
  · exact from_witness (by decide) practical_768 pr_457 pr_311
  · exact from_witness (by decide) practical_1204 pr_23 pr_1181
  · exact from_witness (by decide) practical_630 pr_599 pr_31
  · exact from_witness (by decide) practical_630 pr_601 pr_29

private theorem rows_617 (n : ℕ) (hl : 617 ≤ n) (hh : n ≤ 648) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_832 pr_401 pr_431
  · exact from_witness (by decide) practical_1056 pr_179 pr_877
  · exact from_witness (by decide) practical_630 pr_607 pr_23
  · exact from_witness (by decide) practical_880 pr_359 pr_521
  · exact from_witness (by decide) practical_840 pr_401 pr_439
  · exact from_witness (by decide) practical_630 pr_613 pr_17
  · exact from_witness (by decide) practical_1204 pr_41 pr_1163
  · exact from_witness (by decide) practical_630 pr_617 pr_13
  · exact from_witness (by decide) practical_630 pr_619 pr_11
  · exact from_witness (by decide) practical_680 pr_571 pr_109
  · exact from_witness (by decide) practical_660 pr_593 pr_67
  · exact from_witness (by decide) practical_768 pr_487 pr_281
  · exact from_witness (by decide) practical_1204 pr_53 pr_1151
  · exact from_witness (by decide) practical_660 pr_599 pr_61
  · exact from_witness (by decide) practical_660 pr_601 pr_59
  · exact from_witness (by decide) practical_700 pr_563 pr_137
  · exact from_witness (by decide) practical_744 pr_521 pr_223
  · exact from_witness (by decide) practical_660 pr_607 pr_53
  · exact from_witness (by decide) practical_700 pr_569 pr_131
  · exact from_witness (by decide) practical_1260 pr_11 pr_1249
  · exact from_witness (by decide) practical_660 pr_613 pr_47
  · exact from_witness (by decide) practical_832 pr_443 pr_389
  · exact from_witness (by decide) practical_660 pr_617 pr_43
  · exact from_witness (by decide) practical_660 pr_619 pr_41
  · exact from_witness (by decide) practical_880 pr_401 pr_479
  · exact from_witness (by decide) practical_1260 pr_23 pr_1237
  · exact from_witness (by decide) practical_1056 pr_229 pr_827
  · exact from_witness (by decide) practical_700 pr_587 pr_113
  · exact from_witness (by decide) practical_1260 pr_29 pr_1231
  · exact from_witness (by decide) practical_1260 pr_31 pr_1229
  · exact from_witness (by decide) practical_700 pr_593 pr_107
  · exact from_witness (by decide) practical_696 pr_599 pr_97

private theorem rows_649 (n : ℕ) (hl : 649 ≤ n) (hh : n ≤ 680) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_1260 pr_37 pr_1223
  · exact from_witness (by decide) practical_700 pr_599 pr_101
  · exact from_witness (by decide) practical_660 pr_641 pr_19
  · exact from_witness (by decide) practical_1260 pr_43 pr_1217
  · exact from_witness (by decide) practical_1204 pr_101 pr_1103
  · exact from_witness (by decide) practical_1260 pr_47 pr_1213
  · exact from_witness (by decide) practical_768 pr_541 pr_227
  · exact from_witness (by decide) practical_1204 pr_107 pr_1097
  · exact from_witness (by decide) practical_660 pr_653 pr_7
  · exact from_witness (by decide) practical_744 pr_571 pr_173
  · exact from_witness (by decide) practical_700 pr_617 pr_83
  · exact from_witness (by decide) practical_1260 pr_59 pr_1201
  · exact from_witness (by decide) practical_744 pr_577 pr_167
  · exact from_witness (by decide) practical_680 pr_643 pr_37
  · exact from_witness (by decide) practical_768 pr_557 pr_211
  · exact from_witness (by decide) practical_1260 pr_67 pr_1193
  · exact from_witness (by decide) practical_880 pr_449 pr_431
  · exact from_witness (by decide) practical_744 pr_587 pr_157
  · exact from_witness (by decide) practical_1260 pr_73 pr_1187
  · exact from_witness (by decide) practical_704 pr_631 pr_73
  · exact from_witness (by decide) practical_1332 pr_5 pr_1327
  · exact from_witness (by decide) practical_1260 pr_79 pr_1181
  · exact from_witness (by decide) practical_700 pr_641 pr_59
  · exact from_witness (by decide) practical_1332 pr_11 pr_1321
  · exact from_witness (by decide) practical_1332 pr_13 pr_1319
  · exact from_witness (by decide) practical_700 pr_647 pr_53
  · exact from_witness (by decide) practical_1260 pr_89 pr_1171
  · exact from_witness (by decide) practical_744 pr_607 pr_137
  · exact from_witness (by decide) practical_700 pr_653 pr_47
  · exact from_witness (by decide) practical_768 pr_587 pr_181
  · exact from_witness (by decide) practical_1260 pr_97 pr_1163
  · exact from_witness (by decide) practical_700 pr_659 pr_41

private theorem rows_681 (n : ℕ) (hl : 681 ≤ n) (hh : n ≤ 712) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_1332 pr_29 pr_1303
  · exact from_witness (by decide) practical_1332 pr_31 pr_1301
  · exact from_witness (by decide) practical_704 pr_661 pr_43
  · exact from_witness (by decide) practical_1260 pr_107 pr_1153
  · exact from_witness (by decide) practical_1260 pr_109 pr_1151
  · exact from_witness (by decide) practical_880 pr_491 pr_389
  · exact from_witness (by decide) practical_1332 pr_41 pr_1291
  · exact from_witness (by decide) practical_1332 pr_43 pr_1289
  · exact from_witness (by decide) practical_700 pr_677 pr_23
  · exact from_witness (by decide) practical_1188 pr_191 pr_997
  · exact from_witness (by decide) practical_1344 pr_37 pr_1307
  · exact from_witness (by decide) practical_700 pr_683 pr_17
  · exact from_witness (by decide) practical_1332 pr_53 pr_1279
  · exact from_witness (by decide) practical_768 pr_619 pr_149
  · exact from_witness (by decide) practical_928 pr_461 pr_467
  · exact from_witness (by decide) practical_1260 pr_131 pr_1129
  · exact from_witness (by decide) practical_1056 pr_337 pr_719
  · exact from_witness (by decide) practical_1204 pr_191 pr_1013
  · exact from_witness (by decide) practical_1260 pr_137 pr_1123
  · exact from_witness (by decide) practical_768 pr_631 pr_137
  · exact from_witness (by decide) practical_1360 pr_41 pr_1319
  · exact from_witness (by decide) practical_1056 pr_347 pr_709
  · exact from_witness (by decide) practical_1332 pr_73 pr_1259
  · exact from_witness (by decide) practical_928 pr_479 pr_449
  · exact from_witness (by decide) practical_768 pr_641 pr_127
  · exact from_witness (by decide) practical_1260 pr_151 pr_1109
  · exact from_witness (by decide) practical_1360 pr_53 pr_1307
  · exact from_witness (by decide) practical_1332 pr_83 pr_1249
  · exact from_witness (by decide) practical_1260 pr_157 pr_1103
  · exact from_witness (by decide) practical_1360 pr_59 pr_1301
  · exact from_witness (by decide) practical_744 pr_677 pr_67
  · exact from_witness (by decide) practical_1260 pr_163 pr_1097

private theorem rows_713 (n : ℕ) (hl : 713 ≤ n) (hh : n ≤ 744) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_832 pr_593 pr_239
  · exact from_witness (by decide) practical_1260 pr_167 pr_1093
  · exact from_witness (by decide) practical_768 pr_661 pr_107
  · exact from_witness (by decide) practical_1204 pr_227 pr_977
  · exact from_witness (by decide) practical_1260 pr_173 pr_1087
  · exact from_witness (by decide) practical_1332 pr_103 pr_1229
  · exact from_witness (by decide) practical_1204 pr_233 pr_971
  · exact from_witness (by decide) practical_1056 pr_383 pr_673
  · exact from_witness (by decide) practical_1332 pr_109 pr_1223
  · exact from_witness (by decide) practical_1360 pr_83 pr_1277
  · exact from_witness (by decide) practical_744 pr_701 pr_43
  · exact from_witness (by decide) practical_840 pr_607 pr_233
  · exact from_witness (by decide) practical_880 pr_569 pr_311
  · exact from_witness (by decide) practical_1260 pr_191 pr_1069
  · exact from_witness (by decide) practical_1056 pr_397 pr_659
  · exact from_witness (by decide) practical_1204 pr_251 pr_953
  · exact from_witness (by decide) practical_1260 pr_197 pr_1063
  · exact from_witness (by decide) practical_1260 pr_199 pr_1061
  · exact from_witness (by decide) practical_1456 pr_5 pr_1451
  · exact from_witness (by decide) practical_1332 pr_131 pr_1201
  · exact from_witness (by decide) practical_1056 pr_409 pr_647
  · exact from_witness (by decide) practical_1204 pr_263 pr_941
  · exact from_witness (by decide) practical_768 pr_701 pr_67
  · exact from_witness (by decide) practical_1260 pr_211 pr_1049
  · exact from_witness (by decide) practical_1456 pr_17 pr_1439
  · exact from_witness (by decide) practical_1344 pr_131 pr_1213
  · exact from_witness (by decide) practical_768 pr_709 pr_59
  · exact from_witness (by decide) practical_1456 pr_23 pr_1433
  · exact from_witness (by decide) practical_1470 pr_11 pr_1459
  · exact from_witness (by decide) practical_1332 pr_151 pr_1181
  · exact from_witness (by decide) practical_1456 pr_29 pr_1427
  · exact from_witness (by decide) practical_1260 pr_227 pr_1033

private theorem rows_745 (n : ℕ) (hl : 745 ≤ n) (hh : n ≤ 776) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_1260 pr_229 pr_1031
  · exact from_witness (by decide) practical_1360 pr_131 pr_1229
  · exact from_witness (by decide) practical_1470 pr_23 pr_1447
  · exact from_witness (by decide) practical_768 pr_727 pr_41
  · exact from_witness (by decide) practical_1204 pr_293 pr_911
  · exact from_witness (by decide) practical_1260 pr_239 pr_1021
  · exact from_witness (by decide) practical_1260 pr_241 pr_1019
  · exact from_witness (by decide) practical_1456 pr_47 pr_1409
  · exact from_witness (by decide) practical_1056 pr_449 pr_607
  · exact from_witness (by decide) practical_1470 pr_37 pr_1433
  · exact from_witness (by decide) practical_1496 pr_13 pr_1483
  · exact from_witness (by decide) practical_1260 pr_251 pr_1009
  · exact from_witness (by decide) practical_1470 pr_43 pr_1427
  · exact from_witness (by decide) practical_832 pr_683 pr_149
  · exact from_witness (by decide) practical_1470 pr_47 pr_1423
  · exact from_witness (by decide) practical_768 pr_751 pr_17
  · exact from_witness (by decide) practical_1204 pr_317 pr_887
  · exact from_witness (by decide) practical_1260 pr_263 pr_997
  · exact from_witness (by decide) practical_1518 pr_7 pr_1511
  · exact from_witness (by decide) practical_1360 pr_167 pr_1193
  · exact from_witness (by decide) practical_1260 pr_269 pr_991
  · exact from_witness (by decide) practical_1470 pr_61 pr_1409
  · exact from_witness (by decide) practical_1360 pr_173 pr_1187
  · exact from_witness (by decide) practical_1056 pr_479 pr_577
  · exact from_witness (by decide) practical_1260 pr_277 pr_983
  · exact from_witness (by decide) practical_1456 pr_83 pr_1373
  · exact from_witness (by decide) practical_1470 pr_71 pr_1399
  · exact from_witness (by decide) practical_1260 pr_283 pr_977
  · exact from_witness (by decide) practical_1456 pr_89 pr_1367
  · exact from_witness (by decide) practical_1518 pr_29 pr_1489
  · exact from_witness (by decide) practical_1518 pr_31 pr_1487
  · exact from_witness (by decide) practical_1204 pr_347 pr_857

private theorem rows_777 (n : ℕ) (hl : 777 ≤ n) (hh : n ≤ 808) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_1260 pr_293 pr_967
  · exact from_witness (by decide) practical_1518 pr_37 pr_1481
  · exact from_witness (by decide) practical_1540 pr_17 pr_1523
  · exact from_witness (by decide) practical_1470 pr_89 pr_1381
  · exact from_witness (by decide) practical_1332 pr_229 pr_1103
  · exact from_witness (by decide) practical_1496 pr_67 pr_1429
  · exact from_witness (by decide) practical_1518 pr_47 pr_1471
  · exact from_witness (by decide) practical_1260 pr_307 pr_953
  · exact from_witness (by decide) practical_1540 pr_29 pr_1511
  · exact from_witness (by decide) practical_1332 pr_239 pr_1093
  · exact from_witness (by decide) practical_1260 pr_313 pr_947
  · exact from_witness (by decide) practical_832 pr_743 pr_89
  · exact from_witness (by decide) practical_1518 pr_59 pr_1459
  · exact from_witness (by decide) practical_1470 pr_109 pr_1361
  · exact from_witness (by decide) practical_1540 pr_41 pr_1499
  · exact from_witness (by decide) practical_840 pr_743 pr_97
  · exact from_witness (by decide) practical_1518 pr_67 pr_1451
  · exact from_witness (by decide) practical_1540 pr_47 pr_1493
  · exact from_witness (by decide) practical_1518 pr_71 pr_1447
  · exact from_witness (by decide) practical_1260 pr_331 pr_929
  · exact from_witness (by decide) practical_1540 pr_53 pr_1487
  · exact from_witness (by decide) practical_1332 pr_263 pr_1069
  · exact from_witness (by decide) practical_1518 pr_79 pr_1439
  · exact from_witness (by decide) practical_1540 pr_59 pr_1481
  · exact from_witness (by decide) practical_1332 pr_269 pr_1063
  · exact from_witness (by decide) practical_1332 pr_271 pr_1061
  · exact from_witness (by decide) practical_1456 pr_149 pr_1307
  · exact from_witness (by decide) practical_1518 pr_89 pr_1429
  · exact from_witness (by decide) practical_1260 pr_349 pr_911
  · exact from_witness (by decide) practical_1360 pr_251 pr_1109
  · exact from_witness (by decide) practical_1260 pr_353 pr_907
  · exact from_witness (by decide) practical_1332 pr_283 pr_1049

private theorem rows_809 (n : ℕ) (hl : 809 ≤ n) (hh : n ≤ 840) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_1360 pr_257 pr_1103
  · exact from_witness (by decide) practical_1470 pr_149 pr_1321
  · exact from_witness (by decide) practical_1470 pr_151 pr_1319
  · exact from_witness (by decide) practical_1456 pr_167 pr_1289
  · exact from_witness (by decide) practical_1332 pr_293 pr_1039
  · exact from_witness (by decide) practical_1518 pr_109 pr_1409
  · exact from_witness (by decide) practical_1540 pr_89 pr_1451
  · exact from_witness (by decide) practical_1230 pr_401 pr_829
  · exact from_witness (by decide) practical_1260 pr_373 pr_887
  · exact from_witness (by decide) practical_1456 pr_179 pr_1277
  · exact from_witness (by decide) practical_1470 pr_167 pr_1303
  · exact from_witness (by decide) practical_1260 pr_379 pr_881
  · exact from_witness (by decide) practical_1540 pr_101 pr_1439
  · exact from_witness (by decide) practical_1260 pr_383 pr_877
  · exact from_witness (by decide) practical_1332 pr_313 pr_1019
  · exact from_witness (by decide) practical_1540 pr_107 pr_1433
  · exact from_witness (by decide) practical_1470 pr_179 pr_1291
  · exact from_witness (by decide) practical_1470 pr_181 pr_1289
  · exact from_witness (by decide) practical_1540 pr_113 pr_1427
  · exact from_witness (by decide) practical_1518 pr_137 pr_1381
  · exact from_witness (by decide) practical_1260 pr_397 pr_863
  · exact from_witness (by decide) practical_832 pr_827 pr_5
  · exact from_witness (by decide) practical_1260 pr_401 pr_859
  · exact from_witness (by decide) practical_1470 pr_193 pr_1277
  · exact from_witness (by decide) practical_1204 pr_461 pr_743
  · exact from_witness (by decide) practical_1638 pr_29 pr_1609
  · exact from_witness (by decide) practical_1518 pr_151 pr_1367
  · exact from_witness (by decide) practical_1540 pr_131 pr_1409
  · exact from_witness (by decide) practical_1056 pr_617 pr_439
  · exact from_witness (by decide) practical_1518 pr_157 pr_1361
  · exact from_witness (by decide) practical_880 pr_797 pr_83
  · exact from_witness (by decide) practical_1638 pr_41 pr_1597

private theorem rows_841 (n : ℕ) (hl : 841 ≤ n) (hh : n ≤ 872) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_1260 pr_421 pr_839
  · exact from_witness (by decide) practical_1456 pr_227 pr_1229
  · exact from_witness (by decide) practical_1632 pr_53 pr_1579
  · exact from_witness (by decide) practical_1230 pr_457 pr_773
  · exact from_witness (by decide) practical_1456 pr_233 pr_1223
  · exact from_witness (by decide) practical_1260 pr_431 pr_829
  · exact from_witness (by decide) practical_1260 pr_433 pr_827
  · exact from_witness (by decide) practical_1456 pr_239 pr_1217
  · exact from_witness (by decide) practical_1638 pr_59 pr_1579
  · exact from_witness (by decide) practical_1260 pr_439 pr_821
  · exact from_witness (by decide) practical_880 pr_821 pr_59
  · exact from_witness (by decide) practical_1470 pr_233 pr_1237
  · exact from_witness (by decide) practical_1632 pr_73 pr_1559
  · exact from_witness (by decide) practical_1540 pr_167 pr_1373
  · exact from_witness (by decide) practical_1260 pr_449 pr_811
  · exact from_witness (by decide) practical_1470 pr_241 pr_1229
  · exact from_witness (by decide) practical_1540 pr_173 pr_1367
  · exact from_witness (by decide) practical_1518 pr_197 pr_1321
  · exact from_witness (by decide) practical_1518 pr_199 pr_1319
  · exact from_witness (by decide) practical_1540 pr_179 pr_1361
  · exact from_witness (by decide) practical_1632 pr_89 pr_1543
  · exact from_witness (by decide) practical_1260 pr_463 pr_797
  · exact from_witness (by decide) practical_1456 pr_269 pr_1187
  · exact from_witness (by decide) practical_1470 pr_257 pr_1213
  · exact from_witness (by decide) practical_1518 pr_211 pr_1307
  · exact from_witness (by decide) practical_1700 pr_31 pr_1669
  · exact from_witness (by decide) practical_1632 pr_101 pr_1531
  · exact from_witness (by decide) practical_1188 pr_547 pr_641
  · exact from_witness (by decide) practical_880 pr_857 pr_23
  · exact from_witness (by decide) practical_1470 pr_269 pr_1201
  · exact from_witness (by decide) practical_1632 pr_109 pr_1523
  · exact from_witness (by decide) practical_1360 pr_383 pr_977

private theorem rows_873 (n : ℕ) (hl : 873 ≤ n) (hh : n ≤ 904) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_1518 pr_227 pr_1291
  · exact from_witness (by decide) practical_1260 pr_487 pr_773
  · exact from_witness (by decide) practical_1456 pr_293 pr_1163
  · exact from_witness (by decide) practical_1260 pr_491 pr_769
  · exact from_witness (by decide) practical_1470 pr_283 pr_1187
  · exact from_witness (by decide) practical_928 pr_827 pr_101
  · exact from_witness (by decide) practical_1518 pr_239 pr_1279
  · exact from_witness (by decide) practical_1260 pr_499 pr_761
  · exact from_witness (by decide) practical_1204 pr_557 pr_647
  · exact from_witness (by decide) practical_1260 pr_503 pr_757
  · exact from_witness (by decide) practical_1056 pr_709 pr_347
  · exact from_witness (by decide) practical_1204 pr_563 pr_641
  · exact from_witness (by decide) practical_1260 pr_509 pr_751
  · exact from_witness (by decide) practical_1632 pr_139 pr_1493
  · exact from_witness (by decide) practical_1540 pr_233 pr_1307
  · exact from_witness (by decide) practical_1056 pr_719 pr_337
  · exact from_witness (by decide) practical_1470 pr_307 pr_1163
  · exact from_witness (by decide) practical_1540 pr_239 pr_1301
  · exact from_witness (by decide) practical_1260 pr_521 pr_739
  · exact from_witness (by decide) practical_1632 pr_151 pr_1481
  · exact from_witness (by decide) practical_928 pr_857 pr_71
  · exact from_witness (by decide) practical_1470 pr_317 pr_1153
  · exact from_witness (by decide) practical_1638 pr_151 pr_1487
  · exact from_witness (by decide) practical_1540 pr_251 pr_1289
  · exact from_witness (by decide) practical_1770 pr_23 pr_1747
  · exact from_witness (by decide) practical_1056 pr_739 pr_317
  · exact from_witness (by decide) practical_1540 pr_257 pr_1283
  · exact from_witness (by decide) practical_1518 pr_281 pr_1237
  · exact from_witness (by decide) practical_1260 pr_541 pr_719
  · exact from_witness (by decide) practical_1540 pr_263 pr_1277
  · exact from_witness (by decide) practical_1632 pr_173 pr_1459
  · exact from_witness (by decide) practical_1770 pr_37 pr_1733

private theorem rows_905 (n : ℕ) (hl : 905 ≤ n) (hh : n ≤ 936) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_1456 pr_353 pr_1103
  · exact from_witness (by decide) practical_1332 pr_479 pr_853
  · exact from_witness (by decide) practical_1632 pr_181 pr_1451
  · exact from_witness (by decide) practical_1456 pr_359 pr_1097
  · exact from_witness (by decide) practical_1470 pr_347 pr_1123
  · exact from_witness (by decide) practical_1188 pr_631 pr_557
  · exact from_witness (by decide) practical_1540 pr_281 pr_1259
  · exact from_witness (by decide) practical_1470 pr_353 pr_1117
  · exact from_witness (by decide) practical_1632 pr_193 pr_1439
  · exact from_witness (by decide) practical_1600 pr_227 pr_1373
  · exact from_witness (by decide) practical_1260 pr_569 pr_691
  · exact from_witness (by decide) practical_1632 pr_199 pr_1433
  · exact from_witness (by decide) practical_1600 pr_233 pr_1367
  · exact from_witness (by decide) practical_1518 pr_317 pr_1201
  · exact from_witness (by decide) practical_1260 pr_577 pr_683
  · exact from_witness (by decide) practical_1360 pr_479 pr_881
  · exact from_witness (by decide) practical_1332 pr_509 pr_823
  · exact from_witness (by decide) practical_1470 pr_373 pr_1097
  · exact from_witness (by decide) practical_1204 pr_641 pr_563
  · exact from_witness (by decide) practical_1260 pr_587 pr_673
  · exact from_witness (by decide) practical_1470 pr_379 pr_1091
  · exact from_witness (by decide) practical_1540 pr_311 pr_1229
  · exact from_witness (by decide) practical_1470 pr_383 pr_1087
  · exact from_witness (by decide) practical_1518 pr_337 pr_1181
  · exact from_witness (by decide) practical_1540 pr_317 pr_1223
  · exact from_witness (by decide) practical_1260 pr_599 pr_661
  · exact from_witness (by decide) practical_1260 pr_601 pr_659
  · exact from_witness (by decide) practical_1360 pr_503 pr_857
  · exact from_witness (by decide) practical_1518 pr_347 pr_1171
  · exact from_witness (by decide) practical_1260 pr_607 pr_653
  · exact from_witness (by decide) practical_1496 pr_373 pr_1123
  · exact from_witness (by decide) practical_1470 pr_401 pr_1069

private theorem rows_937 (n : ℕ) (hl : 937 ≤ n) (hh : n ≤ 968) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_1260 pr_613 pr_647
  · exact from_witness (by decide) practical_1496 pr_379 pr_1117
  · exact from_witness (by decide) practical_1260 pr_617 pr_643
  · exact from_witness (by decide) practical_1260 pr_619 pr_641
  · exact from_witness (by decide) practical_1360 pr_521 pr_839
  · exact from_witness (by decide) practical_1632 pr_251 pr_1381
  · exact from_witness (by decide) practical_1518 pr_367 pr_1151
  · exact from_witness (by decide) practical_1540 pr_347 pr_1193
  · exact from_witness (by decide) practical_1470 pr_419 pr_1051
  · exact from_witness (by decide) practical_1470 pr_421 pr_1049
  · exact from_witness (by decide) practical_1540 pr_353 pr_1187
  · exact from_witness (by decide) practical_1332 pr_563 pr_769
  · exact from_witness (by decide) practical_1188 pr_709 pr_479
  · exact from_witness (by decide) practical_1540 pr_359 pr_1181
  · exact from_witness (by decide) practical_1260 pr_641 pr_619
  · exact from_witness (by decide) practical_1260 pr_643 pr_617
  · exact from_witness (by decide) practical_1204 pr_701 pr_503
  · exact from_witness (by decide) practical_1260 pr_647 pr_613
  · exact from_witness (by decide) practical_1470 pr_439 pr_1031
  · exact from_witness (by decide) practical_1600 pr_311 pr_1289
  · exact from_witness (by decide) practical_1260 pr_653 pr_607
  · exact from_witness (by decide) practical_1056 pr_859 pr_197
  · exact from_witness (by decide) practical_1600 pr_317 pr_1283
  · exact from_witness (by decide) practical_1260 pr_659 pr_601
  · exact from_witness (by decide) practical_1260 pr_661 pr_599
  · exact from_witness (by decide) practical_1360 pr_563 pr_797
  · exact from_witness (by decide) practical_1332 pr_593 pr_739
  · exact from_witness (by decide) practical_1470 pr_457 pr_1013
  · exact from_witness (by decide) practical_1540 pr_389 pr_1151
  · exact from_witness (by decide) practical_1470 pr_461 pr_1009
  · exact from_witness (by decide) practical_1260 pr_673 pr_587
  · exact from_witness (by decide) practical_1456 pr_479 pr_977

private theorem rows_969 (n : ℕ) (hl : 969 ≤ n) (hh : n ≤ 1000) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_1344 pr_593 pr_751
  · exact from_witness (by decide) practical_1518 pr_421 pr_1097
  · exact from_witness (by decide) practical_1904 pr_37 pr_1867
  · exact from_witness (by decide) practical_1260 pr_683 pr_577
  · exact from_witness (by decide) practical_1332 pr_613 pr_719
  · exact from_witness (by decide) practical_1204 pr_743 pr_461
  · exact from_witness (by decide) practical_1470 pr_479 pr_991
  · exact from_witness (by decide) practical_1260 pr_691 pr_569
  · exact from_witness (by decide) practical_1496 pr_457 pr_1039
  · exact from_witness (by decide) practical_1638 pr_317 pr_1321
  · exact from_witness (by decide) practical_1470 pr_487 pr_983
  · exact from_witness (by decide) practical_1456 pr_503 pr_953
  · exact from_witness (by decide) practical_1770 pr_191 pr_1579
  · exact from_witness (by decide) practical_1332 pr_631 pr_701
  · exact from_witness (by decide) practical_1456 pr_509 pr_947
  · exact from_witness (by decide) practical_1518 pr_449 pr_1069
  · exact from_witness (by decide) practical_1470 pr_499 pr_971
  · exact from_witness (by decide) practical_1540 pr_431 pr_1109
  · exact from_witness (by decide) practical_1470 pr_503 pr_967
  · exact from_witness (by decide) practical_1518 pr_457 pr_1061
  · exact from_witness (by decide) practical_1204 pr_773 pr_431
  · exact from_witness (by decide) practical_1260 pr_719 pr_541
  · exact from_witness (by decide) practical_1632 pr_349 pr_1283
  · exact from_witness (by decide) practical_1540 pr_443 pr_1097
  · exact from_witness (by decide) practical_1518 pr_467 pr_1051
  · exact from_witness (by decide) practical_1638 pr_349 pr_1289
  · exact from_witness (by decide) practical_1540 pr_449 pr_1091
  · exact from_witness (by decide) practical_1332 pr_659 pr_673
  · exact from_witness (by decide) practical_1470 pr_523 pr_947
  · exact from_witness (by decide) practical_1496 pr_499 pr_997
  · exact from_witness (by decide) practical_1518 pr_479 pr_1039
  · exact from_witness (by decide) practical_1260 pr_739 pr_521

private theorem rows_1001 (n : ℕ) (hl : 1001 ≤ n) (hh : n ≤ 1032) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_1360 pr_641 pr_719
  · exact from_witness (by decide) practical_1056 pr_947 pr_109
  · exact from_witness (by decide) practical_1518 pr_487 pr_1031
  · exact from_witness (by decide) practical_1904 pr_103 pr_1801
  · exact from_witness (by decide) practical_1770 pr_239 pr_1531
  · exact from_witness (by decide) practical_1260 pr_751 pr_509
  · exact from_witness (by decide) practical_1840 pr_173 pr_1667
  · exact from_witness (by decide) practical_1632 pr_383 pr_1249
  · exact from_witness (by decide) practical_1260 pr_757 pr_503
  · exact from_witness (by decide) practical_1540 pr_479 pr_1061
  · exact from_witness (by decide) practical_1260 pr_761 pr_499
  · exact from_witness (by decide) practical_1332 pr_691 pr_641
  · exact from_witness (by decide) practical_1456 pr_569 pr_887
  · exact from_witness (by decide) practical_1518 pr_509 pr_1009
  · exact from_witness (by decide) practical_1260 pr_769 pr_491
  · exact from_witness (by decide) practical_1540 pr_491 pr_1049
  · exact from_witness (by decide) practical_1260 pr_773 pr_487
  · exact from_witness (by decide) practical_1344 pr_691 pr_653
  · exact from_witness (by decide) practical_1360 pr_677 pr_683
  · exact from_witness (by decide) practical_1518 pr_521 pr_997
  · exact from_witness (by decide) practical_1632 pr_409 pr_1223
  · exact from_witness (by decide) practical_1360 pr_683 pr_677
  · exact from_witness (by decide) practical_1344 pr_701 pr_643
  · exact from_witness (by decide) practical_1770 pr_277 pr_1493
  · exact from_witness (by decide) practical_1540 pr_509 pr_1031
  · exact from_witness (by decide) practical_1332 pr_719 pr_613
  · exact from_witness (by decide) practical_1770 pr_283 pr_1487
  · exact from_witness (by decide) practical_1456 pr_599 pr_857
  · exact from_witness (by decide) practical_1260 pr_797 pr_463
  · exact from_witness (by decide) practical_1518 pr_541 pr_977
  · exact from_witness (by decide) practical_1540 pr_521 pr_1019
  · exact from_witness (by decide) practical_1470 pr_593 pr_877

private theorem rows_1033 (n : ℕ) (hl : 1033 ≤ n) (hh : n ≤ 1064) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_1518 pr_547 pr_971
  · exact from_witness (by decide) practical_1904 pr_163 pr_1741
  · exact from_witness (by decide) practical_1056 pr_1013 pr_43
  · exact from_witness (by decide) practical_1260 pr_811 pr_449
  · exact from_witness (by decide) practical_1456 pr_617 pr_839
  · exact from_witness (by decide) practical_1056 pr_1019 pr_37
  · exact from_witness (by decide) practical_1470 pr_607 pr_863
  · exact from_witness (by decide) practical_1360 pr_719 pr_641
  · exact from_witness (by decide) practical_1260 pr_821 pr_439
  · exact from_witness (by decide) practical_1470 pr_613 pr_857
  · exact from_witness (by decide) practical_1904 pr_181 pr_1723
  · exact from_witness (by decide) practical_1260 pr_827 pr_433
  · exact from_witness (by decide) practical_1260 pr_829 pr_431
  · exact from_witness (by decide) practical_1204 pr_887 pr_317
  · exact from_witness (by decide) practical_1332 pr_761 pr_571
  · exact from_witness (by decide) practical_1518 pr_577 pr_941
  · exact from_witness (by decide) practical_1540 pr_557 pr_983
  · exact from_witness (by decide) practical_1260 pr_839 pr_421
  · exact from_witness (by decide) practical_1470 pr_631 pr_839
  · exact from_witness (by decide) practical_1540 pr_563 pr_977
  · exact from_witness (by decide) practical_1056 pr_1049 pr_7
  · exact from_witness (by decide) practical_1770 pr_337 pr_1433
  · exact from_witness (by decide) practical_1540 pr_569 pr_971
  · exact from_witness (by decide) practical_1470 pr_641 pr_829
  · exact from_witness (by decide) practical_1470 pr_643 pr_827
  · exact from_witness (by decide) practical_1456 pr_659 pr_797
  · exact from_witness (by decide) practical_1470 pr_647 pr_823
  · exact from_witness (by decide) practical_1260 pr_859 pr_401
  · exact from_witness (by decide) practical_1360 pr_761 pr_599
  · exact from_witness (by decide) practical_1260 pr_863 pr_397
  · exact from_witness (by decide) practical_1518 pr_607 pr_911
  · exact from_witness (by decide) practical_1540 pr_587 pr_953

private theorem rows_1065 (n : ℕ) (hl : 1065 ≤ n) (hh : n ≤ 1096) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_1470 pr_659 pr_811
  · exact from_witness (by decide) practical_1470 pr_661 pr_809
  · exact from_witness (by decide) practical_1540 pr_593 pr_947
  · exact from_witness (by decide) practical_1632 pr_503 pr_1129
  · exact from_witness (by decide) practical_1260 pr_877 pr_383
  · exact from_witness (by decide) practical_1540 pr_599 pr_941
  · exact from_witness (by decide) practical_1260 pr_881 pr_379
  · exact from_witness (by decide) practical_1470 pr_673 pr_797
  · exact from_witness (by decide) practical_1204 pr_941 pr_263
  · exact from_witness (by decide) practical_1260 pr_887 pr_373
  · exact from_witness (by decide) practical_1518 pr_631 pr_887
  · exact from_witness (by decide) practical_1204 pr_947 pr_257
  · exact from_witness (by decide) practical_1470 pr_683 pr_787
  · exact from_witness (by decide) practical_1332 pr_823 pr_509
  · exact from_witness (by decide) practical_1204 pr_953 pr_251
  · exact from_witness (by decide) practical_1518 pr_641 pr_877
  · exact from_witness (by decide) practical_1332 pr_829 pr_503
  · exact from_witness (by decide) practical_1700 pr_463 pr_1237
  · exact from_witness (by decide) practical_1344 pr_821 pr_523
  · exact from_witness (by decide) practical_1260 pr_907 pr_353
  · exact from_witness (by decide) practical_1496 pr_673 pr_823
  · exact from_witness (by decide) practical_1260 pr_911 pr_349
  · exact from_witness (by decide) practical_1632 pr_541 pr_1091
  · exact from_witness (by decide) practical_1204 pr_971 pr_233
  · exact from_witness (by decide) practical_1518 pr_659 pr_859
  · exact from_witness (by decide) practical_1470 pr_709 pr_761
  · exact from_witness (by decide) practical_1204 pr_977 pr_227
  · exact from_witness (by decide) practical_1230 pr_953 pr_277
  · exact from_witness (by decide) practical_1332 pr_853 pr_479
  · exact from_witness (by decide) practical_1904 pr_283 pr_1621
  · exact from_witness (by decide) practical_1260 pr_929 pr_331
  · exact from_witness (by decide) practical_1482 pr_709 pr_773

private theorem rows_1097 (n : ℕ) (hl : 1097 ≤ n) (hh : n ≤ 1128) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_1540 pr_653 pr_887
  · exact from_witness (by decide) practical_1632 pr_563 pr_1069
  · exact from_witness (by decide) practical_1470 pr_727 pr_743
  · exact from_witness (by decide) practical_1540 pr_659 pr_881
  · exact from_witness (by decide) practical_1632 pr_569 pr_1063
  · exact from_witness (by decide) practical_1632 pr_571 pr_1061
  · exact from_witness (by decide) practical_1496 pr_709 pr_787
  · exact from_witness (by decide) practical_1260 pr_947 pr_313
  · exact from_witness (by decide) practical_1518 pr_691 pr_827
  · exact from_witness (by decide) practical_1904 pr_307 pr_1597
  · exact from_witness (by decide) practical_1260 pr_953 pr_307
  · exact from_witness (by decide) practical_1332 pr_883 pr_449
  · exact from_witness (by decide) practical_1540 pr_677 pr_863
  · exact from_witness (by decide) practical_1770 pr_449 pr_1321
  · exact from_witness (by decide) practical_1470 pr_751 pr_719
  · exact from_witness (by decide) practical_1540 pr_683 pr_857
  · exact from_witness (by decide) practical_1632 pr_593 pr_1039
  · exact from_witness (by decide) practical_1260 pr_967 pr_293
  · exact from_witness (by decide) practical_1456 pr_773 pr_683
  · exact from_witness (by decide) practical_1470 pr_761 pr_709
  · exact from_witness (by decide) practical_1632 pr_601 pr_1031
  · exact from_witness (by decide) practical_1204 pr_1031 pr_173
  · exact from_witness (by decide) practical_1260 pr_977 pr_283
  · exact from_witness (by decide) practical_1470 pr_769 pr_701
  · exact from_witness (by decide) practical_1540 pr_701 pr_839
  · exact from_witness (by decide) practical_1260 pr_983 pr_277
  · exact from_witness (by decide) practical_1632 pr_613 pr_1019
  · exact from_witness (by decide) practical_1600 pr_647 pr_953
  · exact from_witness (by decide) practical_1770 pr_479 pr_1291
  · exact from_witness (by decide) practical_1260 pr_991 pr_269
  · exact from_witness (by decide) practical_1456 pr_797 pr_659
  · exact from_witness (by decide) practical_1638 pr_617 pr_1021

private theorem rows_1129 (n : ℕ) (hl : 1129 ≤ n) (hh : n ≤ 1160) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_1260 pr_997 pr_263
  · exact from_witness (by decide) practical_1540 pr_719 pr_821
  · exact from_witness (by decide) practical_1770 pr_491 pr_1279
  · exact from_witness (by decide) practical_1230 pr_1033 pr_197
  · exact from_witness (by decide) practical_1456 pr_809 pr_647
  · exact from_witness (by decide) practical_1470 pr_797 pr_673
  · exact from_witness (by decide) practical_1260 pr_1009 pr_251
  · exact from_witness (by decide) practical_1360 pr_911 pr_449
  · exact from_witness (by decide) practical_1632 pr_641 pr_991
  · exact from_witness (by decide) practical_1518 pr_757 pr_761
  · exact from_witness (by decide) practical_1904 pr_373 pr_1531
  · exact from_witness (by decide) practical_1260 pr_1019 pr_241
  · exact from_witness (by decide) practical_1260 pr_1021 pr_239
  · exact from_witness (by decide) practical_1540 pr_743 pr_797
  · exact from_witness (by decide) practical_1332 pr_953 pr_379
  · exact from_witness (by decide) practical_2220 pr_67 pr_2153
  · exact from_witness (by decide) practical_1360 pr_929 pr_431
  · exact from_witness (by decide) practical_1260 pr_1031 pr_229
  · exact from_witness (by decide) practical_1260 pr_1033 pr_227
  · exact from_witness (by decide) practical_1456 pr_839 pr_617
  · exact from_witness (by decide) practical_1470 pr_827 pr_643
  · exact from_witness (by decide) practical_1470 pr_829 pr_641
  · exact from_witness (by decide) practical_1204 pr_1097 pr_107
  · exact from_witness (by decide) practical_2220 pr_83 pr_2137
  · exact from_witness (by decide) practical_1188 pr_1117 pr_71
  · exact from_witness (by decide) practical_1204 pr_1103 pr_101
  · exact from_witness (by decide) practical_1260 pr_1049 pr_211
  · exact from_witness (by decide) practical_1770 pr_541 pr_1229
  · exact from_witness (by decide) practical_1456 pr_857 pr_599
  · exact from_witness (by decide) practical_1332 pr_983 pr_349
  · exact from_witness (by decide) practical_1770 pr_547 pr_1223
  · exact from_witness (by decide) practical_1456 pr_863 pr_593

private theorem rows_1161 (n : ℕ) (hl : 1161 ≤ n) (hh : n ≤ 1192) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_1260 pr_1061 pr_199
  · exact from_witness (by decide) practical_1260 pr_1063 pr_197
  · exact from_witness (by decide) practical_1904 pr_421 pr_1483
  · exact from_witness (by decide) practical_1470 pr_857 pr_613
  · exact from_witness (by decide) practical_1260 pr_1069 pr_191
  · exact from_witness (by decide) practical_1360 pr_971 pr_389
  · exact from_witness (by decide) practical_1470 pr_863 pr_607
  · exact from_witness (by decide) practical_1344 pr_991 pr_353
  · exact from_witness (by decide) practical_1540 pr_797 pr_743
  · exact from_witness (by decide) practical_1770 pr_569 pr_1201
  · exact from_witness (by decide) practical_1344 pr_997 pr_347
  · exact from_witness (by decide) practical_1456 pr_887 pr_569
  · exact from_witness (by decide) practical_1518 pr_827 pr_691
  · exact from_witness (by decide) practical_1260 pr_1087 pr_173
  · exact from_witness (by decide) practical_1496 pr_853 pr_643
  · exact from_witness (by decide) practical_1332 pr_1019 pr_313
  · exact from_witness (by decide) practical_1260 pr_1093 pr_167
  · exact from_witness (by decide) practical_1204 pr_1151 pr_53
  · exact from_witness (by decide) practical_1260 pr_1097 pr_163
  · exact from_witness (by decide) practical_2220 pr_139 pr_2081
  · exact from_witness (by decide) practical_1540 pr_821 pr_719
  · exact from_witness (by decide) practical_1260 pr_1103 pr_157
  · exact from_witness (by decide) practical_1638 pr_727 pr_911
  · exact from_witness (by decide) practical_1204 pr_1163 pr_41
  · exact from_witness (by decide) practical_1260 pr_1109 pr_151
  · exact from_witness (by decide) practical_1332 pr_1039 pr_293
  · exact from_witness (by decide) practical_1360 pr_1013 pr_347
  · exact from_witness (by decide) practical_1518 pr_857 pr_661
  · exact from_witness (by decide) practical_1470 pr_907 pr_563
  · exact from_witness (by decide) practical_1540 pr_839 pr_701
  · exact from_witness (by decide) practical_1332 pr_1049 pr_283
  · exact from_witness (by decide) practical_1260 pr_1123 pr_137

private theorem rows_1193 (n : ℕ) (hl : 1193 ≤ n) (hh : n ≤ 1224) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_1204 pr_1181 pr_23
  · exact from_witness (by decide) practical_1770 pr_617 pr_1153
  · exact from_witness (by decide) practical_1260 pr_1129 pr_131
  · exact from_witness (by decide) practical_1204 pr_1187 pr_17
  · exact from_witness (by decide) practical_1332 pr_1061 pr_271
  · exact from_witness (by decide) practical_1518 pr_877 pr_641
  · exact from_witness (by decide) practical_1540 pr_857 pr_683
  · exact from_witness (by decide) practical_1470 pr_929 pr_541
  · exact from_witness (by decide) practical_1332 pr_1069 pr_263
  · exact from_witness (by decide) practical_2380 pr_23 pr_2357
  · exact from_witness (by decide) practical_1518 pr_887 pr_631
  · exact from_witness (by decide) practical_2400 pr_7 pr_2393
  · exact from_witness (by decide) practical_2380 pr_29 pr_2351
  · exact from_witness (by decide) practical_1260 pr_1151 pr_109
  · exact from_witness (by decide) practical_1260 pr_1153 pr_107
  · exact from_witness (by decide) practical_1496 pr_919 pr_577
  · exact from_witness (by decide) practical_1470 pr_947 pr_523
  · exact from_witness (by decide) practical_2400 pr_19 pr_2381
  · exact from_witness (by decide) practical_2380 pr_41 pr_2339
  · exact from_witness (by decide) practical_1260 pr_1163 pr_97
  · exact from_witness (by decide) practical_1332 pr_1093 pr_239
  · exact from_witness (by decide) practical_2380 pr_47 pr_2333
  · exact from_witness (by decide) practical_1518 pr_911 pr_607
  · exact from_witness (by decide) practical_1260 pr_1171 pr_89
  · exact from_witness (by decide) practical_1456 pr_977 pr_479
  · exact from_witness (by decide) practical_1332 pr_1103 pr_229
  · exact from_witness (by decide) practical_1470 pr_967 pr_503
  · exact from_witness (by decide) practical_1600 pr_839 pr_761
  · exact from_witness (by decide) practical_1260 pr_1181 pr_79
  · exact from_witness (by decide) practical_1632 pr_811 pr_821
  · exact from_witness (by decide) practical_2392 pr_53 pr_2339
  · exact from_witness (by decide) practical_1260 pr_1187 pr_73

private theorem rows_1225 (n : ℕ) (hl : 1225 ≤ n) (hh : n ≤ 1256) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_1638 pr_811 pr_827
  · exact from_witness (by decide) practical_2380 pr_71 pr_2309
  · exact from_witness (by decide) practical_1260 pr_1193 pr_67
  · exact from_witness (by decide) practical_1632 pr_823 pr_809
  · exact from_witness (by decide) practical_1360 pr_1097 pr_263
  · exact from_witness (by decide) practical_1518 pr_941 pr_577
  · exact from_witness (by decide) practical_1260 pr_1201 pr_59
  · exact from_witness (by decide) practical_2380 pr_83 pr_2297
  · exact from_witness (by decide) practical_1518 pr_947 pr_571
  · exact from_witness (by decide) practical_2400 pr_67 pr_2333
  · exact from_witness (by decide) practical_1456 pr_1013 pr_443
  · exact from_witness (by decide) practical_1770 pr_701 pr_1069
  · exact from_witness (by decide) practical_1260 pr_1213 pr_47
  · exact from_witness (by decide) practical_2392 pr_83 pr_2309
  · exact from_witness (by decide) practical_1260 pr_1217 pr_43
  · exact from_witness (by decide) practical_1470 pr_1009 pr_461
  · exact from_witness (by decide) practical_1540 pr_941 pr_599
  · exact from_witness (by decide) practical_1260 pr_1223 pr_37
  · exact from_witness (by decide) practical_1332 pr_1153 pr_179
  · exact from_witness (by decide) practical_2380 pr_107 pr_2273
  · exact from_witness (by decide) practical_1260 pr_1229 pr_31
  · exact from_witness (by decide) practical_1260 pr_1231 pr_29
  · exact from_witness (by decide) practical_2380 pr_113 pr_2267
  · exact from_witness (by decide) practical_1518 pr_977 pr_541
  · exact from_witness (by decide) practical_1260 pr_1237 pr_23
  · exact from_witness (by decide) practical_1840 pr_659 pr_1181
  · exact from_witness (by decide) practical_1470 pr_1031 pr_439
  · exact from_witness (by decide) practical_2400 pr_103 pr_2297
  · exact from_witness (by decide) practical_1496 pr_1009 pr_487
  · exact from_witness (by decide) practical_2400 pr_107 pr_2293
  · exact from_witness (by decide) practical_1260 pr_1249 pr_11
  · exact from_witness (by decide) practical_1540 pr_971 pr_569

private theorem rows_1257 (n : ℕ) (hl : 1257 ≤ n) (hh : n ≤ 1288) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_1332 pr_1181 pr_151
  · exact from_witness (by decide) practical_1518 pr_997 pr_521
  · exact from_witness (by decide) practical_2380 pr_137 pr_2243
  · exact from_witness (by decide) practical_1470 pr_1049 pr_421
  · exact from_witness (by decide) practical_1470 pr_1051 pr_419
  · exact from_witness (by decide) practical_1540 pr_983 pr_557
  · exact from_witness (by decide) practical_1332 pr_1193 pr_139
  · exact from_witness (by decide) practical_1518 pr_1009 pr_509
  · exact from_witness (by decide) practical_1496 pr_1033 pr_463
  · exact from_witness (by decide) practical_1470 pr_1061 pr_409
  · exact from_witness (by decide) practical_1332 pr_1201 pr_131
  · exact from_witness (by decide) practical_1496 pr_1039 pr_457
  · exact from_witness (by decide) practical_1518 pr_1019 pr_499
  · exact from_witness (by decide) practical_1470 pr_1069 pr_401
  · exact from_witness (by decide) practical_1360 pr_1181 pr_179
  · exact from_witness (by decide) practical_1770 pr_773 pr_997
  · exact from_witness (by decide) practical_1482 pr_1063 pr_419
  · exact from_witness (by decide) practical_2380 pr_167 pr_2213
  · exact from_witness (by decide) practical_1518 pr_1031 pr_487
  · exact from_witness (by decide) practical_2220 pr_331 pr_1889
  · exact from_witness (by decide) practical_2380 pr_173 pr_2207
  · exact from_witness (by decide) practical_1332 pr_1223 pr_109
  · exact from_witness (by decide) practical_1470 pr_1087 pr_383
  · exact from_witness (by decide) practical_1540 pr_1019 pr_521
  · exact from_witness (by decide) practical_1470 pr_1091 pr_379
  · exact from_witness (by decide) practical_1332 pr_1231 pr_101
  · exact from_witness (by decide) practical_1456 pr_1109 pr_347
  · exact from_witness (by decide) practical_1470 pr_1097 pr_373
  · exact from_witness (by decide) practical_1518 pr_1051 pr_467
  · exact from_witness (by decide) practical_1540 pr_1031 pr_509
  · exact from_witness (by decide) practical_1470 pr_1103 pr_367
  · exact from_witness (by decide) practical_1638 pr_937 pr_701

private theorem rows_1289 (n : ℕ) (hl : 1289 ≤ n) (hh : n ≤ 1320) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_1904 pr_673 pr_1231
  · exact from_witness (by decide) practical_1518 pr_1061 pr_457
  · exact from_witness (by decide) practical_1332 pr_1249 pr_83
  · exact from_witness (by decide) practical_1360 pr_1223 pr_137
  · exact from_witness (by decide) practical_1638 pr_947 pr_691
  · exact from_witness (by decide) practical_1470 pr_1117 pr_353
  · exact from_witness (by decide) practical_1540 pr_1049 pr_491
  · exact from_witness (by decide) practical_2574 pr_17 pr_2557
  · exact from_witness (by decide) practical_1470 pr_1123 pr_347
  · exact from_witness (by decide) practical_1904 pr_691 pr_1213
  · exact from_witness (by decide) practical_2574 pr_23 pr_2551
  · exact from_witness (by decide) practical_1770 pr_829 pr_941
  · exact from_witness (by decide) practical_1540 pr_1061 pr_479
  · exact from_witness (by decide) practical_1632 pr_971 pr_661
  · exact from_witness (by decide) practical_2574 pr_31 pr_2543
  · exact from_witness (by decide) practical_2380 pr_227 pr_2153
  · exact from_witness (by decide) practical_2220 pr_389 pr_1831
  · exact from_witness (by decide) practical_1332 pr_1279 pr_53
  · exact from_witness (by decide) practical_1496 pr_1117 pr_379
  · exact from_witness (by decide) practical_1518 pr_1097 pr_421
  · exact from_witness (by decide) practical_2574 pr_43 pr_2531
  · exact from_witness (by decide) practical_2380 pr_239 pr_2141
  · exact from_witness (by decide) practical_1332 pr_1289 pr_43
  · exact from_witness (by decide) practical_1470 pr_1153 pr_317
  · exact from_witness (by decide) practical_1496 pr_1129 pr_367
  · exact from_witness (by decide) practical_2574 pr_53 pr_2521
  · exact from_witness (by decide) practical_1770 pr_859 pr_911
  · exact from_witness (by decide) practical_2380 pr_251 pr_2129
  · exact from_witness (by decide) practical_1470 pr_1163 pr_307
  · exact from_witness (by decide) practical_1518 pr_1117 pr_401
  · exact from_witness (by decide) practical_1540 pr_1097 pr_443
  · exact from_witness (by decide) practical_2220 pr_419 pr_1801

private theorem rows_1321 (n : ℕ) (hl : 1321 ≤ n) (hh : n ≤ 1352) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_1344 pr_1297 pr_47
  · exact from_witness (by decide) practical_1456 pr_1187 pr_269
  · exact from_witness (by decide) practical_2574 pr_71 pr_2503
  · exact from_witness (by decide) practical_1518 pr_1129 pr_389
  · exact from_witness (by decide) practical_2380 pr_269 pr_2111
  · exact from_witness (by decide) practical_1332 pr_1319 pr_13
  · exact from_witness (by decide) practical_1332 pr_1321 pr_11
  · exact from_witness (by decide) practical_2392 pr_263 pr_2129
  · exact from_witness (by decide) practical_1470 pr_1187 pr_283
  · exact from_witness (by decide) practical_1332 pr_1327 pr_5
  · exact from_witness (by decide) practical_2380 pr_281 pr_2099
  · exact from_witness (by decide) practical_1470 pr_1193 pr_277
  · exact from_witness (by decide) practical_1632 pr_1033 pr_599
  · exact from_witness (by decide) practical_1360 pr_1307 pr_53
  · exact from_witness (by decide) practical_1518 pr_1151 pr_367
  · exact from_witness (by decide) practical_1470 pr_1201 pr_269
  · exact from_witness (by decide) practical_2380 pr_293 pr_2087
  · exact from_witness (by decide) practical_2574 pr_101 pr_2473
  · exact from_witness (by decide) practical_1770 pr_907 pr_863
  · exact from_witness (by decide) practical_1456 pr_1223 pr_233
  · exact from_witness (by decide) practical_2574 pr_107 pr_2467
  · exact from_witness (by decide) practical_1470 pr_1213 pr_257
  · exact from_witness (by decide) practical_1456 pr_1229 pr_227
  · exact from_witness (by decide) practical_2220 pr_467 pr_1753
  · exact from_witness (by decide) practical_1518 pr_1171 pr_347
  · exact from_witness (by decide) practical_2380 pr_311 pr_2069
  · exact from_witness (by decide) practical_1632 pr_1061 pr_571
  · exact from_witness (by decide) practical_1632 pr_1063 pr_569
  · exact from_witness (by decide) practical_2380 pr_317 pr_2063
  · exact from_witness (by decide) practical_1470 pr_1229 pr_241
  · exact from_witness (by decide) practical_1470 pr_1231 pr_239
  · exact from_witness (by decide) practical_2392 pr_311 pr_2081

private theorem rows_1353 (n : ℕ) (hl : 1353 ≤ n) (hh : n ≤ 1384) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_1518 pr_1187 pr_331
  · exact from_witness (by decide) practical_1470 pr_1237 pr_233
  · exact from_witness (by decide) practical_1496 pr_1213 pr_283
  · exact from_witness (by decide) practical_2574 pr_137 pr_2437
  · exact from_witness (by decide) practical_2400 pr_313 pr_2087
  · exact from_witness (by decide) practical_1456 pr_1259 pr_197
  · exact from_witness (by decide) practical_1770 pr_947 pr_823
  · exact from_witness (by decide) practical_1518 pr_1201 pr_317
  · exact from_witness (by decide) practical_1540 pr_1181 pr_359
  · exact from_witness (by decide) practical_1632 pr_1091 pr_541
  · exact from_witness (by decide) practical_2574 pr_151 pr_2423
  · exact from_witness (by decide) practical_1540 pr_1187 pr_353
  · exact from_witness (by decide) practical_1470 pr_1259 pr_211
  · exact from_witness (by decide) practical_2574 pr_157 pr_2417
  · exact from_witness (by decide) practical_2380 pr_353 pr_2027
  · exact from_witness (by decide) practical_1638 pr_1097 pr_541
  · exact from_witness (by decide) practical_2574 pr_163 pr_2411
  · exact from_witness (by decide) practical_1456 pr_1283 pr_173
  · exact from_witness (by decide) practical_2730 pr_11 pr_2719
  · exact from_witness (by decide) practical_2220 pr_523 pr_1697
  · exact from_witness (by decide) practical_1456 pr_1289 pr_167
  · exact from_witness (by decide) practical_2730 pr_17 pr_2713
  · exact from_witness (by decide) practical_2730 pr_19 pr_2711
  · exact from_witness (by decide) practical_1600 pr_1151 pr_449
  · exact from_witness (by decide) practical_2730 pr_23 pr_2707
  · exact from_witness (by decide) practical_2574 pr_181 pr_2393
  · exact from_witness (by decide) practical_1904 pr_853 pr_1051
  · exact from_witness (by decide) practical_1470 pr_1289 pr_181
  · exact from_witness (by decide) practical_2730 pr_31 pr_2699
  · exact from_witness (by decide) practical_2380 pr_383 pr_1997
  · exact from_witness (by decide) practical_2574 pr_191 pr_2383
  · exact from_witness (by decide) practical_2730 pr_37 pr_2693

private theorem rows_1385 (n : ℕ) (hl : 1385 ≤ n) (hh : n ≤ 1416) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_1540 pr_1229 pr_311
  · exact from_witness (by decide) practical_2730 pr_41 pr_2689
  · exact from_witness (by decide) practical_2730 pr_43 pr_2687
  · exact from_witness (by decide) practical_1456 pr_1319 pr_137
  · exact from_witness (by decide) practical_2730 pr_47 pr_2683
  · exact from_witness (by decide) practical_1770 pr_1009 pr_761
  · exact from_witness (by decide) practical_2380 pr_401 pr_1979
  · exact from_witness (by decide) practical_2730 pr_53 pr_2677
  · exact from_witness (by decide) practical_1632 pr_1153 pr_479
  · exact from_witness (by decide) practical_1904 pr_883 pr_1021
  · exact from_witness (by decide) practical_2730 pr_59 pr_2671
  · exact from_witness (by decide) practical_1470 pr_1321 pr_149
  · exact from_witness (by decide) practical_1496 pr_1297 pr_199
  · exact from_witness (by decide) practical_1518 pr_1277 pr_241
  · exact from_witness (by decide) practical_2730 pr_67 pr_2663
  · exact from_witness (by decide) practical_1540 pr_1259 pr_281
  · exact from_witness (by decide) practical_2730 pr_71 pr_2659
  · exact from_witness (by decide) practical_2730 pr_73 pr_2657
  · exact from_witness (by decide) practical_2752 pr_53 pr_2699
  · exact from_witness (by decide) practical_2574 pr_233 pr_2341
  · exact from_witness (by decide) practical_1518 pr_1291 pr_227
  · exact from_witness (by decide) practical_2380 pr_431 pr_1949
  · exact from_witness (by decide) practical_2730 pr_83 pr_2647
  · exact from_witness (by decide) practical_2574 pr_241 pr_2333
  · exact from_witness (by decide) practical_1540 pr_1277 pr_263
  · exact from_witness (by decide) practical_2220 pr_599 pr_1621
  · exact from_witness (by decide) practical_1770 pr_1051 pr_719
  · exact from_witness (by decide) practical_1540 pr_1283 pr_257
  · exact from_witness (by decide) practical_1518 pr_1307 pr_211
  · exact from_witness (by decide) practical_2730 pr_97 pr_2633
  · exact from_witness (by decide) practical_2380 pr_449 pr_1931
  · exact from_witness (by decide) practical_1470 pr_1361 pr_109

private theorem rows_1417 (n : ℕ) (hl : 1417 ≤ n) (hh : n ≤ 1448) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_1632 pr_1201 pr_431
  · exact from_witness (by decide) practical_2392 pr_443 pr_1949
  · exact from_witness (by decide) practical_1470 pr_1367 pr_103
  · exact from_witness (by decide) practical_2730 pr_109 pr_2621
  · exact from_witness (by decide) practical_1540 pr_1301 pr_239
  · exact from_witness (by decide) practical_2730 pr_113 pr_2617
  · exact from_witness (by decide) practical_1518 pr_1327 pr_191
  · exact from_witness (by decide) practical_2380 pr_467 pr_1913
  · exact from_witness (by decide) practical_2400 pr_449 pr_1951
  · exact from_witness (by decide) practical_1470 pr_1381 pr_89
  · exact from_witness (by decide) practical_2392 pr_461 pr_1931
  · exact from_witness (by decide) practical_2574 pr_281 pr_2293
  · exact from_witness (by decide) practical_1770 pr_1087 pr_683
  · exact from_witness (by decide) practical_2380 pr_479 pr_1901
  · exact from_witness (by decide) practical_2220 pr_641 pr_1579
  · exact from_witness (by decide) practical_2860 pr_3 pr_2857
  · exact from_witness (by decide) practical_1456 pr_1409 pr_47
  · exact from_witness (by decide) practical_2730 pr_137 pr_2593
  · exact from_witness (by decide) practical_2730 pr_139 pr_2591
  · exact from_witness (by decide) practical_2380 pr_491 pr_1889
  · exact from_witness (by decide) practical_2220 pr_653 pr_1567
  · exact from_witness (by decide) practical_1638 pr_1237 pr_401
  · exact from_witness (by decide) practical_2860 pr_17 pr_2843
  · exact from_witness (by decide) practical_1470 pr_1409 pr_61
  · exact from_witness (by decide) practical_2730 pr_151 pr_2579
  · exact from_witness (by decide) practical_2860 pr_23 pr_2837
  · exact from_witness (by decide) practical_1518 pr_1367 pr_151
  · exact from_witness (by decide) practical_1770 pr_1117 pr_653
  · exact from_witness (by decide) practical_2380 pr_509 pr_1871
  · exact from_witness (by decide) practical_1632 pr_1259 pr_373
  · exact from_witness (by decide) practical_1470 pr_1423 pr_47
  · exact from_witness (by decide) practical_1456 pr_1439 pr_17

private theorem rows_1449 (n : ℕ) (hl : 1449 ≤ n) (hh : n ≤ 1480) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_1470 pr_1427 pr_43
  · exact from_witness (by decide) practical_1470 pr_1429 pr_41
  · exact from_witness (by decide) practical_2860 pr_41 pr_2819
  · exact from_witness (by decide) practical_2730 pr_173 pr_2557
  · exact from_witness (by decide) practical_2574 pr_331 pr_2243
  · exact from_witness (by decide) practical_1540 pr_1367 pr_173
  · exact from_witness (by decide) practical_2730 pr_179 pr_2551
  · exact from_witness (by decide) practical_2730 pr_181 pr_2549
  · exact from_witness (by decide) practical_1540 pr_1373 pr_167
  · exact from_witness (by decide) practical_2886 pr_29 pr_2857
  · exact from_witness (by decide) practical_1470 pr_1447 pr_23
  · exact from_witness (by decide) practical_2860 pr_59 pr_2801
  · exact from_witness (by decide) practical_2730 pr_191 pr_2539
  · exact from_witness (by decide) practical_1470 pr_1453 pr_17
  · exact from_witness (by decide) practical_1496 pr_1429 pr_67
  · exact from_witness (by decide) practical_2574 pr_353 pr_2221
  · exact from_witness (by decide) practical_2730 pr_199 pr_2531
  · exact from_witness (by decide) practical_2860 pr_71 pr_2789
  · exact from_witness (by decide) practical_1632 pr_1301 pr_331
  · exact from_witness (by decide) practical_1482 pr_1453 pr_29
  · exact from_witness (by decide) practical_2380 pr_557 pr_1823
  · exact from_witness (by decide) practical_2886 pr_53 pr_2833
  · exact from_witness (by decide) practical_2574 pr_367 pr_2207
  · exact from_witness (by decide) practical_2860 pr_83 pr_2777
  · exact from_witness (by decide) practical_1638 pr_1307 pr_331
  · exact from_witness (by decide) practical_1518 pr_1429 pr_89
  · exact from_witness (by decide) practical_2380 pr_569 pr_1811
  · exact from_witness (by decide) practical_1632 pr_1319 pr_313
  · exact from_witness (by decide) practical_2940 pr_13 pr_2927
  · exact from_witness (by decide) practical_1496 pr_1459 pr_37
  · exact from_witness (by decide) practical_2730 pr_227 pr_2503
  · exact from_witness (by decide) practical_2220 pr_739 pr_1481

private theorem rows_1481 (n : ℕ) (hl : 1481 ≤ n) (hh : n ≤ 1512) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_2392 pr_569 pr_1823
  · exact from_witness (by decide) practical_2940 pr_23 pr_2917
  · exact from_witness (by decide) practical_1518 pr_1447 pr_71
  · exact from_witness (by decide) practical_2860 pr_107 pr_2753
  · exact from_witness (by decide) practical_1518 pr_1451 pr_67
  · exact from_witness (by decide) practical_2940 pr_31 pr_2909
  · exact from_witness (by decide) practical_2380 pr_593 pr_1787
  · exact from_witness (by decide) practical_2886 pr_89 pr_2797
  · exact from_witness (by decide) practical_2940 pr_37 pr_2903
  · exact from_witness (by decide) practical_1540 pr_1439 pr_101
  · exact from_witness (by decide) practical_2220 pr_761 pr_1459
  · exact from_witness (by decide) practical_2940 pr_43 pr_2897
  · exact from_witness (by decide) practical_1496 pr_1489 pr_7
  · exact from_witness (by decide) practical_2730 pr_257 pr_2473
  · exact from_witness (by decide) practical_1518 pr_1471 pr_47
  · exact from_witness (by decide) practical_2860 pr_131 pr_2729
  · exact from_witness (by decide) practical_2730 pr_263 pr_2467
  · exact from_witness (by decide) practical_2574 pr_421 pr_2153
  · exact from_witness (by decide) practical_2968 pr_29 pr_2939
  · exact from_witness (by decide) practical_1518 pr_1481 pr_37
  · exact from_witness (by decide) practical_2730 pr_271 pr_2459
  · exact from_witness (by decide) practical_1700 pr_1303 pr_397
  · exact from_witness (by decide) practical_2574 pr_431 pr_2143
  · exact from_witness (by decide) practical_2574 pr_433 pr_2141
  · exact from_witness (by decide) practical_2860 pr_149 pr_2711
  · exact from_witness (by decide) practical_2982 pr_29 pr_2953
  · exact from_witness (by decide) practical_2730 pr_283 pr_2447
  · exact from_witness (by decide) practical_2992 pr_23 pr_2969
  · exact from_witness (by decide) practical_2574 pr_443 pr_2131
  · exact from_witness (by decide) practical_2940 pr_79 pr_2861
  · exact from_witness (by decide) practical_2992 pr_29 pr_2963
  · exact from_witness (by decide) practical_2730 pr_293 pr_2437

private theorem rows_1513 (n : ℕ) (hl : 1513 ≤ n) (hh : n ≤ 1544) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_2982 pr_43 pr_2939
  · exact from_witness (by decide) practical_2860 pr_167 pr_2693
  · exact from_witness (by decide) practical_2940 pr_89 pr_2851
  · exact from_witness (by decide) practical_2970 pr_61 pr_2909
  · exact from_witness (by decide) practical_2860 pr_173 pr_2687
  · exact from_witness (by decide) practical_2574 pr_461 pr_2113
  · exact from_witness (by decide) practical_2730 pr_307 pr_2423
  · exact from_witness (by decide) practical_2380 pr_659 pr_1721
  · exact from_witness (by decide) practical_1632 pr_1409 pr_223
  · exact from_witness (by decide) practical_2730 pr_313 pr_2417
  · exact from_witness (by decide) practical_2992 pr_53 pr_2939
  · exact from_witness (by decide) practical_2940 pr_107 pr_2833
  · exact from_witness (by decide) practical_1770 pr_1279 pr_491
  · exact from_witness (by decide) practical_1540 pr_1511 pr_29
  · exact from_witness (by decide) practical_2970 pr_83 pr_2887
  · exact from_witness (by decide) practical_2982 pr_73 pr_2909
  · exact from_witness (by decide) practical_2860 pr_197 pr_2663
  · exact from_witness (by decide) practical_2886 pr_173 pr_2713
  · exact from_witness (by decide) practical_2730 pr_331 pr_2399
  · exact from_witness (by decide) practical_2380 pr_683 pr_1697
  · exact from_witness (by decide) practical_2574 pr_491 pr_2083
  · exact from_witness (by decide) practical_2730 pr_337 pr_2393
  · exact from_witness (by decide) practical_3040 pr_29 pr_3011
  · exact from_witness (by decide) practical_3066 pr_5 pr_3061
  · exact from_witness (by decide) practical_1770 pr_1303 pr_467
  · exact from_witness (by decide) practical_2992 pr_83 pr_2909
  · exact from_witness (by decide) practical_2730 pr_347 pr_2383
  · exact from_witness (by decide) practical_2730 pr_349 pr_2381
  · exact from_witness (by decide) practical_2992 pr_89 pr_2903
  · exact from_witness (by decide) practical_2730 pr_353 pr_2377
  · exact from_witness (by decide) practical_2886 pr_199 pr_2687
  · exact from_witness (by decide) practical_2860 pr_227 pr_2633

private theorem rows_1545 (n : ℕ) (hl : 1545 ≤ n) (hh : n ≤ 1576) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_2730 pr_359 pr_2371
  · exact from_witness (by decide) practical_2940 pr_151 pr_2789
  · exact from_witness (by decide) practical_1600 pr_1493 pr_107
  · exact from_witness (by decide) practical_3066 pr_29 pr_3037
  · exact from_witness (by decide) practical_2970 pr_127 pr_2843
  · exact from_witness (by decide) practical_2860 pr_239 pr_2621
  · exact from_witness (by decide) practical_2400 pr_701 pr_1699
  · exact from_witness (by decide) practical_2730 pr_373 pr_2357
  · exact from_witness (by decide) practical_2992 pr_113 pr_2879
  · exact from_witness (by decide) practical_2970 pr_137 pr_2833
  · exact from_witness (by decide) practical_2730 pr_379 pr_2351
  · exact from_witness (by decide) practical_2860 pr_251 pr_2609
  · exact from_witness (by decide) practical_2730 pr_383 pr_2347
  · exact from_witness (by decide) practical_2886 pr_229 pr_2657
  · exact from_witness (by decide) practical_2968 pr_149 pr_2819
  · exact from_witness (by decide) practical_2730 pr_389 pr_2341
  · exact from_witness (by decide) practical_2970 pr_151 pr_2819
  · exact from_witness (by decide) practical_2380 pr_743 pr_1637
  · exact from_witness (by decide) practical_2886 pr_239 pr_2647
  · exact from_witness (by decide) practical_2730 pr_397 pr_2333
  · exact from_witness (by decide) practical_2860 pr_269 pr_2591
  · exact from_witness (by decide) practical_2940 pr_191 pr_2749
  · exact from_witness (by decide) practical_3066 pr_67 pr_2999
  · exact from_witness (by decide) practical_2968 pr_167 pr_2801
  · exact from_witness (by decide) practical_2970 pr_167 pr_2803
  · exact from_witness (by decide) practical_2940 pr_199 pr_2741
  · exact from_witness (by decide) practical_2860 pr_281 pr_2579
  · exact from_witness (by decide) practical_2970 pr_173 pr_2797
  · exact from_witness (by decide) practical_2574 pr_571 pr_2003
  · exact from_witness (by decide) practical_2968 pr_179 pr_2789
  · exact from_witness (by decide) practical_2730 pr_419 pr_2311
  · exact from_witness (by decide) practical_2730 pr_421 pr_2309

private theorem rows_1577 (n : ℕ) (hl : 1577 ≤ n) (hh : n ≤ 1608) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_2380 pr_773 pr_1607
  · exact from_witness (by decide) practical_2886 pr_269 pr_2617
  · exact from_witness (by decide) practical_3120 pr_37 pr_3083
  · exact from_witness (by decide) practical_2968 pr_191 pr_2777
  · exact from_witness (by decide) practical_2574 pr_587 pr_1987
  · exact from_witness (by decide) practical_2730 pr_433 pr_2297
  · exact from_witness (by decide) practical_2992 pr_173 pr_2819
  · exact from_witness (by decide) practical_2940 pr_227 pr_2713
  · exact from_witness (by decide) practical_2940 pr_229 pr_2711
  · exact from_witness (by decide) practical_2860 pr_311 pr_2549
  · exact from_witness (by decide) practical_2730 pr_443 pr_2287
  · exact from_witness (by decide) practical_3066 pr_109 pr_2957
  · exact from_witness (by decide) practical_2860 pr_317 pr_2543
  · exact from_witness (by decide) practical_2730 pr_449 pr_2281
  · exact from_witness (by decide) practical_2940 pr_241 pr_2699
  · exact from_witness (by decide) practical_2992 pr_191 pr_2801
  · exact from_witness (by decide) practical_1632 pr_1553 pr_79
  · exact from_witness (by decide) practical_2730 pr_457 pr_2273
  · exact from_witness (by decide) practical_2380 pr_809 pr_1571
  · exact from_witness (by decide) practical_2730 pr_461 pr_2269
  · exact from_witness (by decide) practical_2730 pr_463 pr_2267
  · exact from_witness (by decide) practical_2968 pr_227 pr_2741
  · exact from_witness (by decide) practical_2940 pr_257 pr_2683
  · exact from_witness (by decide) practical_2970 pr_229 pr_2741
  · exact from_witness (by decide) practical_2380 pr_821 pr_1559
  · exact from_witness (by decide) practical_2940 pr_263 pr_2677
  · exact from_witness (by decide) practical_3066 pr_139 pr_2927
  · exact from_witness (by decide) practical_2380 pr_827 pr_1553
  · exact from_witness (by decide) practical_2730 pr_479 pr_2251
  · exact from_witness (by decide) practical_2970 pr_241 pr_2729
  · exact from_witness (by decide) practical_2392 pr_821 pr_1571
  · exact from_witness (by decide) practical_3066 pr_149 pr_2917

private theorem rows_1609 (n : ℕ) (hl : 1609 ≤ n) (hh : n ≤ 1640) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_2730 pr_487 pr_2243
  · exact from_witness (by decide) practical_3040 pr_179 pr_2861
  · exact from_witness (by decide) practical_2730 pr_491 pr_2239
  · exact from_witness (by decide) practical_2940 pr_283 pr_2657
  · exact from_witness (by decide) practical_2968 pr_257 pr_2711
  · exact from_witness (by decide) practical_2970 pr_257 pr_2713
  · exact from_witness (by decide) practical_3066 pr_163 pr_2903
  · exact from_witness (by decide) practical_2992 pr_239 pr_2753
  · exact from_witness (by decide) practical_2940 pr_293 pr_2647
  · exact from_witness (by decide) practical_2574 pr_661 pr_1913
  · exact from_witness (by decide) practical_2380 pr_857 pr_1523
  · exact from_witness (by decide) practical_2730 pr_509 pr_2221
  · exact from_witness (by decide) practical_2970 pr_271 pr_2699
  · exact from_witness (by decide) practical_2860 pr_383 pr_2477
  · exact from_witness (by decide) practical_3066 pr_179 pr_2887
  · exact from_witness (by decide) practical_2940 pr_307 pr_2633
  · exact from_witness (by decide) practical_2968 pr_281 pr_2687
  · exact from_witness (by decide) practical_2970 pr_281 pr_2689
  · exact from_witness (by decide) practical_2730 pr_523 pr_2207
  · exact from_witness (by decide) practical_2992 pr_263 pr_2729
  · exact from_witness (by decide) practical_1770 pr_1487 pr_283
  · exact from_witness (by decide) practical_1632 pr_1627 pr_5
  · exact from_witness (by decide) practical_2860 pr_401 pr_2459
  · exact from_witness (by decide) practical_2970 pr_293 pr_2677
  · exact from_witness (by decide) practical_3234 pr_31 pr_3203
  · exact from_witness (by decide) practical_2380 pr_887 pr_1493
  · exact from_witness (by decide) practical_2886 pr_383 pr_2503
  · exact from_witness (by decide) practical_2940 pr_331 pr_2609
  · exact from_witness (by decide) practical_2992 pr_281 pr_2711
  · exact from_witness (by decide) practical_2574 pr_701 pr_1873
  · exact from_witness (by decide) practical_2970 pr_307 pr_2663
  · exact from_witness (by decide) practical_2860 pr_419 pr_2441

private theorem rows_1641 (n : ℕ) (hl : 1641 ≤ n) (hh : n ≤ 1672) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_2970 pr_311 pr_2659
  · exact from_witness (by decide) practical_2970 pr_313 pr_2657
  · exact from_witness (by decide) practical_2992 pr_293 pr_2699
  · exact from_witness (by decide) practical_2940 pr_347 pr_2593
  · exact from_witness (by decide) practical_2940 pr_349 pr_2591
  · exact from_witness (by decide) practical_3040 pr_251 pr_2789
  · exact from_witness (by decide) practical_2982 pr_311 pr_2671
  · exact from_witness (by decide) practical_3066 pr_229 pr_2837
  · exact from_witness (by decide) practical_1700 pr_1597 pr_103
  · exact from_witness (by decide) practical_2730 pr_569 pr_2161
  · exact from_witness (by decide) practical_2574 pr_727 pr_1847
  · exact from_witness (by decide) practical_2860 pr_443 pr_2417
  · exact from_witness (by decide) practical_3234 pr_71 pr_3163
  · exact from_witness (by decide) practical_2730 pr_577 pr_2153
  · exact from_witness (by decide) practical_2860 pr_449 pr_2411
  · exact from_witness (by decide) practical_2220 pr_1091 pr_1129
  · exact from_witness (by decide) practical_3120 pr_193 pr_2927
  · exact from_witness (by decide) practical_2968 pr_347 pr_2621
  · exact from_witness (by decide) practical_2730 pr_587 pr_2143
  · exact from_witness (by decide) practical_2970 pr_349 pr_2621
  · exact from_witness (by decide) practical_2860 pr_461 pr_2399
  · exact from_witness (by decide) practical_2730 pr_593 pr_2137
  · exact from_witness (by decide) practical_2574 pr_751 pr_1823
  · exact from_witness (by decide) practical_2860 pr_467 pr_2393
  · exact from_witness (by decide) practical_2730 pr_599 pr_2131
  · exact from_witness (by decide) practical_2730 pr_601 pr_2129
  · exact from_witness (by decide) practical_2380 pr_953 pr_1427
  · exact from_witness (by decide) practical_3066 pr_269 pr_2797
  · exact from_witness (by decide) practical_2940 pr_397 pr_2543
  · exact from_witness (by decide) practical_2860 pr_479 pr_2381
  · exact from_witness (by decide) practical_2940 pr_401 pr_2539
  · exact from_witness (by decide) practical_3066 pr_277 pr_2789

private theorem rows_1673 (n : ℕ) (hl : 1673 ≤ n) (hh : n ≤ 1704) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_2392 pr_953 pr_1439
  · exact from_witness (by decide) practical_2730 pr_617 pr_2113
  · exact from_witness (by decide) practical_2730 pr_619 pr_2111
  · exact from_witness (by decide) practical_2380 pr_971 pr_1409
  · exact from_witness (by decide) practical_3120 pr_233 pr_2887
  · exact from_witness (by decide) practical_2982 pr_373 pr_2609
  · exact from_witness (by decide) practical_2968 pr_389 pr_2579
  · exact from_witness (by decide) practical_2940 pr_419 pr_2521
  · exact from_witness (by decide) practical_2730 pr_631 pr_2099
  · exact from_witness (by decide) practical_2860 pr_503 pr_2357
  · exact from_witness (by decide) practical_3168 pr_197 pr_2971
  · exact from_witness (by decide) practical_1770 pr_1597 pr_173
  · exact from_witness (by decide) practical_2860 pr_509 pr_2351
  · exact from_witness (by decide) practical_2730 pr_641 pr_2089
  · exact from_witness (by decide) practical_2730 pr_643 pr_2087
  · exact from_witness (by decide) practical_2992 pr_383 pr_2609
  · exact from_witness (by decide) practical_2730 pr_647 pr_2083
  · exact from_witness (by decide) practical_3066 pr_313 pr_2753
  · exact from_witness (by decide) practical_2860 pr_521 pr_2339
  · exact from_witness (by decide) practical_3066 pr_317 pr_2749
  · exact from_witness (by decide) practical_3234 pr_151 pr_3083
  · exact from_witness (by decide) practical_2968 pr_419 pr_2549
  · exact from_witness (by decide) practical_2970 pr_419 pr_2551
  · exact from_witness (by decide) practical_2730 pr_661 pr_2069
  · exact from_witness (by decide) practical_2380 pr_1013 pr_1367
  · exact from_witness (by decide) practical_2574 pr_821 pr_1753
  · exact from_witness (by decide) practical_3120 pr_277 pr_2843
  · exact from_witness (by decide) practical_2380 pr_1019 pr_1361
  · exact from_witness (by decide) practical_2970 pr_431 pr_2539
  · exact from_witness (by decide) practical_2940 pr_463 pr_2477
  · exact from_witness (by decide) practical_3388 pr_17 pr_3371
  · exact from_witness (by decide) practical_2730 pr_677 pr_2053

private theorem rows_1705 (n : ℕ) (hl : 1705 ≤ n) (hh : n ≤ 1736) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_2970 pr_439 pr_2531
  · exact from_witness (by decide) practical_3400 pr_11 pr_3389
  · exact from_witness (by decide) practical_3066 pr_347 pr_2719
  · exact from_witness (by decide) practical_2982 pr_433 pr_2549
  · exact from_witness (by decide) practical_3388 pr_29 pr_3359
  · exact from_witness (by decide) practical_2970 pr_449 pr_2521
  · exact from_witness (by decide) practical_2730 pr_691 pr_2039
  · exact from_witness (by decide) practical_2860 pr_563 pr_2297
  · exact from_witness (by decide) practical_3066 pr_359 pr_2707
  · exact from_witness (by decide) practical_2574 pr_853 pr_1721
  · exact from_witness (by decide) practical_3388 pr_41 pr_3347
  · exact from_witness (by decide) practical_2730 pr_701 pr_2029
  · exact from_witness (by decide) practical_3066 pr_367 pr_2699
  · exact from_witness (by decide) practical_2992 pr_443 pr_2549
  · exact from_witness (by decide) practical_2970 pr_467 pr_2503
  · exact from_witness (by decide) practical_2940 pr_499 pr_2441
  · exact from_witness (by decide) practical_2380 pr_1061 pr_1319
  · exact from_witness (by decide) practical_2940 pr_503 pr_2437
  · exact from_witness (by decide) practical_3066 pr_379 pr_2687
  · exact from_witness (by decide) practical_2860 pr_587 pr_2273
  · exact from_witness (by decide) practical_2730 pr_719 pr_2011
  · exact from_witness (by decide) practical_2574 pr_877 pr_1697
  · exact from_witness (by decide) practical_2860 pr_593 pr_2267
  · exact from_witness (by decide) practical_3066 pr_389 pr_2677
  · exact from_witness (by decide) practical_2730 pr_727 pr_2003
  · exact from_witness (by decide) practical_2968 pr_491 pr_2477
  · exact from_witness (by decide) practical_2982 pr_479 pr_2503
  · exact from_witness (by decide) practical_2730 pr_733 pr_1997
  · exact from_witness (by decide) practical_3392 pr_73 pr_3319
  · exact from_witness (by decide) practical_3234 pr_233 pr_3001
  · exact from_witness (by decide) practical_1770 pr_1699 pr_71
  · exact from_witness (by decide) practical_2380 pr_1091 pr_1289

private theorem rows_1737 (n : ℕ) (hl : 1737 ≤ n) (hh : n ≤ 1768) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_2730 pr_743 pr_1987
  · exact from_witness (by decide) practical_3066 pr_409 pr_2657
  · exact from_witness (by decide) practical_2860 pr_617 pr_2243
  · exact from_witness (by decide) practical_2886 pr_593 pr_2293
  · exact from_witness (by decide) practical_2730 pr_751 pr_1979
  · exact from_witness (by decide) practical_2380 pr_1103 pr_1277
  · exact from_witness (by decide) practical_3066 pr_419 pr_2647
  · exact from_witness (by decide) practical_2730 pr_757 pr_1973
  · exact from_witness (by decide) practical_2968 pr_521 pr_2447
  · exact from_witness (by decide) practical_2982 pr_509 pr_2473
  · exact from_witness (by decide) practical_2970 pr_523 pr_2447
  · exact from_witness (by decide) practical_2392 pr_1103 pr_1289
  · exact from_witness (by decide) practical_2940 pr_557 pr_2383
  · exact from_witness (by decide) practical_3066 pr_433 pr_2633
  · exact from_witness (by decide) practical_3040 pr_461 pr_2579
  · exact from_witness (by decide) practical_2940 pr_563 pr_2377
  · exact from_witness (by decide) practical_3234 pr_271 pr_2963
  · exact from_witness (by decide) practical_2860 pr_647 pr_2213
  · exact from_witness (by decide) practical_2940 pr_569 pr_2371
  · exact from_witness (by decide) practical_2574 pr_937 pr_1637
  · exact from_witness (by decide) practical_2860 pr_653 pr_2207
  · exact from_witness (by decide) practical_3066 pr_449 pr_2617
  · exact from_witness (by decide) practical_2970 pr_547 pr_2423
  · exact from_witness (by decide) practical_3388 pr_131 pr_3257
  · exact from_witness (by decide) practical_2574 pr_947 pr_1627
  · exact from_witness (by decide) practical_3066 pr_457 pr_2609
  · exact from_witness (by decide) practical_2968 pr_557 pr_2411
  · exact from_witness (by decide) practical_2730 pr_797 pr_1933
  · exact from_witness (by decide) practical_2886 pr_643 pr_2243
  · exact from_witness (by decide) practical_2380 pr_1151 pr_1229
  · exact from_witness (by decide) practical_2940 pr_593 pr_2347
  · exact from_witness (by decide) practical_3186 pr_349 pr_2837

private theorem rows_1769 (n : ℕ) (hl : 1769 ≤ n) (hh : n ≤ 1800) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_2968 pr_569 pr_2399
  · exact from_witness (by decide) practical_2940 pr_599 pr_2341
  · exact from_witness (by decide) practical_2940 pr_601 pr_2339
  · exact from_witness (by decide) practical_2380 pr_1163 pr_1217
  · exact from_witness (by decide) practical_3024 pr_521 pr_2503
  · exact from_witness (by decide) practical_2940 pr_607 pr_2333
  · exact from_witness (by decide) practical_3040 pr_509 pr_2531
  · exact from_witness (by decide) practical_2574 pr_977 pr_1597
  · exact from_witness (by decide) practical_2730 pr_823 pr_1907
  · exact from_witness (by decide) practical_2968 pr_587 pr_2381
  · exact from_witness (by decide) practical_2970 pr_587 pr_2383
  · exact from_witness (by decide) practical_2730 pr_829 pr_1901
  · exact from_witness (by decide) practical_2992 pr_569 pr_2423
  · exact from_witness (by decide) practical_2970 pr_593 pr_2377
  · exact from_witness (by decide) practical_2574 pr_991 pr_1583
  · exact from_witness (by decide) practical_2380 pr_1187 pr_1193
  · exact from_witness (by decide) practical_2970 pr_599 pr_2371
  · exact from_witness (by decide) practical_2940 pr_631 pr_2309
  · exact from_witness (by decide) practical_2380 pr_1193 pr_1187
  · exact from_witness (by decide) practical_3066 pr_509 pr_2557
  · exact from_witness (by decide) practical_3120 pr_457 pr_2663
  · exact from_witness (by decide) practical_2860 pr_719 pr_2141
  · exact from_witness (by decide) practical_3234 pr_347 pr_2887
  · exact from_witness (by decide) practical_2730 pr_853 pr_1877
  · exact from_witness (by decide) practical_2992 pr_593 pr_2399
  · exact from_witness (by decide) practical_2730 pr_857 pr_1873
  · exact from_witness (by decide) practical_2730 pr_859 pr_1871
  · exact from_witness (by decide) practical_2992 pr_599 pr_2393
  · exact from_witness (by decide) practical_2730 pr_863 pr_1867
  · exact from_witness (by decide) practical_2574 pr_1021 pr_1553
  · exact from_witness (by decide) practical_2380 pr_1217 pr_1163
  · exact from_witness (by decide) practical_2940 pr_659 pr_2281

private theorem rows_1801 (n : ℕ) (hl : 1801 ≤ n) (hh : n ≤ 1832) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_2970 pr_631 pr_2339
  · exact from_witness (by decide) practical_3040 pr_563 pr_2477
  · exact from_witness (by decide) practical_2574 pr_1031 pr_1543
  · exact from_witness (by decide) practical_3234 pr_373 pr_2861
  · exact from_witness (by decide) practical_2380 pr_1229 pr_1151
  · exact from_witness (by decide) practical_3024 pr_587 pr_2437
  · exact from_witness (by decide) practical_2730 pr_883 pr_1847
  · exact from_witness (by decide) practical_3392 pr_223 pr_3169
  · exact from_witness (by decide) practical_3234 pr_383 pr_2851
  · exact from_witness (by decide) practical_2886 pr_733 pr_2153
  · exact from_witness (by decide) practical_2860 pr_761 pr_2099
  · exact from_witness (by decide) practical_3120 pr_503 pr_2617
  · exact from_witness (by decide) practical_2574 pr_1051 pr_1523
  · exact from_witness (by decide) practical_2968 pr_659 pr_2309
  · exact from_witness (by decide) practical_2970 pr_659 pr_2311
  · exact from_witness (by decide) practical_2970 pr_661 pr_2309
  · exact from_witness (by decide) practical_2860 pr_773 pr_2087
  · exact from_witness (by decide) practical_3234 pr_401 pr_2833
  · exact from_witness (by decide) practical_2730 pr_907 pr_1823
  · exact from_witness (by decide) practical_3040 pr_599 pr_2441
  · exact from_witness (by decide) practical_2940 pr_701 pr_2239
  · exact from_witness (by decide) practical_2970 pr_673 pr_2297
  · exact from_witness (by decide) practical_2992 pr_653 pr_2339
  · exact from_witness (by decide) practical_2970 pr_677 pr_2293
  · exact from_witness (by decide) practical_2730 pr_919 pr_1811
  · exact from_witness (by decide) practical_2992 pr_659 pr_2333
  · exact from_witness (by decide) practical_2970 pr_683 pr_2287
  · exact from_witness (by decide) practical_2982 pr_673 pr_2309
  · exact from_witness (by decide) practical_2860 pr_797 pr_2063
  · exact from_witness (by decide) practical_2730 pr_929 pr_1801
  · exact from_witness (by decide) practical_2574 pr_1087 pr_1487
  · exact from_witness (by decide) practical_2380 pr_1283 pr_1097

private theorem rows_1833 (n : ℕ) (hl : 1833 ≤ n) (hh : n ≤ 1864) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_3066 pr_599 pr_2467
  · exact from_witness (by decide) practical_2940 pr_727 pr_2213
  · exact from_witness (by decide) practical_2380 pr_1289 pr_1091
  · exact from_witness (by decide) practical_2730 pr_941 pr_1789
  · exact from_witness (by decide) practical_2940 pr_733 pr_2207
  · exact from_witness (by decide) practical_2992 pr_683 pr_2309
  · exact from_witness (by decide) practical_2730 pr_947 pr_1783
  · exact from_witness (by decide) practical_2220 pr_1459 pr_761
  · exact from_witness (by decide) practical_2860 pr_821 pr_2039
  · exact from_witness (by decide) practical_2730 pr_953 pr_1777
  · exact from_witness (by decide) practical_3066 pr_619 pr_2447
  · exact from_witness (by decide) practical_3040 pr_647 pr_2393
  · exact from_witness (by decide) practical_2970 pr_719 pr_2251
  · exact from_witness (by decide) practical_3234 pr_457 pr_2777
  · exact from_witness (by decide) practical_2392 pr_1301 pr_1091
  · exact from_witness (by decide) practical_3186 pr_509 pr_2677
  · exact from_witness (by decide) practical_2970 pr_727 pr_2243
  · exact from_witness (by decide) practical_2380 pr_1319 pr_1061
  · exact from_witness (by decide) practical_2730 pr_971 pr_1759
  · exact from_witness (by decide) practical_2970 pr_733 pr_2237
  · exact from_witness (by decide) practical_3608 pr_97 pr_3511
  · exact from_witness (by decide) practical_2730 pr_977 pr_1753
  · exact from_witness (by decide) practical_3066 pr_643 pr_2423
  · exact from_witness (by decide) practical_2992 pr_719 pr_2273
  · exact from_witness (by decide) practical_2730 pr_983 pr_1747
  · exact from_witness (by decide) practical_3552 pr_163 pr_3389
  · exact from_witness (by decide) practical_2860 pr_857 pr_2003
  · exact from_witness (by decide) practical_3120 pr_599 pr_2521
  · exact from_witness (by decide) practical_2982 pr_739 pr_2243
  · exact from_witness (by decide) practical_2860 pr_863 pr_1997
  · exact from_witness (by decide) practical_2574 pr_1151 pr_1423
  · exact from_witness (by decide) practical_2730 pr_997 pr_1733

private theorem rows_1865 (n : ℕ) (hl : 1865 ≤ n) (hh : n ≤ 1896) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_2968 pr_761 pr_2207
  · exact from_witness (by decide) practical_2220 pr_1511 pr_709
  · exact from_witness (by decide) practical_3552 pr_181 pr_3371
  · exact from_witness (by decide) practical_3388 pr_347 pr_3041
  · exact from_witness (by decide) practical_2940 pr_797 pr_2143
  · exact from_witness (by decide) practical_2730 pr_1009 pr_1721
  · exact from_witness (by decide) practical_2860 pr_881 pr_1979
  · exact from_witness (by decide) practical_3066 pr_677 pr_2389
  · exact from_witness (by decide) practical_2886 pr_859 pr_2027
  · exact from_witness (by decide) practical_2860 pr_887 pr_1973
  · exact from_witness (by decide) practical_2940 pr_809 pr_2131
  · exact from_witness (by decide) practical_2730 pr_1021 pr_1709
  · exact from_witness (by decide) practical_2392 pr_1361 pr_1031
  · exact from_witness (by decide) practical_3234 pr_521 pr_2713
  · exact from_witness (by decide) practical_3234 pr_523 pr_2711
  · exact from_witness (by decide) practical_3400 pr_359 pr_3041
  · exact from_witness (by decide) practical_2730 pr_1031 pr_1699
  · exact from_witness (by decide) practical_2730 pr_1033 pr_1697
  · exact from_witness (by decide) practical_2392 pr_1373 pr_1019
  · exact from_witness (by decide) practical_2940 pr_827 pr_2113
  · exact from_witness (by decide) practical_2940 pr_829 pr_2111
  · exact from_witness (by decide) practical_2860 pr_911 pr_1949
  · exact from_witness (by decide) practical_2886 pr_887 pr_1999
  · exact from_witness (by decide) practical_3066 pr_709 pr_2357
  · exact from_witness (by decide) practical_3388 pr_389 pr_2999
  · exact from_witness (by decide) practical_2970 pr_809 pr_2161
  · exact from_witness (by decide) practical_3234 pr_547 pr_2687
  · exact from_witness (by decide) practical_3040 pr_743 pr_2297
  · exact from_witness (by decide) practical_3066 pr_719 pr_2347
  · exact from_witness (by decide) practical_2574 pr_1213 pr_1361
  · exact from_witness (by decide) practical_2860 pr_929 pr_1931
  · exact from_witness (by decide) practical_2730 pr_1061 pr_1669

private theorem rows_1897 (n : ℕ) (hl : 1897 ≤ n) (hh : n ≤ 1928) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_2730 pr_1063 pr_1667
  · exact from_witness (by decide) practical_2968 pr_827 pr_2141
  · exact from_witness (by decide) practical_2940 pr_857 pr_2083
  · exact from_witness (by decide) practical_2940 pr_859 pr_2081
  · exact from_witness (by decide) practical_3400 pr_401 pr_2999
  · exact from_witness (by decide) practical_3120 pr_683 pr_2437
  · exact from_witness (by decide) practical_3234 pr_571 pr_2663
  · exact from_witness (by decide) practical_2860 pr_947 pr_1913
  · exact from_witness (by decide) practical_2970 pr_839 pr_2131
  · exact from_witness (by decide) practical_3234 pr_577 pr_2657
  · exact from_witness (by decide) practical_2860 pr_953 pr_1907
  · exact from_witness (by decide) practical_3168 pr_647 pr_2521
  · exact from_witness (by decide) practical_2940 pr_877 pr_2063
  · exact from_witness (by decide) practical_2380 pr_1439 pr_941
  · exact from_witness (by decide) practical_3234 pr_587 pr_2647
  · exact from_witness (by decide) practical_2730 pr_1093 pr_1637
  · exact from_witness (by decide) practical_2968 pr_857 pr_2111
  · exact from_witness (by decide) practical_2940 pr_887 pr_2053
  · exact from_witness (by decide) practical_2970 pr_859 pr_2111
  · exact from_witness (by decide) practical_2860 pr_971 pr_1889
  · exact from_witness (by decide) practical_2730 pr_1103 pr_1627
  · exact from_witness (by decide) practical_3066 pr_769 pr_2297
  · exact from_witness (by decide) practical_3040 pr_797 pr_2243
  · exact from_witness (by decide) practical_2730 pr_1109 pr_1621
  · exact from_witness (by decide) practical_2220 pr_1621 pr_599
  · exact from_witness (by decide) practical_2860 pr_983 pr_1877
  · exact from_witness (by decide) practical_3552 pr_293 pr_3259
  · exact from_witness (by decide) practical_2730 pr_1117 pr_1613
  · exact from_witness (by decide) practical_2968 pr_881 pr_2087
  · exact from_witness (by decide) practical_2940 pr_911 pr_2029
  · exact from_witness (by decide) practical_2730 pr_1123 pr_1607
  · exact from_witness (by decide) practical_2992 pr_863 pr_2129

private theorem rows_1929 (n : ℕ) (hl : 1929 ≤ n) (hh : n ≤ 1960) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_2970 pr_887 pr_2083
  · exact from_witness (by decide) practical_2730 pr_1129 pr_1601
  · exact from_witness (by decide) practical_3400 pr_461 pr_2939
  · exact from_witness (by decide) practical_3066 pr_797 pr_2269
  · exact from_witness (by decide) practical_2574 pr_1291 pr_1283
  · exact from_witness (by decide) practical_3040 pr_827 pr_2213
  · exact from_witness (by decide) practical_2940 pr_929 pr_2011
  · exact from_witness (by decide) practical_2574 pr_1297 pr_1277
  · exact from_witness (by decide) practical_2860 pr_1013 pr_1847
  · exact from_witness (by decide) practical_3234 pr_641 pr_2593
  · exact from_witness (by decide) practical_2940 pr_937 pr_2003
  · exact from_witness (by decide) practical_2380 pr_1499 pr_881
  · exact from_witness (by decide) practical_2730 pr_1151 pr_1579
  · exact from_witness (by decide) practical_2886 pr_997 pr_1889
  · exact from_witness (by decide) practical_3608 pr_277 pr_3331
  · exact from_witness (by decide) practical_2940 pr_947 pr_1993
  · exact from_witness (by decide) practical_3066 pr_823 pr_2243
  · exact from_witness (by decide) practical_3400 pr_491 pr_2909
  · exact from_witness (by decide) practical_2730 pr_1163 pr_1567
  · exact from_witness (by decide) practical_3066 pr_829 pr_2237
  · exact from_witness (by decide) practical_2968 pr_929 pr_2039
  · exact from_witness (by decide) practical_2886 pr_1013 pr_1873
  · exact from_witness (by decide) practical_2730 pr_1171 pr_1559
  · exact from_witness (by decide) practical_2380 pr_1523 pr_857
  · exact from_witness (by decide) practical_2886 pr_1019 pr_1867
  · exact from_witness (by decide) practical_2940 pr_967 pr_1973
  · exact from_witness (by decide) practical_2860 pr_1049 pr_1811
  · exact from_witness (by decide) practical_2730 pr_1181 pr_1549
  · exact from_witness (by decide) practical_3186 pr_727 pr_2459
  · exact from_witness (by decide) practical_3608 pr_307 pr_3301
  · exact from_witness (by decide) practical_2730 pr_1187 pr_1543
  · exact from_witness (by decide) practical_3066 pr_853 pr_2213

private theorem rows_1961 (n : ℕ) (hl : 1961 ≤ n) (hh : n ≤ 1992) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_2992 pr_929 pr_2063
  · exact from_witness (by decide) practical_2970 pr_953 pr_2017
  · exact from_witness (by decide) practical_3066 pr_859 pr_2207
  · exact from_witness (by decide) practical_3040 pr_887 pr_2153
  · exact from_witness (by decide) practical_3066 pr_863 pr_2203
  · exact from_witness (by decide) practical_2940 pr_991 pr_1949
  · exact from_witness (by decide) practical_2380 pr_1553 pr_827
  · exact from_witness (by decide) practical_2574 pr_1361 pr_1213
  · exact from_witness (by decide) practical_2970 pr_967 pr_2003
  · exact from_witness (by decide) practical_2380 pr_1559 pr_821
  · exact from_witness (by decide) practical_2970 pr_971 pr_1999
  · exact from_witness (by decide) practical_3120 pr_823 pr_2297
  · exact from_witness (by decide) practical_2992 pr_953 pr_2039
  · exact from_witness (by decide) practical_2970 pr_977 pr_1993
  · exact from_witness (by decide) practical_2940 pr_1009 pr_1931
  · exact from_witness (by decide) practical_2380 pr_1571 pr_809
  · exact from_witness (by decide) practical_2970 pr_983 pr_1987
  · exact from_witness (by decide) practical_2574 pr_1381 pr_1193
  · exact from_witness (by decide) practical_3388 pr_569 pr_2819
  · exact from_witness (by decide) practical_3120 pr_839 pr_2281
  · exact from_witness (by decide) practical_2730 pr_1231 pr_1499
  · exact from_witness (by decide) practical_2380 pr_1583 pr_797
  · exact from_witness (by decide) practical_2982 pr_983 pr_1999
  · exact from_witness (by decide) practical_2730 pr_1237 pr_1493
  · exact from_witness (by decide) practical_3040 pr_929 pr_2111
  · exact from_witness (by decide) practical_2400 pr_1571 pr_829
  · exact from_witness (by decide) practical_2940 pr_1033 pr_1907
  · exact from_witness (by decide) practical_3388 pr_587 pr_2801
  · exact from_witness (by decide) practical_3180 pr_797 pr_2383
  · exact from_witness (by decide) practical_2730 pr_1249 pr_1481
  · exact from_witness (by decide) practical_3040 pr_941 pr_2099
  · exact from_witness (by decide) practical_2886 pr_1097 pr_1789

private theorem rows_1993 (n : ℕ) (hl : 1993 ≤ n) (hh : n ≤ 2024) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_3552 pr_433 pr_3119
  · exact from_witness (by decide) practical_2380 pr_1607 pr_773
  · exact from_witness (by decide) practical_2730 pr_1259 pr_1471
  · exact from_witness (by decide) practical_2940 pr_1051 pr_1889
  · exact from_witness (by decide) practical_3040 pr_953 pr_2087
  · exact from_witness (by decide) practical_3066 pr_929 pr_2137
  · exact from_witness (by decide) practical_2574 pr_1423 pr_1151
  · exact from_witness (by decide) practical_2380 pr_1619 pr_761
  · exact from_witness (by decide) practical_2940 pr_1061 pr_1879
  · exact from_witness (by decide) practical_2940 pr_1063 pr_1877
  · exact from_witness (by decide) practical_2992 pr_1013 pr_1979
  · exact from_witness (by decide) practical_2730 pr_1277 pr_1453
  · exact from_witness (by decide) practical_2730 pr_1279 pr_1451
  · exact from_witness (by decide) practical_2860 pr_1151 pr_1709
  · exact from_witness (by decide) practical_2730 pr_1283 pr_1447
  · exact from_witness (by decide) practical_2982 pr_1033 pr_1949
  · exact from_witness (by decide) practical_2380 pr_1637 pr_743
  · exact from_witness (by decide) practical_3066 pr_953 pr_2113
  · exact from_witness (by decide) practical_2730 pr_1291 pr_1439
  · exact from_witness (by decide) practical_2860 pr_1163 pr_1697
  · exact from_witness (by decide) practical_2574 pr_1451 pr_1123
  · exact from_witness (by decide) practical_2730 pr_1297 pr_1433
  · exact from_witness (by decide) practical_2968 pr_1061 pr_1907
  · exact from_witness (by decide) practical_2730 pr_1301 pr_1429
  · exact from_witness (by decide) practical_2730 pr_1303 pr_1427
  · exact from_witness (by decide) practical_3388 pr_647 pr_2741
  · exact from_witness (by decide) practical_2730 pr_1307 pr_1423
  · exact from_witness (by decide) practical_2970 pr_1069 pr_1901
  · exact from_witness (by decide) practical_3380 pr_661 pr_2719
  · exact from_witness (by decide) practical_3066 pr_977 pr_2089
  · exact from_witness (by decide) practical_2574 pr_1471 pr_1103
  · exact from_witness (by decide) practical_3388 pr_659 pr_2729

private theorem rows_2025 (n : ℕ) (hl : 2025 ≤ n) (hh : n ≤ 2056) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_2940 pr_1109 pr_1831
  · exact from_witness (by decide) practical_2730 pr_1321 pr_1409
  · exact from_witness (by decide) practical_2860 pr_1193 pr_1667
  · exact from_witness (by decide) practical_2574 pr_1481 pr_1093
  · exact from_witness (by decide) practical_2940 pr_1117 pr_1823
  · exact from_witness (by decide) practical_2968 pr_1091 pr_1877
  · exact from_witness (by decide) practical_2970 pr_1091 pr_1879
  · exact from_witness (by decide) practical_2970 pr_1093 pr_1877
  · exact from_witness (by decide) practical_2968 pr_1097 pr_1871
  · exact from_witness (by decide) practical_2970 pr_1097 pr_1873
  · exact from_witness (by decide) practical_2940 pr_1129 pr_1811
  · exact from_witness (by decide) practical_3380 pr_691 pr_2689
  · exact from_witness (by decide) practical_2970 pr_1103 pr_1867
  · exact from_witness (by decide) practical_2982 pr_1093 pr_1889
  · exact from_witness (by decide) practical_2380 pr_1697 pr_683
  · exact from_witness (by decide) practical_2970 pr_1109 pr_1861
  · exact from_witness (by decide) practical_2220 pr_1861 pr_359
  · exact from_witness (by decide) practical_2860 pr_1223 pr_1637
  · exact from_witness (by decide) practical_2574 pr_1511 pr_1063
  · exact from_witness (by decide) practical_3234 pr_853 pr_2381
  · exact from_witness (by decide) practical_3388 pr_701 pr_2687
  · exact from_witness (by decide) practical_2940 pr_1151 pr_1789
  · exact from_witness (by decide) practical_2940 pr_1153 pr_1787
  · exact from_witness (by decide) practical_2992 pr_1103 pr_1889
  · exact from_witness (by decide) practical_2574 pr_1523 pr_1051
  · exact from_witness (by decide) practical_2400 pr_1699 pr_701
  · exact from_witness (by decide) practical_2380 pr_1721 pr_659
  · exact from_witness (by decide) practical_2940 pr_1163 pr_1777
  · exact from_witness (by decide) practical_3066 pr_1039 pr_2027
  · exact from_witness (by decide) practical_3608 pr_499 pr_3109
  · exact from_witness (by decide) practical_2886 pr_1223 pr_1663
  · exact from_witness (by decide) practical_3234 pr_877 pr_2357

private theorem rows_2057 (n : ℕ) (hl : 2057 ≤ n) (hh : n ≤ 2088) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_2380 pr_1733 pr_647
  · exact from_witness (by decide) practical_3066 pr_1049 pr_2017
  · exact from_witness (by decide) practical_2574 pr_1543 pr_1031
  · exact from_witness (by decide) practical_2860 pr_1259 pr_1601
  · exact from_witness (by decide) practical_2940 pr_1181 pr_1759
  · exact from_witness (by decide) practical_2400 pr_1723 pr_677
  · exact from_witness (by decide) practical_2392 pr_1733 pr_659
  · exact from_witness (by decide) practical_2940 pr_1187 pr_1753
  · exact from_witness (by decide) practical_3066 pr_1063 pr_2003
  · exact from_witness (by decide) practical_3040 pr_1091 pr_1949
  · exact from_witness (by decide) practical_2940 pr_1193 pr_1747
  · exact from_witness (by decide) practical_3066 pr_1069 pr_1997
  · exact from_witness (by decide) practical_2860 pr_1277 pr_1583
  · exact from_witness (by decide) practical_2730 pr_1409 pr_1321
  · exact from_witness (by decide) practical_3120 pr_1021 pr_2099
  · exact from_witness (by decide) practical_3400 pr_743 pr_2657
  · exact from_witness (by decide) practical_2886 pr_1259 pr_1627
  · exact from_witness (by decide) practical_2400 pr_1747 pr_653
  · exact from_witness (by decide) practical_2860 pr_1289 pr_1571
  · exact from_witness (by decide) practical_2970 pr_1181 pr_1789
  · exact from_witness (by decide) practical_2730 pr_1423 pr_1307
  · exact from_witness (by decide) practical_3608 pr_547 pr_3061
  · exact from_witness (by decide) practical_2730 pr_1427 pr_1303
  · exact from_witness (by decide) practical_2730 pr_1429 pr_1301
  · exact from_witness (by decide) practical_2860 pr_1301 pr_1559
  · exact from_witness (by decide) practical_2730 pr_1433 pr_1297
  · exact from_witness (by decide) practical_2886 pr_1279 pr_1607
  · exact from_witness (by decide) practical_2860 pr_1307 pr_1553
  · exact from_witness (by decide) practical_2730 pr_1439 pr_1291
  · exact from_witness (by decide) practical_2940 pr_1231 pr_1709
  · exact from_witness (by decide) practical_2992 pr_1181 pr_1811
  · exact from_witness (by decide) practical_3234 pr_941 pr_2293

private theorem rows_2089 (n : ℕ) (hl : 2089 ≤ n) (hh : n ≤ 2120) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_2730 pr_1447 pr_1283
  · exact from_witness (by decide) practical_3608 pr_571 pr_3037
  · exact from_witness (by decide) practical_2730 pr_1451 pr_1279
  · exact from_witness (by decide) practical_2730 pr_1453 pr_1277
  · exact from_witness (by decide) practical_3388 pr_797 pr_2591
  · exact from_witness (by decide) practical_2970 pr_1217 pr_1753
  · exact from_witness (by decide) practical_2886 pr_1303 pr_1583
  · exact from_witness (by decide) practical_2380 pr_1811 pr_569
  · exact from_witness (by decide) practical_2970 pr_1223 pr_1747
  · exact from_witness (by decide) practical_2574 pr_1621 pr_953
  · exact from_witness (by decide) practical_3388 pr_809 pr_2579
  · exact from_witness (by decide) practical_2970 pr_1229 pr_1741
  · exact from_witness (by decide) practical_2730 pr_1471 pr_1259
  · exact from_witness (by decide) practical_2380 pr_1823 pr_557
  · exact from_witness (by decide) practical_2886 pr_1319 pr_1567
  · exact from_witness (by decide) practical_2970 pr_1237 pr_1733
  · exact from_witness (by decide) practical_3400 pr_809 pr_2591
  · exact from_witness (by decide) practical_2730 pr_1481 pr_1249
  · exact from_witness (by decide) practical_2886 pr_1327 pr_1559
  · exact from_witness (by decide) practical_2392 pr_1823 pr_569
  · exact from_witness (by decide) practical_2940 pr_1277 pr_1663
  · exact from_witness (by decide) practical_2970 pr_1249 pr_1721
  · exact from_witness (by decide) practical_2860 pr_1361 pr_1499
  · exact from_witness (by decide) practical_2730 pr_1493 pr_1237
  · exact from_witness (by decide) practical_3234 pr_991 pr_2243
  · exact from_witness (by decide) practical_2860 pr_1367 pr_1493
  · exact from_witness (by decide) practical_2730 pr_1499 pr_1231
  · exact from_witness (by decide) practical_3234 pr_997 pr_2237
  · exact from_witness (by decide) practical_2860 pr_1373 pr_1487
  · exact from_witness (by decide) practical_3186 pr_1049 pr_2137
  · exact from_witness (by decide) practical_2574 pr_1663 pr_911
  · exact from_witness (by decide) practical_3380 pr_859 pr_2521

private theorem rows_2121 (n : ℕ) (hl : 2121 ≤ n) (hh : n ≤ 2152) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_2574 pr_1667 pr_907
  · exact from_witness (by decide) practical_2940 pr_1303 pr_1637
  · exact from_witness (by decide) practical_3388 pr_857 pr_2531
  · exact from_witness (by decide) practical_2970 pr_1277 pr_1693
  · exact from_witness (by decide) practical_2220 pr_2029 pr_191
  · exact from_witness (by decide) practical_2380 pr_1871 pr_509
  · exact from_witness (by decide) practical_3066 pr_1187 pr_1879
  · exact from_witness (by decide) practical_3234 pr_1021 pr_2213
  · exact from_witness (by decide) practical_2380 pr_1877 pr_503
  · exact from_witness (by decide) practical_2940 pr_1319 pr_1621
  · exact from_witness (by decide) practical_2940 pr_1321 pr_1619
  · exact from_witness (by decide) practical_2392 pr_1871 pr_521
  · exact from_witness (by decide) practical_3234 pr_1031 pr_2203
  · exact from_witness (by decide) practical_2940 pr_1327 pr_1613
  · exact from_witness (by decide) practical_2860 pr_1409 pr_1451
  · exact from_witness (by decide) practical_2970 pr_1301 pr_1669
  · exact from_witness (by decide) practical_2730 pr_1543 pr_1187
  · exact from_witness (by decide) practical_2992 pr_1283 pr_1709
  · exact from_witness (by decide) practical_2970 pr_1307 pr_1663
  · exact from_witness (by decide) practical_2730 pr_1549 pr_1181
  · exact from_witness (by decide) practical_2380 pr_1901 pr_479
  · exact from_witness (by decide) practical_2220 pr_2063 pr_157
  · exact from_witness (by decide) practical_2886 pr_1399 pr_1487
  · exact from_witness (by decide) practical_2860 pr_1427 pr_1433
  · exact from_witness (by decide) practical_2730 pr_1559 pr_1171
  · exact from_witness (by decide) practical_3120 pr_1171 pr_1949
  · exact from_witness (by decide) practical_2860 pr_1433 pr_1427
  · exact from_witness (by decide) practical_2574 pr_1721 pr_853
  · exact from_witness (by decide) practical_2730 pr_1567 pr_1163
  · exact from_witness (by decide) practical_3388 pr_911 pr_2477
  · exact from_witness (by decide) practical_2940 pr_1361 pr_1579
  · exact from_witness (by decide) practical_2220 pr_2083 pr_137

private theorem rows_2153 (n : ℕ) (hl : 2153 ≤ n) (hh : n ≤ 2184) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_2392 pr_1913 pr_479
  · exact from_witness (by decide) practical_3120 pr_1187 pr_1933
  · exact from_witness (by decide) practical_2730 pr_1579 pr_1151
  · exact from_witness (by decide) practical_2860 pr_1451 pr_1409
  · exact from_witness (by decide) practical_2940 pr_1373 pr_1567
  · exact from_witness (by decide) practical_3024 pr_1291 pr_1733
  · exact from_witness (by decide) practical_3388 pr_929 pr_2459
  · exact from_witness (by decide) practical_2886 pr_1433 pr_1453
  · exact from_witness (by decide) practical_2940 pr_1381 pr_1559
  · exact from_witness (by decide) practical_2392 pr_1931 pr_461
  · exact from_witness (by decide) practical_3234 pr_1091 pr_2143
  · exact from_witness (by decide) practical_2574 pr_1753 pr_821
  · exact from_witness (by decide) practical_2380 pr_1949 pr_431
  · exact from_witness (by decide) practical_2730 pr_1601 pr_1129
  · exact from_witness (by decide) practical_2886 pr_1447 pr_1439
  · exact from_witness (by decide) practical_2968 pr_1367 pr_1601
  · exact from_witness (by decide) practical_2730 pr_1607 pr_1123
  · exact from_witness (by decide) practical_2886 pr_1453 pr_1433
  · exact from_witness (by decide) practical_3400 pr_941 pr_2459
  · exact from_witness (by decide) practical_2730 pr_1613 pr_1117
  · exact from_witness (by decide) practical_3066 pr_1279 pr_1787
  · exact from_witness (by decide) practical_2860 pr_1487 pr_1373
  · exact from_witness (by decide) practical_2940 pr_1409 pr_1531
  · exact from_witness (by decide) practical_2730 pr_1621 pr_1109
  · exact from_witness (by decide) practical_2860 pr_1493 pr_1367
  · exact from_witness (by decide) practical_3066 pr_1289 pr_1777
  · exact from_witness (by decide) practical_2730 pr_1627 pr_1103
  · exact from_witness (by decide) practical_2860 pr_1499 pr_1361
  · exact from_witness (by decide) practical_2574 pr_1787 pr_787
  · exact from_witness (by decide) practical_2982 pr_1381 pr_1601
  · exact from_witness (by decide) practical_2992 pr_1373 pr_1619
  · exact from_witness (by decide) practical_2730 pr_1637 pr_1093

private theorem rows_2185 (n : ℕ) (hl : 2185 ≤ n) (hh : n ≤ 2216) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_2940 pr_1429 pr_1511
  · exact from_witness (by decide) practical_3380 pr_991 pr_2389
  · exact from_witness (by decide) practical_3066 pr_1307 pr_1759
  · exact from_witness (by decide) practical_2574 pr_1801 pr_773
  · exact from_witness (by decide) practical_2380 pr_1997 pr_383
  · exact from_witness (by decide) practical_3120 pr_1259 pr_1861
  · exact from_witness (by decide) practical_2982 pr_1399 pr_1583
  · exact from_witness (by decide) practical_3400 pr_983 pr_2417
  · exact from_witness (by decide) practical_3066 pr_1319 pr_1747
  · exact from_witness (by decide) practical_2940 pr_1447 pr_1493
  · exact from_witness (by decide) practical_3380 pr_1009 pr_2371
  · exact from_witness (by decide) practical_2940 pr_1451 pr_1489
  · exact from_witness (by decide) practical_2940 pr_1453 pr_1487
  · exact from_witness (by decide) practical_2392 pr_2003 pr_389
  · exact from_witness (by decide) practical_2730 pr_1667 pr_1063
  · exact from_witness (by decide) practical_2730 pr_1669 pr_1061
  · exact from_witness (by decide) practical_2992 pr_1409 pr_1583
  · exact from_witness (by decide) practical_2400 pr_2003 pr_397
  · exact from_witness (by decide) practical_2574 pr_1831 pr_743
  · exact from_witness (by decide) practical_2380 pr_2027 pr_353
  · exact from_witness (by decide) practical_2970 pr_1439 pr_1531
  · exact from_witness (by decide) practical_2982 pr_1429 pr_1553
  · exact from_witness (by decide) practical_2860 pr_1553 pr_1307
  · exact from_witness (by decide) practical_3234 pr_1181 pr_2053
  · exact from_witness (by decide) practical_2970 pr_1447 pr_1523
  · exact from_witness (by decide) practical_2860 pr_1559 pr_1301
  · exact from_witness (by decide) practical_2940 pr_1481 pr_1459
  · exact from_witness (by decide) practical_2220 pr_2203 pr_17
  · exact from_witness (by decide) practical_2992 pr_1433 pr_1559
  · exact from_witness (by decide) practical_2730 pr_1697 pr_1033
  · exact from_witness (by decide) practical_2730 pr_1699 pr_1031
  · exact from_witness (by decide) practical_2860 pr_1571 pr_1289

private theorem rows_2217 (n : ℕ) (hl : 2217 ≤ n) (hh : n ≤ 2248) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_2940 pr_1493 pr_1447
  · exact from_witness (by decide) practical_4428 pr_7 pr_4421
  · exact from_witness (by decide) practical_3388 pr_1049 pr_2339
  · exact from_witness (by decide) practical_2730 pr_1709 pr_1021
  · exact from_witness (by decide) practical_2970 pr_1471 pr_1499
  · exact from_witness (by decide) practical_2860 pr_1583 pr_1277
  · exact from_witness (by decide) practical_2886 pr_1559 pr_1327
  · exact from_witness (by decide) practical_2574 pr_1873 pr_701
  · exact from_witness (by decide) practical_2380 pr_2069 pr_311
  · exact from_witness (by decide) practical_2730 pr_1721 pr_1009
  · exact from_witness (by decide) practical_2970 pr_1483 pr_1487
  · exact from_witness (by decide) practical_2968 pr_1487 pr_1481
  · exact from_witness (by decide) practical_2970 pr_1487 pr_1483
  · exact from_witness (by decide) practical_2970 pr_1489 pr_1481
  · exact from_witness (by decide) practical_2860 pr_1601 pr_1259
  · exact from_witness (by decide) practical_2730 pr_1733 pr_997
  · exact from_witness (by decide) practical_3066 pr_1399 pr_1667
  · exact from_witness (by decide) practical_2380 pr_2087 pr_293
  · exact from_witness (by decide) practical_2970 pr_1499 pr_1471
  · exact from_witness (by decide) practical_2940 pr_1531 pr_1409
  · exact from_witness (by decide) practical_2992 pr_1481 pr_1511
  · exact from_witness (by decide) practical_3066 pr_1409 pr_1657
  · exact from_witness (by decide) practical_2730 pr_1747 pr_983
  · exact from_witness (by decide) practical_2380 pr_2099 pr_281
  · exact from_witness (by decide) practical_2970 pr_1511 pr_1459
  · exact from_witness (by decide) practical_2730 pr_1753 pr_977
  · exact from_witness (by decide) practical_2992 pr_1493 pr_1499
  · exact from_witness (by decide) practical_2574 pr_1913 pr_661
  · exact from_witness (by decide) practical_2730 pr_1759 pr_971
  · exact from_witness (by decide) practical_2380 pr_2111 pr_269
  · exact from_witness (by decide) practical_2970 pr_1523 pr_1447
  · exact from_witness (by decide) practical_3066 pr_1429 pr_1637

private theorem rows_2249 (n : ℕ) (hl : 2249 ≤ n) (hh : n ≤ 2280) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_2860 pr_1637 pr_1223
  · exact from_witness (by decide) practical_2940 pr_1559 pr_1381
  · exact from_witness (by decide) practical_2970 pr_1531 pr_1439
  · exact from_witness (by decide) practical_2992 pr_1511 pr_1481
  · exact from_witness (by decide) practical_3066 pr_1439 pr_1627
  · exact from_witness (by decide) practical_2730 pr_1777 pr_953
  · exact from_witness (by decide) practical_2380 pr_2129 pr_251
  · exact from_witness (by decide) practical_3450 pr_1061 pr_2389
  · exact from_witness (by decide) practical_2730 pr_1783 pr_947
  · exact from_witness (by decide) practical_3392 pr_1123 pr_2269
  · exact from_witness (by decide) practical_3234 pr_1283 pr_1951
  · exact from_witness (by decide) practical_2730 pr_1789 pr_941
  · exact from_witness (by decide) practical_2380 pr_2141 pr_239
  · exact from_witness (by decide) practical_2886 pr_1637 pr_1249
  · exact from_witness (by decide) practical_3066 pr_1459 pr_1607
  · exact from_witness (by decide) practical_2860 pr_1667 pr_1193
  · exact from_witness (by decide) practical_2400 pr_2129 pr_271
  · exact from_witness (by decide) practical_2730 pr_1801 pr_929
  · exact from_witness (by decide) practical_2380 pr_2153 pr_227
  · exact from_witness (by decide) practical_3234 pr_1301 pr_1933
  · exact from_witness (by decide) practical_3234 pr_1303 pr_1931
  · exact from_witness (by decide) practical_3388 pr_1151 pr_2237
  · exact from_witness (by decide) practical_2730 pr_1811 pr_919
  · exact from_witness (by decide) practical_2886 pr_1657 pr_1229
  · exact from_witness (by decide) practical_2992 pr_1553 pr_1439
  · exact from_witness (by decide) practical_2574 pr_1973 pr_601
  · exact from_witness (by decide) practical_3066 pr_1483 pr_1583
  · exact from_witness (by decide) practical_2992 pr_1559 pr_1433
  · exact from_witness (by decide) practical_2730 pr_1823 pr_907
  · exact from_witness (by decide) practical_3234 pr_1321 pr_1913
  · exact from_witness (by decide) practical_2860 pr_1697 pr_1163
  · exact from_witness (by decide) practical_2940 pr_1619 pr_1321

private theorem rows_2281 (n : ℕ) (hl : 2281 ≤ n) (hh : n ≤ 2312) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_2940 pr_1621 pr_1319
  · exact from_witness (by decide) practical_3400 pr_1163 pr_2237
  · exact from_witness (by decide) practical_3066 pr_1499 pr_1567
  · exact from_witness (by decide) practical_2970 pr_1597 pr_1373
  · exact from_witness (by decide) practical_2860 pr_1709 pr_1151
  · exact from_witness (by decide) practical_2574 pr_1997 pr_577
  · exact from_witness (by decide) practical_3120 pr_1453 pr_1667
  · exact from_witness (by decide) practical_2992 pr_1583 pr_1409
  · exact from_witness (by decide) practical_2730 pr_1847 pr_883
  · exact from_witness (by decide) practical_2970 pr_1609 pr_1361
  · exact from_witness (by decide) practical_3380 pr_1201 pr_2179
  · exact from_witness (by decide) practical_2982 pr_1601 pr_1381
  · exact from_witness (by decide) practical_2574 pr_2011 pr_563
  · exact from_witness (by decide) practical_2380 pr_2207 pr_173
  · exact from_witness (by decide) practical_3066 pr_1523 pr_1543
  · exact from_witness (by decide) practical_2574 pr_2017 pr_557
  · exact from_witness (by decide) practical_2380 pr_2213 pr_167
  · exact from_witness (by decide) practical_3234 pr_1361 pr_1873
  · exact from_witness (by decide) practical_2730 pr_1867 pr_863
  · exact from_witness (by decide) practical_3040 pr_1559 pr_1481
  · exact from_witness (by decide) practical_2730 pr_1871 pr_859
  · exact from_witness (by decide) practical_2730 pr_1873 pr_857
  · exact from_witness (by decide) practical_2392 pr_2213 pr_179
  · exact from_witness (by decide) practical_2730 pr_1877 pr_853
  · exact from_witness (by decide) practical_3066 pr_1543 pr_1523
  · exact from_witness (by decide) practical_2992 pr_1619 pr_1373
  · exact from_witness (by decide) practical_3120 pr_1493 pr_1627
  · exact from_witness (by decide) practical_3168 pr_1447 pr_1721
  · exact from_witness (by decide) practical_3380 pr_1237 pr_2143
  · exact from_witness (by decide) practical_2886 pr_1733 pr_1153
  · exact from_witness (by decide) practical_2400 pr_2221 pr_179
  · exact from_witness (by decide) practical_2380 pr_2243 pr_137

private theorem rows_2313 (n : ℕ) (hl : 2313 ≤ n) (hh : n ≤ 2344) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_3186 pr_1439 pr_1747
  · exact from_witness (by decide) practical_2574 pr_2053 pr_521
  · exact from_witness (by decide) practical_3380 pr_1249 pr_2131
  · exact from_witness (by decide) practical_2730 pr_1901 pr_829
  · exact from_witness (by decide) practical_2970 pr_1663 pr_1307
  · exact from_witness (by decide) practical_2968 pr_1667 pr_1301
  · exact from_witness (by decide) practical_2730 pr_1907 pr_823
  · exact from_witness (by decide) practical_2970 pr_1669 pr_1301
  · exact from_witness (by decide) practical_3040 pr_1601 pr_1439
  · exact from_witness (by decide) practical_3120 pr_1523 pr_1597
  · exact from_witness (by decide) practical_3066 pr_1579 pr_1487
  · exact from_witness (by decide) practical_2380 pr_2267 pr_113
  · exact from_witness (by decide) practical_2940 pr_1709 pr_1231
  · exact from_witness (by decide) practical_2400 pr_2251 pr_149
  · exact from_witness (by decide) practical_2380 pr_2273 pr_107
  · exact from_witness (by decide) practical_4428 pr_227 pr_4201
  · exact from_witness (by decide) practical_2574 pr_2083 pr_491
  · exact from_witness (by decide) practical_3400 pr_1259 pr_2141
  · exact from_witness (by decide) practical_2574 pr_2087 pr_487
  · exact from_witness (by decide) practical_2730 pr_1933 pr_797
  · exact from_witness (by decide) practical_3388 pr_1277 pr_2111
  · exact from_witness (by decide) practical_3234 pr_1433 pr_1801
  · exact from_witness (by decide) practical_2886 pr_1783 pr_1103
  · exact from_witness (by decide) practical_2860 pr_1811 pr_1049
  · exact from_witness (by decide) practical_3066 pr_1607 pr_1459
  · exact from_witness (by decide) practical_2886 pr_1789 pr_1097
  · exact from_witness (by decide) practical_2380 pr_2297 pr_83
  · exact from_witness (by decide) practical_3066 pr_1613 pr_1453
  · exact from_witness (by decide) practical_3234 pr_1447 pr_1787
  · exact from_witness (by decide) practical_2752 pr_1931 pr_821
  · exact from_witness (by decide) practical_3066 pr_1619 pr_1447
  · exact from_witness (by decide) practical_2940 pr_1747 pr_1193

private theorem rows_2345 (n : ℕ) (hl : 2345 ≤ n) (hh : n ≤ 2376) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_2380 pr_2309 pr_71
  · exact from_witness (by decide) practical_2970 pr_1721 pr_1249
  · exact from_witness (by decide) practical_2940 pr_1753 pr_1187
  · exact from_witness (by decide) practical_3388 pr_1307 pr_2081
  · exact from_witness (by decide) practical_2400 pr_2297 pr_103
  · exact from_witness (by decide) practical_2940 pr_1759 pr_1181
  · exact from_witness (by decide) practical_2992 pr_1709 pr_1283
  · exact from_witness (by decide) practical_2730 pr_1973 pr_757
  · exact from_witness (by decide) practical_2574 pr_2131 pr_443
  · exact from_witness (by decide) practical_2860 pr_1847 pr_1013
  · exact from_witness (by decide) practical_2730 pr_1979 pr_751
  · exact from_witness (by decide) practical_2970 pr_1741 pr_1229
  · exact from_witness (by decide) practical_2380 pr_2333 pr_47
  · exact from_witness (by decide) practical_2574 pr_2141 pr_433
  · exact from_witness (by decide) practical_2730 pr_1987 pr_743
  · exact from_witness (by decide) practical_2380 pr_2339 pr_41
  · exact from_witness (by decide) practical_3234 pr_1487 pr_1747
  · exact from_witness (by decide) practical_2970 pr_1753 pr_1217
  · exact from_witness (by decide) practical_2992 pr_1733 pr_1259
  · exact from_witness (by decide) practical_2730 pr_1997 pr_733
  · exact from_witness (by decide) practical_2940 pr_1789 pr_1151
  · exact from_witness (by decide) practical_2380 pr_2351 pr_29
  · exact from_witness (by decide) practical_2730 pr_2003 pr_727
  · exact from_witness (by decide) practical_2982 pr_1753 pr_1229
  · exact from_witness (by decide) practical_2860 pr_1877 pr_983
  · exact from_witness (by decide) practical_2400 pr_2339 pr_61
  · exact from_witness (by decide) practical_2730 pr_2011 pr_719
  · exact from_witness (by decide) practical_2392 pr_2351 pr_41
  · exact from_witness (by decide) practical_3234 pr_1511 pr_1723
  · exact from_witness (by decide) practical_2970 pr_1777 pr_1193
  · exact from_witness (by decide) practical_2860 pr_1889 pr_971
  · exact from_witness (by decide) practical_2940 pr_1811 pr_1129

private theorem rows_2377 (n : ℕ) (hl : 2377 ≤ n) (hh : n ≤ 2408) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_2970 pr_1783 pr_1187
  · exact from_witness (by decide) practical_2968 pr_1787 pr_1181
  · exact from_witness (by decide) practical_2380 pr_2377 pr_3
  · exact from_witness (by decide) practical_2730 pr_2029 pr_701
  · exact from_witness (by decide) practical_3040 pr_1721 pr_1319
  · exact from_witness (by decide) practical_2940 pr_1823 pr_1117
  · exact from_witness (by decide) practical_3066 pr_1699 pr_1367
  · exact from_witness (by decide) practical_2860 pr_1907 pr_953
  · exact from_witness (by decide) practical_2730 pr_2039 pr_691
  · exact from_witness (by decide) practical_2940 pr_1831 pr_1109
  · exact from_witness (by decide) practical_2860 pr_1913 pr_947
  · exact from_witness (by decide) practical_2886 pr_1889 pr_997
  · exact from_witness (by decide) practical_2400 pr_2377 pr_23
  · exact from_witness (by decide) practical_3608 pr_1171 pr_2437
  · exact from_witness (by decide) practical_2574 pr_2207 pr_367
  · exact from_witness (by decide) practical_2730 pr_2053 pr_677
  · exact from_witness (by decide) practical_4732 pr_53 pr_4679
  · exact from_witness (by decide) practical_2940 pr_1847 pr_1093
  · exact from_witness (by decide) practical_3120 pr_1669 pr_1451
  · exact from_witness (by decide) practical_2860 pr_1931 pr_929
  · exact from_witness (by decide) practical_2982 pr_1811 pr_1171
  · exact from_witness (by decide) practical_2574 pr_2221 pr_353
  · exact from_witness (by decide) practical_3388 pr_1409 pr_1979
  · exact from_witness (by decide) practical_2730 pr_2069 pr_661
  · exact from_witness (by decide) practical_3234 pr_1567 pr_1667
  · exact from_witness (by decide) practical_2992 pr_1811 pr_1181
  · exact from_witness (by decide) practical_3234 pr_1571 pr_1663
  · exact from_witness (by decide) practical_4428 pr_379 pr_4049
  · exact from_witness (by decide) practical_2860 pr_1949 pr_911
  · exact from_witness (by decide) practical_2940 pr_1871 pr_1069
  · exact from_witness (by decide) practical_2730 pr_2083 pr_647
  · exact from_witness (by decide) practical_4732 pr_83 pr_4649

private theorem rows_2409 (n : ℕ) (hl : 2409 ≤ n) (hh : n ≤ 2440) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_2730 pr_2087 pr_643
  · exact from_witness (by decide) practical_2730 pr_2089 pr_641
  · exact from_witness (by decide) practical_4592 pr_229 pr_4363
  · exact from_witness (by decide) practical_3186 pr_1637 pr_1549
  · exact from_witness (by decide) practical_3066 pr_1759 pr_1307
  · exact from_witness (by decide) practical_3388 pr_1439 pr_1949
  · exact from_witness (by decide) practical_2730 pr_2099 pr_631
  · exact from_witness (by decide) practical_2970 pr_1861 pr_1109
  · exact from_witness (by decide) practical_2860 pr_1973 pr_887
  · exact from_witness (by decide) practical_2886 pr_1949 pr_937
  · exact from_witness (by decide) practical_2970 pr_1867 pr_1103
  · exact from_witness (by decide) practical_2860 pr_1979 pr_881
  · exact from_witness (by decide) practical_2730 pr_2111 pr_619
  · exact from_witness (by decide) practical_2730 pr_2113 pr_617
  · exact from_witness (by decide) practical_2968 pr_1877 pr_1091
  · exact from_witness (by decide) practical_2940 pr_1907 pr_1033
  · exact from_witness (by decide) practical_2970 pr_1879 pr_1091
  · exact from_witness (by decide) practical_3040 pr_1811 pr_1229
  · exact from_witness (by decide) practical_3066 pr_1787 pr_1279
  · exact from_witness (by decide) practical_3066 pr_1789 pr_1277
  · exact from_witness (by decide) practical_2860 pr_1997 pr_863
  · exact from_witness (by decide) practical_2730 pr_2129 pr_601
  · exact from_witness (by decide) practical_2730 pr_2131 pr_599
  · exact from_witness (by decide) practical_2860 pr_2003 pr_857
  · exact from_witness (by decide) practical_2886 pr_1979 pr_907
  · exact from_witness (by decide) practical_2730 pr_2137 pr_593
  · exact from_witness (by decide) practical_3388 pr_1481 pr_1907
  · exact from_witness (by decide) practical_2940 pr_1931 pr_1009
  · exact from_witness (by decide) practical_2730 pr_2143 pr_587
  · exact from_witness (by decide) practical_2968 pr_1907 pr_1061
  · exact from_witness (by decide) practical_2970 pr_1907 pr_1063
  · exact from_witness (by decide) practical_3120 pr_1759 pr_1361

private theorem rows_2441 (n : ℕ) (hl : 2441 ≤ n) (hh : n ≤ 2472) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_2992 pr_1889 pr_1103
  · exact from_witness (by decide) practical_2730 pr_2153 pr_577
  · exact from_witness (by decide) practical_2574 pr_2311 pr_263
  · exact from_witness (by decide) practical_3040 pr_1847 pr_1193
  · exact from_witness (by decide) practical_2940 pr_1949 pr_991
  · exact from_witness (by decide) practical_2730 pr_2161 pr_569
  · exact from_witness (by decide) practical_2992 pr_1901 pr_1091
  · exact from_witness (by decide) practical_2982 pr_1913 pr_1069
  · exact from_witness (by decide) practical_3234 pr_1663 pr_1571
  · exact from_witness (by decide) practical_2860 pr_2039 pr_821
  · exact from_witness (by decide) practical_2970 pr_1931 pr_1039
  · exact from_witness (by decide) practical_3450 pr_1453 pr_1997
  · exact from_witness (by decide) practical_3608 pr_1297 pr_2311
  · exact from_witness (by decide) practical_2574 pr_2333 pr_241
  · exact from_witness (by decide) practical_3168 pr_1741 pr_1427
  · exact from_witness (by decide) practical_3400 pr_1511 pr_1889
  · exact from_witness (by decide) practical_2940 pr_1973 pr_967
  · exact from_witness (by decide) practical_2574 pr_2341 pr_233
  · exact from_witness (by decide) practical_2968 pr_1949 pr_1019
  · exact from_witness (by decide) practical_2970 pr_1949 pr_1021
  · exact from_witness (by decide) practical_2970 pr_1951 pr_1019
  · exact from_witness (by decide) practical_2860 pr_2063 pr_797
  · exact from_witness (by decide) practical_2574 pr_2351 pr_223
  · exact from_witness (by decide) practical_2940 pr_1987 pr_953
  · exact from_witness (by decide) practical_3040 pr_1889 pr_1151
  · exact from_witness (by decide) practical_2982 pr_1949 pr_1033
  · exact from_witness (by decide) practical_2940 pr_1993 pr_947
  · exact from_witness (by decide) practical_3608 pr_1327 pr_2281
  · exact from_witness (by decide) practical_2730 pr_2207 pr_523
  · exact from_witness (by decide) practical_2940 pr_1999 pr_941
  · exact from_witness (by decide) practical_4592 pr_349 pr_4243
  · exact from_witness (by decide) practical_2940 pr_2003 pr_937

private theorem rows_2473 (n : ℕ) (hl : 2473 ≤ n) (hh : n ≤ 2504) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_3066 pr_1879 pr_1187
  · exact from_witness (by decide) practical_2860 pr_2087 pr_773
  · exact from_witness (by decide) practical_2970 pr_1979 pr_991
  · exact from_witness (by decide) practical_2730 pr_2221 pr_509
  · exact from_witness (by decide) practical_3400 pr_1553 pr_1847
  · exact from_witness (by decide) practical_2574 pr_2381 pr_193
  · exact from_witness (by decide) practical_2970 pr_1987 pr_983
  · exact from_witness (by decide) practical_2860 pr_2099 pr_761
  · exact from_witness (by decide) practical_3552 pr_1409 pr_2143
  · exact from_witness (by decide) practical_2970 pr_1993 pr_977
  · exact from_witness (by decide) practical_2992 pr_1973 pr_1019
  · exact from_witness (by decide) practical_2574 pr_2393 pr_181
  · exact from_witness (by decide) practical_2730 pr_2239 pr_491
  · exact from_witness (by decide) practical_2992 pr_1979 pr_1013
  · exact from_witness (by decide) practical_2730 pr_2243 pr_487
  · exact from_witness (by decide) practical_3234 pr_1741 pr_1493
  · exact from_witness (by decide) practical_3380 pr_1597 pr_1783
  · exact from_witness (by decide) practical_3066 pr_1913 pr_1153
  · exact from_witness (by decide) practical_2730 pr_2251 pr_479
  · exact from_witness (by decide) practical_4732 pr_251 pr_4481
  · exact from_witness (by decide) practical_2574 pr_2411 pr_163
  · exact from_witness (by decide) practical_2970 pr_2017 pr_953
  · exact from_witness (by decide) practical_3040 pr_1949 pr_1091
  · exact from_witness (by decide) practical_2574 pr_2417 pr_157
  · exact from_witness (by decide) practical_2940 pr_2053 pr_887
  · exact from_witness (by decide) practical_2968 pr_2027 pr_941
  · exact from_witness (by decide) practical_2730 pr_2267 pr_463
  · exact from_witness (by decide) practical_2730 pr_2269 pr_461
  · exact from_witness (by decide) practical_2860 pr_2141 pr_719
  · exact from_witness (by decide) practical_2730 pr_2273 pr_457
  · exact from_witness (by decide) practical_3552 pr_1453 pr_2099
  · exact from_witness (by decide) practical_2968 pr_2039 pr_929

private theorem rows_2505 (n : ℕ) (hl : 2505 ≤ n) (hh : n ≤ 2536) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_3120 pr_1889 pr_1231
  · exact from_witness (by decide) practical_2730 pr_2281 pr_449
  · exact from_witness (by decide) practical_3400 pr_1613 pr_1787
  · exact from_witness (by decide) practical_3066 pr_1949 pr_1117
  · exact from_witness (by decide) practical_2730 pr_2287 pr_443
  · exact from_witness (by decide) practical_3040 pr_1979 pr_1061
  · exact from_witness (by decide) practical_2940 pr_2081 pr_859
  · exact from_witness (by decide) practical_2940 pr_2083 pr_857
  · exact from_witness (by decide) practical_4592 pr_433 pr_4159
  · exact from_witness (by decide) practical_2730 pr_2297 pr_433
  · exact from_witness (by decide) practical_2886 pr_2143 pr_743
  · exact from_witness (by decide) practical_2992 pr_2039 pr_953
  · exact from_witness (by decide) practical_2970 pr_2063 pr_907
  · exact from_witness (by decide) practical_3234 pr_1801 pr_1433
  · exact from_witness (by decide) practical_3380 pr_1657 pr_1723
  · exact from_witness (by decide) practical_2730 pr_2309 pr_421
  · exact from_witness (by decide) practical_2730 pr_2311 pr_419
  · exact from_witness (by decide) practical_4732 pr_311 pr_4421
  · exact from_witness (by decide) practical_3066 pr_1979 pr_1087
  · exact from_witness (by decide) practical_2574 pr_2473 pr_101
  · exact from_witness (by decide) practical_2968 pr_2081 pr_887
  · exact from_witness (by decide) practical_2940 pr_2111 pr_829
  · exact from_witness (by decide) practical_2940 pr_2113 pr_827
  · exact from_witness (by decide) practical_2992 pr_2063 pr_929
  · exact from_witness (by decide) practical_2970 pr_2087 pr_883
  · exact from_witness (by decide) practical_2970 pr_2089 pr_881
  · exact from_witness (by decide) practical_3392 pr_1669 pr_1723
  · exact from_witness (by decide) practical_2730 pr_2333 pr_397
  · exact from_witness (by decide) practical_3186 pr_1879 pr_1307
  · exact from_witness (by decide) practical_2860 pr_2207 pr_653
  · exact from_witness (by decide) practical_2940 pr_2129 pr_811
  · exact from_witness (by decide) practical_2730 pr_2341 pr_389

private theorem rows_2537 (n : ℕ) (hl : 2537 ≤ n) (hh : n ≤ 2568) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_2860 pr_2213 pr_647
  · exact from_witness (by decide) practical_3552 pr_1523 pr_2029
  · exact from_witness (by decide) practical_2730 pr_2347 pr_383
  · exact from_witness (by decide) practical_2968 pr_2111 pr_857
  · exact from_witness (by decide) practical_2730 pr_2351 pr_379
  · exact from_witness (by decide) practical_2940 pr_2143 pr_797
  · exact from_witness (by decide) practical_3392 pr_1693 pr_1699
  · exact from_witness (by decide) practical_2730 pr_2357 pr_373
  · exact from_witness (by decide) practical_2886 pr_2203 pr_683
  · exact from_witness (by decide) practical_3392 pr_1699 pr_1693
  · exact from_witness (by decide) practical_2940 pr_2153 pr_787
  · exact from_witness (by decide) practical_2574 pr_2521 pr_53
  · exact from_witness (by decide) practical_2968 pr_2129 pr_839
  · exact from_witness (by decide) practical_2886 pr_2213 pr_673
  · exact from_witness (by decide) practical_2730 pr_2371 pr_359
  · exact from_witness (by decide) practical_2860 pr_2243 pr_617
  · exact from_witness (by decide) practical_2574 pr_2531 pr_43
  · exact from_witness (by decide) practical_2730 pr_2377 pr_353
  · exact from_witness (by decide) practical_2968 pr_2141 pr_827
  · exact from_witness (by decide) practical_2730 pr_2381 pr_349
  · exact from_witness (by decide) practical_2730 pr_2383 pr_347
  · exact from_witness (by decide) practical_3392 pr_1723 pr_1669
  · exact from_witness (by decide) practical_2574 pr_2543 pr_31
  · exact from_witness (by decide) practical_2940 pr_2179 pr_761
  · exact from_witness (by decide) practical_2992 pr_2129 pr_863
  · exact from_witness (by decide) practical_2730 pr_2393 pr_337
  · exact from_witness (by decide) practical_2574 pr_2551 pr_23
  · exact from_witness (by decide) practical_2860 pr_2267 pr_593
  · exact from_witness (by decide) practical_2730 pr_2399 pr_331
  · exact from_witness (by decide) practical_2970 pr_2161 pr_809
  · exact from_witness (by decide) practical_2860 pr_2273 pr_587
  · exact from_witness (by decide) practical_3066 pr_2069 pr_997

private theorem rows_2569 (n : ℕ) (hl : 2569 ≤ n) (hh : n ≤ 2600) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_3120 pr_2017 pr_1103
  · exact from_witness (by decide) practical_3040 pr_2099 pr_941
  · exact from_witness (by decide) practical_3234 pr_1907 pr_1327
  · exact from_witness (by decide) practical_2982 pr_2161 pr_821
  · exact from_witness (by decide) practical_2992 pr_2153 pr_839
  · exact from_witness (by decide) practical_2730 pr_2417 pr_313
  · exact from_witness (by decide) practical_3066 pr_2083 pr_983
  · exact from_witness (by decide) practical_3040 pr_2111 pr_929
  · exact from_witness (by decide) practical_2730 pr_2423 pr_307
  · exact from_witness (by decide) practical_3066 pr_2089 pr_977
  · exact from_witness (by decide) practical_2860 pr_2297 pr_563
  · exact from_witness (by decide) practical_2886 pr_2273 pr_613
  · exact from_witness (by decide) practical_2940 pr_2221 pr_719
  · exact from_witness (by decide) practical_3380 pr_1783 pr_1597
  · exact from_witness (by decide) practical_3066 pr_2099 pr_967
  · exact from_witness (by decide) practical_2730 pr_2437 pr_293
  · exact from_witness (by decide) practical_3040 pr_2129 pr_911
  · exact from_witness (by decide) practical_3552 pr_1619 pr_1933
  · exact from_witness (by decide) practical_2886 pr_2287 pr_599
  · exact from_witness (by decide) practical_2968 pr_2207 pr_761
  · exact from_witness (by decide) practical_2730 pr_2447 pr_283
  · exact from_witness (by decide) practical_2940 pr_2239 pr_701
  · exact from_witness (by decide) practical_3380 pr_1801 pr_1579
  · exact from_witness (by decide) practical_2970 pr_2213 pr_757
  · exact from_witness (by decide) practical_3234 pr_1951 pr_1283
  · exact from_witness (by decide) practical_3400 pr_1787 pr_1613
  · exact from_witness (by decide) practical_2730 pr_2459 pr_271
  · exact from_witness (by decide) practical_3450 pr_1741 pr_1709
  · exact from_witness (by decide) practical_3040 pr_2153 pr_887
  · exact from_witness (by decide) practical_3066 pr_2129 pr_937
  · exact from_witness (by decide) practical_2730 pr_2467 pr_263
  · exact from_witness (by decide) practical_2860 pr_2339 pr_521

private theorem rows_2601 (n : ℕ) (hl : 2601 ≤ n) (hh : n ≤ 2632) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_3120 pr_2081 pr_1039
  · exact from_witness (by decide) practical_2730 pr_2473 pr_257
  · exact from_witness (by decide) practical_3608 pr_1597 pr_2011
  · exact from_witness (by decide) practical_2940 pr_2267 pr_673
  · exact from_witness (by decide) practical_3120 pr_2089 pr_1031
  · exact from_witness (by decide) practical_2860 pr_2351 pr_509
  · exact from_witness (by decide) practical_2970 pr_2243 pr_727
  · exact from_witness (by decide) practical_3552 pr_1663 pr_1889
  · exact from_witness (by decide) practical_2860 pr_2357 pr_503
  · exact from_witness (by decide) practical_3120 pr_2099 pr_1021
  · exact from_witness (by decide) practical_2940 pr_2281 pr_659
  · exact from_witness (by decide) practical_4732 pr_491 pr_4241
  · exact from_witness (by decide) practical_2886 pr_2339 pr_547
  · exact from_witness (by decide) practical_2940 pr_2287 pr_653
  · exact from_witness (by decide) practical_3608 pr_1621 pr_1987
  · exact from_witness (by decide) practical_3234 pr_1997 pr_1237
  · exact from_witness (by decide) practical_2730 pr_2503 pr_227
  · exact from_witness (by decide) practical_2968 pr_2267 pr_701
  · exact from_witness (by decide) practical_2940 pr_2297 pr_643
  · exact from_witness (by decide) practical_2970 pr_2269 pr_701
  · exact from_witness (by decide) practical_2860 pr_2381 pr_479
  · exact from_witness (by decide) practical_3180 pr_2063 pr_1117
  · exact from_witness (by decide) practical_3066 pr_2179 pr_887
  · exact from_witness (by decide) practical_3400 pr_1847 pr_1553
  · exact from_witness (by decide) practical_2940 pr_2309 pr_631
  · exact from_witness (by decide) practical_3234 pr_2017 pr_1217
  · exact from_witness (by decide) practical_2860 pr_2393 pr_467
  · exact from_witness (by decide) practical_2982 pr_2273 pr_709
  · exact from_witness (by decide) practical_2970 pr_2287 pr_683
  · exact from_witness (by decide) practical_2860 pr_2399 pr_461
  · exact from_witness (by decide) practical_2730 pr_2531 pr_199
  · exact from_witness (by decide) practical_2970 pr_2293 pr_677

private theorem rows_2633 (n : ℕ) (hl : 2633 ≤ n) (hh : n ≤ 2664) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_2992 pr_2273 pr_719
  · exact from_witness (by decide) practical_2970 pr_2297 pr_673
  · exact from_witness (by decide) practical_2730 pr_2539 pr_191
  · exact from_witness (by decide) practical_2860 pr_2411 pr_449
  · exact from_witness (by decide) practical_2940 pr_2333 pr_607
  · exact from_witness (by decide) practical_3186 pr_2089 pr_1097
  · exact from_witness (by decide) practical_2860 pr_2417 pr_443
  · exact from_witness (by decide) practical_2730 pr_2549 pr_181
  · exact from_witness (by decide) practical_2730 pr_2551 pr_179
  · exact from_witness (by decide) practical_3040 pr_2243 pr_797
  · exact from_witness (by decide) practical_2886 pr_2399 pr_487
  · exact from_witness (by decide) practical_2730 pr_2557 pr_173
  · exact from_witness (by decide) practical_3388 pr_1901 pr_1487
  · exact from_witness (by decide) practical_2982 pr_2309 pr_673
  · exact from_witness (by decide) practical_3552 pr_1741 pr_1811
  · exact from_witness (by decide) practical_3388 pr_1907 pr_1481
  · exact from_witness (by decide) practical_3234 pr_2063 pr_1171
  · exact from_witness (by decide) practical_3120 pr_2179 pr_941
  · exact from_witness (by decide) practical_2860 pr_2441 pr_419
  · exact from_witness (by decide) practical_3066 pr_2237 pr_829
  · exact from_witness (by decide) practical_3066 pr_2239 pr_827
  · exact from_witness (by decide) practical_3040 pr_2267 pr_773
  · exact from_witness (by decide) practical_2730 pr_2579 pr_151
  · exact from_witness (by decide) practical_2940 pr_2371 pr_569
  · exact from_witness (by decide) practical_3400 pr_1913 pr_1487
  · exact from_witness (by decide) practical_3234 pr_2081 pr_1153
  · exact from_witness (by decide) practical_2940 pr_2377 pr_563
  · exact from_witness (by decide) practical_2860 pr_2459 pr_401
  · exact from_witness (by decide) practical_2730 pr_2591 pr_139
  · exact from_witness (by decide) practical_2730 pr_2593 pr_137
  · exact from_witness (by decide) practical_2992 pr_2333 pr_659
  · exact from_witness (by decide) practical_2970 pr_2357 pr_613

private theorem rows_2665 (n : ℕ) (hl : 2665 ≤ n) (hh : n ≤ 2696) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_3450 pr_1879 pr_1571
  · exact from_witness (by decide) practical_2992 pr_2339 pr_653
  · exact from_witness (by decide) practical_2940 pr_2393 pr_547
  · exact from_witness (by decide) practical_3066 pr_2269 pr_797
  · exact from_witness (by decide) practical_2860 pr_2477 pr_383
  · exact from_witness (by decide) practical_2940 pr_2399 pr_541
  · exact from_witness (by decide) practical_2970 pr_2371 pr_599
  · exact from_witness (by decide) practical_2992 pr_2351 pr_641
  · exact from_witness (by decide) practical_3234 pr_2111 pr_1123
  · exact from_witness (by decide) practical_2730 pr_2617 pr_113
  · exact from_witness (by decide) practical_2968 pr_2381 pr_587
  · exact from_witness (by decide) practical_2730 pr_2621 pr_109
  · exact from_witness (by decide) practical_2970 pr_2383 pr_587
  · exact from_witness (by decide) practical_3608 pr_1747 pr_1861
  · exact from_witness (by decide) practical_2940 pr_2417 pr_523
  · exact from_witness (by decide) practical_3066 pr_2293 pr_773
  · exact from_witness (by decide) practical_4592 pr_769 pr_3823
  · exact from_witness (by decide) practical_2730 pr_2633 pr_97
  · exact from_witness (by decide) practical_3234 pr_2131 pr_1103
  · exact from_witness (by decide) practical_2968 pr_2399 pr_569
  · exact from_witness (by decide) practical_2970 pr_2399 pr_571
  · exact from_witness (by decide) practical_3234 pr_2137 pr_1097
  · exact from_witness (by decide) practical_3400 pr_1973 pr_1427
  · exact from_witness (by decide) practical_3066 pr_2309 pr_757
  · exact from_witness (by decide) practical_2730 pr_2647 pr_83
  · exact from_witness (by decide) practical_2968 pr_2411 pr_557
  · exact from_witness (by decide) practical_2940 pr_2441 pr_499
  · exact from_witness (by decide) practical_3552 pr_1831 pr_1721
  · exact from_witness (by decide) practical_2992 pr_2393 pr_599
  · exact from_witness (by decide) practical_2730 pr_2657 pr_73
  · exact from_witness (by decide) practical_2730 pr_2659 pr_71
  · exact from_witness (by decide) practical_2992 pr_2399 pr_593

private theorem rows_2697 (n : ℕ) (hl : 2697 ≤ n) (hh : n ≤ 2728) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_2730 pr_2663 pr_67
  · exact from_witness (by decide) practical_3024 pr_2371 pr_653
  · exact from_witness (by decide) practical_3040 pr_2357 pr_683
  · exact from_witness (by decide) practical_3066 pr_2333 pr_733
  · exact from_witness (by decide) practical_2730 pr_2671 pr_59
  · exact from_witness (by decide) practical_2860 pr_2543 pr_317
  · exact from_witness (by decide) practical_3066 pr_2339 pr_727
  · exact from_witness (by decide) practical_2730 pr_2677 pr_53
  · exact from_witness (by decide) practical_2860 pr_2549 pr_311
  · exact from_witness (by decide) practical_2754 pr_2657 pr_97
  · exact from_witness (by decide) practical_2730 pr_2683 pr_47
  · exact from_witness (by decide) practical_2992 pr_2423 pr_569
  · exact from_witness (by decide) practical_2730 pr_2687 pr_43
  · exact from_witness (by decide) practical_2730 pr_2689 pr_41
  · exact from_witness (by decide) practical_3040 pr_2381 pr_659
  · exact from_witness (by decide) practical_2730 pr_2693 pr_37
  · exact from_witness (by decide) practical_2886 pr_2539 pr_347
  · exact from_witness (by decide) practical_2968 pr_2459 pr_509
  · exact from_witness (by decide) practical_2730 pr_2699 pr_31
  · exact from_witness (by decide) practical_3120 pr_2311 pr_809
  · exact from_witness (by decide) practical_3040 pr_2393 pr_647
  · exact from_witness (by decide) practical_2886 pr_2549 pr_337
  · exact from_witness (by decide) practical_2730 pr_2707 pr_23
  · exact from_witness (by decide) practical_2860 pr_2579 pr_281
  · exact from_witness (by decide) practical_2730 pr_2711 pr_19
  · exact from_witness (by decide) practical_2730 pr_2713 pr_17
  · exact from_witness (by decide) practical_2968 pr_2477 pr_491
  · exact from_witness (by decide) practical_3234 pr_2213 pr_1021
  · exact from_witness (by decide) practical_2730 pr_2719 pr_11
  · exact from_witness (by decide) practical_2860 pr_2591 pr_269
  · exact from_witness (by decide) practical_3120 pr_2333 pr_787
  · exact from_witness (by decide) practical_3066 pr_2389 pr_677

private theorem rows_2729 (n : ℕ) (hl : 2729 ≤ n) (hh : n ≤ 2760) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_3388 pr_2069 pr_1319
  · exact from_witness (by decide) practical_3066 pr_2393 pr_673
  · exact from_witness (by decide) practical_2940 pr_2521 pr_419
  · exact from_witness (by decide) practical_3040 pr_2423 pr_617
  · exact from_witness (by decide) practical_2886 pr_2579 pr_307
  · exact from_witness (by decide) practical_3120 pr_2347 pr_773
  · exact from_witness (by decide) practical_2860 pr_2609 pr_251
  · exact from_witness (by decide) practical_2940 pr_2531 pr_409
  · exact from_witness (by decide) practical_2970 pr_2503 pr_467
  · exact from_witness (by decide) practical_3388 pr_2087 pr_1301
  · exact from_witness (by decide) practical_3234 pr_2243 pr_991
  · exact from_witness (by decide) practical_2940 pr_2539 pr_401
  · exact from_witness (by decide) practical_2860 pr_2621 pr_239
  · exact from_witness (by decide) practical_2940 pr_2543 pr_397
  · exact from_witness (by decide) practical_3234 pr_2251 pr_983
  · exact from_witness (by decide) practical_3040 pr_2447 pr_593
  · exact from_witness (by decide) practical_3066 pr_2423 pr_643
  · exact from_witness (by decide) practical_2940 pr_2551 pr_389
  · exact from_witness (by decide) practical_2860 pr_2633 pr_227
  · exact from_witness (by decide) practical_2886 pr_2609 pr_277
  · exact from_witness (by decide) practical_2940 pr_2557 pr_383
  · exact from_witness (by decide) practical_3388 pr_2111 pr_1277
  · exact from_witness (by decide) practical_2970 pr_2531 pr_439
  · exact from_witness (by decide) practical_2886 pr_2617 pr_269
  · exact from_witness (by decide) practical_3392 pr_2113 pr_1279
  · exact from_witness (by decide) practical_3168 pr_2339 pr_829
  · exact from_witness (by decide) practical_2970 pr_2539 pr_431
  · exact from_witness (by decide) practical_3400 pr_2111 pr_1289
  · exact from_witness (by decide) practical_3066 pr_2447 pr_619
  · exact from_witness (by decide) practical_3234 pr_2281 pr_953
  · exact from_witness (by decide) practical_2968 pr_2549 pr_419
  · exact from_witness (by decide) practical_2970 pr_2549 pr_421

private theorem rows_2761 (n : ℕ) (hl : 2761 ≤ n) (hh : n ≤ 2792) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_2970 pr_2551 pr_419
  · exact from_witness (by decide) practical_2860 pr_2663 pr_197
  · exact from_witness (by decide) practical_3066 pr_2459 pr_607
  · exact from_witness (by decide) practical_3234 pr_2293 pr_941
  · exact from_witness (by decide) practical_2816 pr_2713 pr_103
  · exact from_witness (by decide) practical_2940 pr_2591 pr_349
  · exact from_witness (by decide) practical_2940 pr_2593 pr_347
  · exact from_witness (by decide) practical_2992 pr_2543 pr_449
  · exact from_witness (by decide) practical_4428 pr_1109 pr_3319
  · exact from_witness (by decide) practical_3066 pr_2473 pr_593
  · exact from_witness (by decide) practical_2992 pr_2549 pr_443
  · exact from_witness (by decide) practical_2886 pr_2657 pr_229
  · exact from_witness (by decide) practical_2886 pr_2659 pr_227
  · exact from_witness (by decide) practical_2860 pr_2687 pr_173
  · exact from_witness (by decide) practical_2940 pr_2609 pr_331
  · exact from_witness (by decide) practical_3552 pr_1999 pr_1553
  · exact from_witness (by decide) practical_2860 pr_2693 pr_167
  · exact from_witness (by decide) practical_3552 pr_2003 pr_1549
  · exact from_witness (by decide) practical_3120 pr_2437 pr_683
  · exact from_witness (by decide) practical_3380 pr_2179 pr_1201
  · exact from_witness (by decide) practical_2970 pr_2591 pr_379
  · exact from_witness (by decide) practical_3186 pr_2377 pr_809
  · exact from_witness (by decide) practical_2816 pr_2749 pr_67
  · exact from_witness (by decide) practical_3120 pr_2447 pr_673
  · exact from_witness (by decide) practical_3066 pr_2503 pr_563
  · exact from_witness (by decide) practical_2860 pr_2711 pr_149
  · exact from_witness (by decide) practical_2940 pr_2633 pr_307
  · exact from_witness (by decide) practical_2886 pr_2689 pr_197
  · exact from_witness (by decide) practical_2968 pr_2609 pr_359
  · exact from_witness (by decide) practical_2886 pr_2693 pr_193
  · exact from_witness (by decide) practical_3234 pr_2347 pr_887
  · exact from_witness (by decide) practical_2992 pr_2591 pr_401

private theorem rows_2793 (n : ℕ) (hl : 2793 ≤ n) (hh : n ≤ 2824) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_3234 pr_2351 pr_883
  · exact from_witness (by decide) practical_2940 pr_2647 pr_293
  · exact from_witness (by decide) practical_2860 pr_2729 pr_131
  · exact from_witness (by decide) practical_2970 pr_2621 pr_349
  · exact from_witness (by decide) practical_2886 pr_2707 pr_179
  · exact from_witness (by decide) practical_3388 pr_2207 pr_1181
  · exact from_witness (by decide) practical_2940 pr_2657 pr_283
  · exact from_witness (by decide) practical_2940 pr_2659 pr_281
  · exact from_witness (by decide) practical_2992 pr_2609 pr_383
  · exact from_witness (by decide) practical_2940 pr_2663 pr_277
  · exact from_witness (by decide) practical_3234 pr_2371 pr_863
  · exact from_witness (by decide) practical_3400 pr_2207 pr_1193
  · exact from_witness (by decide) practical_3066 pr_2543 pr_523
  · exact from_witness (by decide) practical_2940 pr_2671 pr_269
  · exact from_witness (by decide) practical_2860 pr_2753 pr_107
  · exact from_witness (by decide) practical_3234 pr_2381 pr_853
  · exact from_witness (by decide) practical_2940 pr_2677 pr_263
  · exact from_witness (by decide) practical_3040 pr_2579 pr_461
  · exact from_witness (by decide) practical_3552 pr_2069 pr_1483
  · exact from_witness (by decide) practical_2940 pr_2683 pr_257
  · exact from_witness (by decide) practical_2992 pr_2633 pr_359
  · exact from_witness (by decide) practical_2970 pr_2657 pr_313
  · exact from_witness (by decide) practical_2940 pr_2689 pr_251
  · exact from_witness (by decide) practical_3040 pr_2591 pr_449
  · exact from_witness (by decide) practical_2970 pr_2663 pr_307
  · exact from_witness (by decide) practical_2886 pr_2749 pr_137
  · exact from_witness (by decide) practical_2860 pr_2777 pr_83
  · exact from_witness (by decide) practical_2940 pr_2699 pr_241
  · exact from_witness (by decide) practical_3120 pr_2521 pr_599
  · exact from_witness (by decide) practical_4592 pr_1051 pr_3541
  · exact from_witness (by decide) practical_3066 pr_2579 pr_487
  · exact from_witness (by decide) practical_2940 pr_2707 pr_233

private theorem rows_2825 (n : ℕ) (hl : 2825 ≤ n) (hh : n ≤ 2856) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_2860 pr_2789 pr_71
  · exact from_witness (by decide) practical_2940 pr_2711 pr_229
  · exact from_witness (by decide) practical_2940 pr_2713 pr_227
  · exact from_witness (by decide) practical_2968 pr_2687 pr_281
  · exact from_witness (by decide) practical_2970 pr_2687 pr_283
  · exact from_witness (by decide) practical_2970 pr_2689 pr_281
  · exact from_witness (by decide) practical_2860 pr_2801 pr_59
  · exact from_witness (by decide) practical_2970 pr_2693 pr_277
  · exact from_witness (by decide) practical_3552 pr_2113 pr_1439
  · exact from_witness (by decide) practical_2968 pr_2699 pr_269
  · exact from_witness (by decide) practical_2940 pr_2729 pr_211
  · exact from_witness (by decide) practical_3234 pr_2437 pr_797
  · exact from_witness (by decide) practical_3380 pr_2293 pr_1087
  · exact from_witness (by decide) practical_3066 pr_2609 pr_457
  · exact from_witness (by decide) practical_2970 pr_2707 pr_263
  · exact from_witness (by decide) practical_2860 pr_2819 pr_41
  · exact from_witness (by decide) practical_2940 pr_2741 pr_199
  · exact from_witness (by decide) practical_2970 pr_2713 pr_257
  · exact from_witness (by decide) practical_3388 pr_2297 pr_1091
  · exact from_witness (by decide) practical_4428 pr_1259 pr_3169
  · exact from_witness (by decide) practical_2940 pr_2749 pr_191
  · exact from_witness (by decide) practical_2992 pr_2699 pr_293
  · exact from_witness (by decide) practical_2982 pr_2711 pr_271
  · exact from_witness (by decide) practical_2982 pr_2713 pr_269
  · exact from_witness (by decide) practical_2860 pr_2837 pr_23
  · exact from_witness (by decide) practical_2970 pr_2729 pr_241
  · exact from_witness (by decide) practical_2970 pr_2731 pr_239
  · exact from_witness (by decide) practical_2860 pr_2843 pr_17
  · exact from_witness (by decide) practical_2886 pr_2819 pr_67
  · exact from_witness (by decide) practical_2940 pr_2767 pr_173
  · exact from_witness (by decide) practical_2968 pr_2741 pr_227
  · exact from_witness (by decide) practical_2970 pr_2741 pr_229

private theorem rows_2857 (n : ℕ) (hl : 2857 ≤ n) (hh : n ≤ 2888) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_3066 pr_2647 pr_419
  · exact from_witness (by decide) practical_4592 pr_1123 pr_3469
  · exact from_witness (by decide) practical_2940 pr_2777 pr_163
  · exact from_witness (by decide) practical_2886 pr_2833 pr_53
  · exact from_witness (by decide) practical_2992 pr_2729 pr_263
  · exact from_witness (by decide) practical_3066 pr_2657 pr_409
  · exact from_witness (by decide) practical_3186 pr_2539 pr_647
  · exact from_witness (by decide) practical_3040 pr_2687 pr_353
  · exact from_witness (by decide) practical_2940 pr_2789 pr_151
  · exact from_witness (by decide) practical_2940 pr_2791 pr_149
  · exact from_witness (by decide) practical_2992 pr_2741 pr_251
  · exact from_witness (by decide) practical_2982 pr_2753 pr_229
  · exact from_witness (by decide) practical_3120 pr_2617 pr_503
  · exact from_witness (by decide) practical_3400 pr_2339 pr_1061
  · exact from_witness (by decide) practical_2940 pr_2801 pr_139
  · exact from_witness (by decide) practical_2940 pr_2803 pr_137
  · exact from_witness (by decide) practical_2992 pr_2753 pr_239
  · exact from_witness (by decide) practical_2970 pr_2777 pr_193
  · exact from_witness (by decide) practical_3066 pr_2683 pr_383
  · exact from_witness (by decide) practical_3400 pr_2351 pr_1049
  · exact from_witness (by decide) practical_3066 pr_2687 pr_379
  · exact from_witness (by decide) practical_3024 pr_2731 pr_293
  · exact from_witness (by decide) practical_2968 pr_2789 pr_179
  · exact from_witness (by decide) practical_2970 pr_2789 pr_181
  · exact from_witness (by decide) practical_2970 pr_2791 pr_179
  · exact from_witness (by decide) practical_3380 pr_2383 pr_997
  · exact from_witness (by decide) practical_3066 pr_2699 pr_367
  · exact from_witness (by decide) practical_2970 pr_2797 pr_173
  · exact from_witness (by decide) practical_2968 pr_2801 pr_167
  · exact from_witness (by decide) practical_2982 pr_2789 pr_193
  · exact from_witness (by decide) practical_2940 pr_2833 pr_107
  · exact from_witness (by decide) practical_3392 pr_2383 pr_1009

private theorem rows_2889 (n : ℕ) (hl : 2889 ≤ n) (hh : n ≤ 2920) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_2940 pr_2837 pr_103
  · exact from_witness (by decide) practical_3066 pr_2713 pr_353
  · exact from_witness (by decide) practical_3400 pr_2381 pr_1019
  · exact from_witness (by decide) practical_2940 pr_2843 pr_97
  · exact from_witness (by decide) practical_3066 pr_2719 pr_347
  · exact from_witness (by decide) practical_2968 pr_2819 pr_149
  · exact from_witness (by decide) practical_2970 pr_2819 pr_151
  · exact from_witness (by decide) practical_2940 pr_2851 pr_89
  · exact from_witness (by decide) practical_2992 pr_2801 pr_191
  · exact from_witness (by decide) practical_3066 pr_2729 pr_337
  · exact from_witness (by decide) practical_2940 pr_2857 pr_83
  · exact from_witness (by decide) practical_3388 pr_2411 pr_977
  · exact from_witness (by decide) practical_2940 pr_2861 pr_79
  · exact from_witness (by decide) practical_2970 pr_2833 pr_137
  · exact from_witness (by decide) practical_2968 pr_2837 pr_131
  · exact from_witness (by decide) practical_3120 pr_2687 pr_433
  · exact from_witness (by decide) practical_3120 pr_2689 pr_431
  · exact from_witness (by decide) practical_2992 pr_2819 pr_173
  · exact from_witness (by decide) practical_2970 pr_2843 pr_127
  · exact from_witness (by decide) practical_3066 pr_2749 pr_317
  · exact from_witness (by decide) practical_3040 pr_2777 pr_263
  · exact from_witness (by decide) practical_2940 pr_2879 pr_61
  · exact from_witness (by decide) practical_3552 pr_2269 pr_1283
  · exact from_witness (by decide) practical_3400 pr_2423 pr_977
  · exact from_witness (by decide) practical_3234 pr_2591 pr_643
  · exact from_witness (by decide) practical_2940 pr_2887 pr_53
  · exact from_witness (by decide) practical_2968 pr_2861 pr_107
  · exact from_witness (by decide) practical_2970 pr_2861 pr_109
  · exact from_witness (by decide) practical_2982 pr_2851 pr_131
  · exact from_witness (by decide) practical_2992 pr_2843 pr_149
  · exact from_witness (by decide) practical_2940 pr_2897 pr_43
  · exact from_witness (by decide) practical_3120 pr_2719 pr_401

private theorem rows_2921 (n : ℕ) (hl : 2921 ≤ n) (hh : n ≤ 2952) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_3040 pr_2801 pr_239
  · exact from_witness (by decide) practical_2940 pr_2903 pr_37
  · exact from_witness (by decide) practical_3552 pr_2293 pr_1259
  · exact from_witness (by decide) practical_2968 pr_2879 pr_89
  · exact from_witness (by decide) practical_2940 pr_2909 pr_31
  · exact from_witness (by decide) practical_3234 pr_2617 pr_617
  · exact from_witness (by decide) practical_2992 pr_2861 pr_131
  · exact from_witness (by decide) practical_3066 pr_2789 pr_277
  · exact from_witness (by decide) practical_2940 pr_2917 pr_23
  · exact from_witness (by decide) practical_3400 pr_2459 pr_941
  · exact from_witness (by decide) practical_3120 pr_2741 pr_379
  · exact from_witness (by decide) practical_3066 pr_2797 pr_269
  · exact from_witness (by decide) practical_2968 pr_2897 pr_71
  · exact from_witness (by decide) practical_2940 pr_2927 pr_13
  · exact from_witness (by decide) practical_3066 pr_2803 pr_263
  · exact from_witness (by decide) practical_2992 pr_2879 pr_113
  · exact from_witness (by decide) practical_2970 pr_2903 pr_67
  · exact from_witness (by decide) practical_3024 pr_2851 pr_173
  · exact from_witness (by decide) practical_2968 pr_2909 pr_59
  · exact from_witness (by decide) practical_2970 pr_2909 pr_61
  · exact from_witness (by decide) practical_3234 pr_2647 pr_587
  · exact from_witness (by decide) practical_3040 pr_2843 pr_197
  · exact from_witness (by decide) practical_2982 pr_2903 pr_79
  · exact from_witness (by decide) practical_2970 pr_2917 pr_53
  · exact from_witness (by decide) practical_3608 pr_2281 pr_1327
  · exact from_witness (by decide) practical_3234 pr_2657 pr_577
  · exact from_witness (by decide) practical_3186 pr_2707 pr_479
  · exact from_witness (by decide) practical_2992 pr_2903 pr_89
  · exact from_witness (by decide) practical_2970 pr_2927 pr_43
  · exact from_witness (by decide) practical_3066 pr_2833 pr_233
  · exact from_witness (by decide) practical_2992 pr_2909 pr_83
  · exact from_witness (by decide) practical_3066 pr_2837 pr_229

private theorem rows_2953 (n : ℕ) (hl : 2953 ≤ n) (hh : n ≤ 2984) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_3234 pr_2671 pr_563
  · exact from_witness (by decide) practical_2968 pr_2939 pr_29
  · exact from_witness (by decide) practical_2970 pr_2939 pr_31
  · exact from_witness (by decide) practical_3234 pr_2677 pr_557
  · exact from_witness (by decide) practical_4592 pr_1321 pr_3271
  · exact from_witness (by decide) practical_3186 pr_2729 pr_457
  · exact from_witness (by decide) practical_4428 pr_1489 pr_2939
  · exact from_witness (by decide) practical_3388 pr_2531 pr_857
  · exact from_witness (by decide) practical_3234 pr_2687 pr_547
  · exact from_witness (by decide) practical_2970 pr_2953 pr_17
  · exact from_witness (by decide) practical_2968 pr_2957 pr_11
  · exact from_witness (by decide) practical_2970 pr_2957 pr_13
  · exact from_witness (by decide) practical_3180 pr_2749 pr_431
  · exact from_witness (by decide) practical_2992 pr_2939 pr_53
  · exact from_witness (by decide) practical_2970 pr_2963 pr_7
  · exact from_witness (by decide) practical_2982 pr_2953 pr_29
  · exact from_witness (by decide) practical_3388 pr_2549 pr_839
  · exact from_witness (by decide) practical_3186 pr_2753 pr_433
  · exact from_witness (by decide) practical_3552 pr_2389 pr_1163
  · exact from_witness (by decide) practical_3040 pr_2903 pr_137
  · exact from_witness (by decide) practical_3234 pr_2711 pr_523
  · exact from_witness (by decide) practical_3234 pr_2713 pr_521
  · exact from_witness (by decide) practical_3040 pr_2909 pr_131
  · exact from_witness (by decide) practical_2982 pr_2969 pr_13
  · exact from_witness (by decide) practical_3066 pr_2887 pr_179
  · exact from_witness (by decide) practical_2992 pr_2963 pr_29
  · exact from_witness (by decide) practical_3120 pr_2837 pr_283
  · exact from_witness (by decide) practical_4428 pr_1531 pr_2897
  · exact from_witness (by decide) practical_2992 pr_2969 pr_23
  · exact from_witness (by decide) practical_3120 pr_2843 pr_277
  · exact from_witness (by decide) practical_3234 pr_2731 pr_503
  · exact from_witness (by decide) practical_3040 pr_2927 pr_113

private theorem rows_2985 (n : ℕ) (hl : 2985 ≤ n) (hh : n ≤ 3000) : 0 < a n := by
  interval_cases n
  · exact from_witness (by decide) practical_3066 pr_2903 pr_163
  · exact from_witness (by decide) practical_3120 pr_2851 pr_269
  · exact from_witness (by decide) practical_3380 pr_2593 pr_787
  · exact from_witness (by decide) practical_3066 pr_2909 pr_157
  · exact from_witness (by decide) practical_3120 pr_2857 pr_263
  · exact from_witness (by decide) practical_3040 pr_2939 pr_101
  · exact from_witness (by decide) practical_3024 pr_2957 pr_67
  · exact from_witness (by decide) practical_3066 pr_2917 pr_149
  · exact from_witness (by decide) practical_3608 pr_2377 pr_1231
  · exact from_witness (by decide) practical_3024 pr_2963 pr_61
  · exact from_witness (by decide) practical_3186 pr_2803 pr_383
  · exact from_witness (by decide) practical_3400 pr_2591 pr_809
  · exact from_witness (by decide) practical_3066 pr_2927 pr_139
  · exact from_witness (by decide) practical_3024 pr_2971 pr_53
  · exact from_witness (by decide) practical_3040 pr_2957 pr_83
  · exact from_witness (by decide) practical_3120 pr_2879 pr_241

private theorem group_9 (n : ℕ) (hl : 9 ≤ n) (hh : n ≤ 392) : 0 < a n := by
  by_cases h40 : n ≤ 40
  · exact rows_9 n (by omega) h40
  by_cases h72 : n ≤ 72
  · exact rows_41 n (by omega) h72
  by_cases h104 : n ≤ 104
  · exact rows_73 n (by omega) h104
  by_cases h136 : n ≤ 136
  · exact rows_105 n (by omega) h136
  by_cases h168 : n ≤ 168
  · exact rows_137 n (by omega) h168
  by_cases h200 : n ≤ 200
  · exact rows_169 n (by omega) h200
  by_cases h232 : n ≤ 232
  · exact rows_201 n (by omega) h232
  by_cases h264 : n ≤ 264
  · exact rows_233 n (by omega) h264
  by_cases h296 : n ≤ 296
  · exact rows_265 n (by omega) h296
  by_cases h328 : n ≤ 328
  · exact rows_297 n (by omega) h328
  by_cases h360 : n ≤ 360
  · exact rows_329 n (by omega) h360
  exact rows_361 n (by omega) hh

private theorem group_393 (n : ℕ) (hl : 393 ≤ n) (hh : n ≤ 776) : 0 < a n := by
  by_cases h424 : n ≤ 424
  · exact rows_393 n (by omega) h424
  by_cases h456 : n ≤ 456
  · exact rows_425 n (by omega) h456
  by_cases h488 : n ≤ 488
  · exact rows_457 n (by omega) h488
  by_cases h520 : n ≤ 520
  · exact rows_489 n (by omega) h520
  by_cases h552 : n ≤ 552
  · exact rows_521 n (by omega) h552
  by_cases h584 : n ≤ 584
  · exact rows_553 n (by omega) h584
  by_cases h616 : n ≤ 616
  · exact rows_585 n (by omega) h616
  by_cases h648 : n ≤ 648
  · exact rows_617 n (by omega) h648
  by_cases h680 : n ≤ 680
  · exact rows_649 n (by omega) h680
  by_cases h712 : n ≤ 712
  · exact rows_681 n (by omega) h712
  by_cases h744 : n ≤ 744
  · exact rows_713 n (by omega) h744
  exact rows_745 n (by omega) hh

private theorem group_777 (n : ℕ) (hl : 777 ≤ n) (hh : n ≤ 1160) : 0 < a n := by
  by_cases h808 : n ≤ 808
  · exact rows_777 n (by omega) h808
  by_cases h840 : n ≤ 840
  · exact rows_809 n (by omega) h840
  by_cases h872 : n ≤ 872
  · exact rows_841 n (by omega) h872
  by_cases h904 : n ≤ 904
  · exact rows_873 n (by omega) h904
  by_cases h936 : n ≤ 936
  · exact rows_905 n (by omega) h936
  by_cases h968 : n ≤ 968
  · exact rows_937 n (by omega) h968
  by_cases h1000 : n ≤ 1000
  · exact rows_969 n (by omega) h1000
  by_cases h1032 : n ≤ 1032
  · exact rows_1001 n (by omega) h1032
  by_cases h1064 : n ≤ 1064
  · exact rows_1033 n (by omega) h1064
  by_cases h1096 : n ≤ 1096
  · exact rows_1065 n (by omega) h1096
  by_cases h1128 : n ≤ 1128
  · exact rows_1097 n (by omega) h1128
  exact rows_1129 n (by omega) hh

private theorem group_1161 (n : ℕ) (hl : 1161 ≤ n) (hh : n ≤ 1544) : 0 < a n := by
  by_cases h1192 : n ≤ 1192
  · exact rows_1161 n (by omega) h1192
  by_cases h1224 : n ≤ 1224
  · exact rows_1193 n (by omega) h1224
  by_cases h1256 : n ≤ 1256
  · exact rows_1225 n (by omega) h1256
  by_cases h1288 : n ≤ 1288
  · exact rows_1257 n (by omega) h1288
  by_cases h1320 : n ≤ 1320
  · exact rows_1289 n (by omega) h1320
  by_cases h1352 : n ≤ 1352
  · exact rows_1321 n (by omega) h1352
  by_cases h1384 : n ≤ 1384
  · exact rows_1353 n (by omega) h1384
  by_cases h1416 : n ≤ 1416
  · exact rows_1385 n (by omega) h1416
  by_cases h1448 : n ≤ 1448
  · exact rows_1417 n (by omega) h1448
  by_cases h1480 : n ≤ 1480
  · exact rows_1449 n (by omega) h1480
  by_cases h1512 : n ≤ 1512
  · exact rows_1481 n (by omega) h1512
  exact rows_1513 n (by omega) hh

private theorem group_1545 (n : ℕ) (hl : 1545 ≤ n) (hh : n ≤ 1928) : 0 < a n := by
  by_cases h1576 : n ≤ 1576
  · exact rows_1545 n (by omega) h1576
  by_cases h1608 : n ≤ 1608
  · exact rows_1577 n (by omega) h1608
  by_cases h1640 : n ≤ 1640
  · exact rows_1609 n (by omega) h1640
  by_cases h1672 : n ≤ 1672
  · exact rows_1641 n (by omega) h1672
  by_cases h1704 : n ≤ 1704
  · exact rows_1673 n (by omega) h1704
  by_cases h1736 : n ≤ 1736
  · exact rows_1705 n (by omega) h1736
  by_cases h1768 : n ≤ 1768
  · exact rows_1737 n (by omega) h1768
  by_cases h1800 : n ≤ 1800
  · exact rows_1769 n (by omega) h1800
  by_cases h1832 : n ≤ 1832
  · exact rows_1801 n (by omega) h1832
  by_cases h1864 : n ≤ 1864
  · exact rows_1833 n (by omega) h1864
  by_cases h1896 : n ≤ 1896
  · exact rows_1865 n (by omega) h1896
  exact rows_1897 n (by omega) hh

private theorem group_1929 (n : ℕ) (hl : 1929 ≤ n) (hh : n ≤ 2312) : 0 < a n := by
  by_cases h1960 : n ≤ 1960
  · exact rows_1929 n (by omega) h1960
  by_cases h1992 : n ≤ 1992
  · exact rows_1961 n (by omega) h1992
  by_cases h2024 : n ≤ 2024
  · exact rows_1993 n (by omega) h2024
  by_cases h2056 : n ≤ 2056
  · exact rows_2025 n (by omega) h2056
  by_cases h2088 : n ≤ 2088
  · exact rows_2057 n (by omega) h2088
  by_cases h2120 : n ≤ 2120
  · exact rows_2089 n (by omega) h2120
  by_cases h2152 : n ≤ 2152
  · exact rows_2121 n (by omega) h2152
  by_cases h2184 : n ≤ 2184
  · exact rows_2153 n (by omega) h2184
  by_cases h2216 : n ≤ 2216
  · exact rows_2185 n (by omega) h2216
  by_cases h2248 : n ≤ 2248
  · exact rows_2217 n (by omega) h2248
  by_cases h2280 : n ≤ 2280
  · exact rows_2249 n (by omega) h2280
  exact rows_2281 n (by omega) hh

private theorem group_2313 (n : ℕ) (hl : 2313 ≤ n) (hh : n ≤ 2696) : 0 < a n := by
  by_cases h2344 : n ≤ 2344
  · exact rows_2313 n (by omega) h2344
  by_cases h2376 : n ≤ 2376
  · exact rows_2345 n (by omega) h2376
  by_cases h2408 : n ≤ 2408
  · exact rows_2377 n (by omega) h2408
  by_cases h2440 : n ≤ 2440
  · exact rows_2409 n (by omega) h2440
  by_cases h2472 : n ≤ 2472
  · exact rows_2441 n (by omega) h2472
  by_cases h2504 : n ≤ 2504
  · exact rows_2473 n (by omega) h2504
  by_cases h2536 : n ≤ 2536
  · exact rows_2505 n (by omega) h2536
  by_cases h2568 : n ≤ 2568
  · exact rows_2537 n (by omega) h2568
  by_cases h2600 : n ≤ 2600
  · exact rows_2569 n (by omega) h2600
  by_cases h2632 : n ≤ 2632
  · exact rows_2601 n (by omega) h2632
  by_cases h2664 : n ≤ 2664
  · exact rows_2633 n (by omega) h2664
  exact rows_2665 n (by omega) hh

private theorem group_2697 (n : ℕ) (hl : 2697 ≤ n) (hh : n ≤ 3000) : 0 < a n := by
  by_cases h2728 : n ≤ 2728
  · exact rows_2697 n (by omega) h2728
  by_cases h2760 : n ≤ 2760
  · exact rows_2729 n (by omega) h2760
  by_cases h2792 : n ≤ 2792
  · exact rows_2761 n (by omega) h2792
  by_cases h2824 : n ≤ 2824
  · exact rows_2793 n (by omega) h2824
  by_cases h2856 : n ≤ 2856
  · exact rows_2825 n (by omega) h2856
  by_cases h2888 : n ≤ 2888
  · exact rows_2857 n (by omega) h2888
  by_cases h2920 : n ≤ 2920
  · exact rows_2889 n (by omega) h2920
  by_cases h2952 : n ≤ 2952
  · exact rows_2921 n (by omega) h2952
  by_cases h2984 : n ≤ 2984
  · exact rows_2953 n (by omega) h2984
  exact rows_2985 n (by omega) hh

private theorem finite_range_proof (n : ℕ) (hl : 8 < n) (hh : n ≤ 3000) : 0 < a n := by
  by_cases h392 : n ≤ 392
  · exact group_9 n (by omega) h392
  by_cases h776 : n ≤ 776
  · exact group_393 n (by omega) h776
  by_cases h1160 : n ≤ 1160
  · exact group_777 n (by omega) h1160
  by_cases h1544 : n ≤ 1544
  · exact group_1161 n (by omega) h1544
  by_cases h1928 : n ≤ 1928
  · exact group_1545 n (by omega) h1928
  by_cases h2312 : n ≤ 2312
  · exact group_1929 n (by omega) h2312
  by_cases h2696 : n ≤ 2696
  · exact group_2313 n (by omega) h2696
  exact group_2697 n (by omega) hh

end OMA.S_oeis_a209315

theorem OMA.solution : OMA.R_oeis_a209315_R1.H1 := OMA.S_oeis_a209315.finite_range_proof
