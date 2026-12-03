import OMAReductions.R_oeis_a394657_R1

-- Greedy sequence and finite range from the merged oeis-a394657 statement
-- and reduction R1, Apache-2.0.
open OMA.S_oeis_a394657

namespace GrimmPrefix

-- Above 105 and up to 11000 a composite has a prime factor dividing 105!.
private def primeTest (n : ℕ) : Bool :=
  if n ≤ 105 then decide n.Prime else decide (n.Coprime (Nat.factorial 105))

private theorem primeTest_spec {n : ℕ} (hn : n ≤ 11000) : primeTest n = true ↔ n.Prime := by
  unfold primeTest
  split
  · simp
  · rename_i h
    simp only [decide_eq_true_eq]
    constructor
    · intro hc
      by_contra hcomp
      have hf := (Nat.coprime_factorial_iff (by omega : n ≠ 1)).mp hc
      have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hcomp
      nlinarith [show 106 ≤ n.minFac by omega]
    · exact fun hp ↦ hp.coprime_factorial_of_lt (by omega)

private def gaps : List ℕ :=
  (List.range 9).flatMap fun a ↦ (List.range 6).map fun b ↦ 2 ^ a * 3 ^ b

private theorem gap_spec {d : ℕ} (hd : d ≤ 324) : d ∈ gaps ↔ is3Smooth d := by
  simp only [gaps, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨a, _, b, _, rfl⟩
    exact ⟨a, b, rfl⟩
  · rintro ⟨a, b, rfl⟩
    have ha : 2 ^ a ≤ (2 : ℕ) ^ a * 3 ^ b := Nat.le_mul_of_pos_right _ (by positivity)
    have hb : 3 ^ b ≤ (2 : ℕ) ^ a * 3 ^ b := Nat.le_mul_of_pos_left _ (by positivity)
    refine ⟨a, ?_, b, ?_, rfl⟩
    · by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 2) h
      omega
    · by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 3) h
      omega

-- Scan the smooth gaps in order, stopping at the proposed gap.
private def sortedGaps : List ℕ :=
  [1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 27, 32, 36, 48, 54, 64, 72, 81, 96, 108, 128, 144,
   162, 192, 216, 243, 256, 288, 324]

private theorem sorted_spec {d : ℕ} (hd : d ≤ 324) : d ∈ sortedGaps ↔ is3Smooth d := by
  rw [← gap_spec hd]
  constructor
  · intro hm
    have h : sortedGaps.all (fun x ↦ gaps.contains x) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp h d hm)
  · intro hm
    have h : gaps.all (fun x ↦ decide (324 < x) || sortedGaps.contains x) = true := by
      decide +kernel
    have := List.all_eq_true.mp h d hm
    simpa [Nat.not_lt_of_ge hd] using this

private theorem gaps_ordered : sortedGaps.Pairwise (· ≤ ·) := by decide +kernel

private def gapCheck (p size : ℕ) : List ℕ → Bool
  | [] => false
  | d :: ds =>
    if d < size then !primeTest (p+d) && gapCheck p size ds else d == size

private theorem gapCheck_sound {p size : ℕ} {ds : List ℕ} (hs : ds.Pairwise (· ≤ ·))
    (hc : gapCheck p size ds = true) :
    size ∈ ds ∧ ∀ d ∈ ds, d < size → primeTest (p+d) = false := by
  induction ds with
  | nil => simp [gapCheck] at hc
  | cons d ds ih =>
    obtain ⟨hle, htail⟩ := List.pairwise_cons.mp hs
    simp only [gapCheck] at hc
    split at hc
    · obtain ⟨hd, hrest⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨hm, hall⟩ := ih htail hrest
      refine ⟨List.mem_cons_of_mem _ hm, ?_⟩
      intro x hx hlt
      rcases List.mem_cons.mp hx with rfl | hx
      · simpa using hd
      · exact hall x hx hlt
    · have he : d = size := by simpa using hc
      subst size
      refine ⟨List.mem_cons_self, ?_⟩
      intro x hx hlt
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact (Nat.not_le_of_lt hlt (hle x hx)).elim

private def stepOK (p q : ℕ) : Bool :=
  decide (p < q ∧ q ≤ 11000 ∧ q - p ≤ 324) && primeTest q && gapCheck p (q-p) sortedGaps

private theorem step_sound {p q : ℕ} (hp : InGrimm p) (h : stepOK p q = true) : InGrimm q := by
  simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hpq, hq, hd⟩, hprime⟩, hc⟩ := h
  obtain ⟨hgap, hleast⟩ := gapCheck_sound gaps_ordered hc
  apply InGrimm.step p q hp ((primeTest_spec hq).mp hprime) hpq ((sorted_spec hd).mp hgap)
  intro r hpr hrq hr hg
  have hm := (sorted_spec (by omega : r - p ≤ 324)).mpr hg
  have hx := hleast (r-p) hm (by omega)
  rw [show p + (r-p) = r by omega] at hx
  have := (primeTest_spec (by omega : r ≤ 11000)).mpr hr
  simp_all

-- Store each odd chain term as its index i, corresponding to the prime 2*i+1.
private def chainOK (p : ℕ) : List ℕ → Bool
  | [] => true
  | i :: tail => stepOK p (2*i+1) && chainOK (2*i+1) tail

private theorem chain_sound {p : ℕ} {xs : List ℕ} (hp : InGrimm p) (h : chainOK p xs = true) :
    ∀ i ∈ xs, InGrimm (2*i+1) := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp h
    have hx := step_sound hp hs
    exact fun i hi ↦ (List.mem_cons.mp hi).elim (fun e ↦ e ▸ hx) (ih hx ht i)

-- OR together the shifted copies of a bit set, one for each offset in the list.
private def shifts (bits : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => (bits <<< x) ||| shifts bits xs

private theorem shifts_sound {bits n : ℕ} {xs : List ℕ} (h : (shifts bits xs).testBit n = true) :
    ∃ i ∈ xs, i ≤ n ∧ bits.testBit (n-i) = true := by
  induction xs with
  | nil => simp [shifts] at h
  | cons x xs ih =>
    simp only [shifts, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hx | ht
    · exact ⟨x, List.mem_cons_self, hx⟩
    · obtain ⟨i, hi, hil, hb⟩ := ih ht
      exact ⟨i, List.mem_cons_of_mem _ hi, hil, hb⟩

private theorem mask_sound {xs : List ℕ} {n : ℕ} (h : (shifts 1 xs).testBit n = true) :
    n ∈ xs := by
  obtain ⟨i, hi, hil, hb⟩ := shifts_sound h
  have hz : n-i = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hb
  have : n = i := by omega
  rwa [this]

private def terms : List ℕ :=
  [1, 2, 3, 5, 6, 8, 9, 11, 14, 15, 18, 20, 21, 23, 26, 29, 30, 33, 35, 36, 39, 41, 44, 48, 50,
   51, 53, 54, 56, 65, 68, 69, 75, 78, 81, 83, 86, 89, 90, 96, 98, 99, 105, 111, 113, 114, 116,
   119, 120, 128, 131, 134, 135, 138, 140, 141, 153, 155, 156, 158, 174, 176, 179, 183, 186,
   189, 191, 194, 198, 200, 204, 210, 216, 219, 221, 224, 228, 230, 231, 233, 239, 243, 245,
   249, 251, 254, 260, 261, 270, 273, 281, 284, 285, 288, 296, 299, 300, 303, 306, 308, 309,
   315, 321, 323, 326, 329, 330, 336, 338, 341, 345, 354, 363, 366, 369, 371, 375, 378, 380,
   384, 386, 398, 404, 405, 411, 413, 414, 426, 428, 429, 431, 440, 441, 443, 455, 459, 468,
   470, 473, 476, 485, 488, 491, 495, 498, 504, 506, 509, 510, 516, 519, 525, 531, 534, 543,
   545, 546, 548, 551, 554, 558, 561, 564, 576, 585, 593, 596, 600, 606, 608, 611, 614, 615,
   618, 624, 648, 650, 651, 653, 659, 660, 663, 690, 699, 711, 713, 714, 716, 719, 723, 725,
   726, 729, 735, 741, 743, 744, 746, 749, 755, 761, 765, 771, 774, 776, 779, 783, 785, 789,
   791, 800, 803, 804, 806, 809, 810, 813, 831, 833, 834, 846, 848, 849, 861, 870, 873, 876,
   879, 888, 891, 893, 894, 900, 936, 938, 939, 966, 974, 975, 993, 996, 998, 999, 1001, 1005,
   1008, 1014, 1026, 1034, 1040, 1041, 1043, 1044, 1056, 1064, 1065, 1068, 1070, 1071, 1080,
   1089, 1101, 1103, 1106, 1110, 1118, 1119, 1121, 1125, 1133, 1134, 1136, 1140, 1143, 1146,
   1148, 1154, 1155, 1173, 1175, 1178, 1190, 1191, 1194, 1196, 1199, 1205, 1208, 1211, 1220,
   1223, 1229, 1233, 1236, 1238, 1265, 1269, 1271, 1274, 1275, 1278, 1296, 1304, 1308, 1310,
   1316, 1328, 1329, 1331, 1335, 1338, 1341, 1343, 1344, 1346, 1349, 1353, 1355, 1356, 1359,
   1365, 1374, 1376, 1388, 1394, 1395, 1398, 1400, 1401, 1409, 1418, 1421, 1425, 1428, 1430,
   1439, 1443, 1451, 1454, 1458, 1476, 1478, 1481, 1484, 1485, 1509, 1511, 1520, 1524, 1530,
   1533, 1539, 1541, 1544, 1560, 1568, 1584, 1590, 1593, 1595, 1601, 1604, 1608, 1610, 1614,
   1626, 1628, 1629, 1635, 1653, 1656, 1659, 1661, 1664, 1665, 1671, 1673, 1679, 1680, 1686,
   1694, 1695, 1703, 1706, 1724, 1728, 1730, 1731, 1733, 1734, 1758, 1764, 1766, 1769, 1770,
   1773, 1779, 1785, 1791, 1803, 1806, 1808, 1811, 1815, 1818, 1821, 1829, 1835, 1836, 1838,
   1850, 1854, 1863, 1866, 1869, 1896, 1898, 1901, 1910, 1911, 1923, 1925, 1926, 1938, 1940,
   1944, 1953, 1955, 1958, 1959, 1961, 1964, 1965, 1971, 1973, 2000, 2001, 2003, 2006, 2009,
   2010, 2013, 2025, 2028, 2036, 2039, 2045, 2046, 2049, 2055, 2063, 2064, 2066, 2069, 2078,
   2079, 2088, 2100, 2108, 2109, 2115, 2121, 2129, 2130, 2136, 2144, 2148, 2220, 2223, 2225,
   2228, 2231, 2240, 2241, 2253, 2256, 2258, 2259, 2261, 2273, 2274, 2280, 2283, 2291, 2295,
   2298, 2301, 2310, 2318, 2319, 2321, 2324, 2325, 2328, 2331, 2339, 2345, 2351, 2360, 2361,
   2364, 2366, 2375, 2379, 2391, 2393, 2394, 2396, 2399, 2400, 2406, 2408, 2435, 2438, 2444,
   2468, 2471, 2475, 2478, 2484, 2486, 2504, 2505, 2511, 2519, 2525, 2529, 2538, 2540, 2543,
   2549, 2550, 2553, 2556, 2559, 2583, 2585, 2589, 2598, 2604, 2613, 2615, 2616, 2618, 2630,
   2636, 2639, 2640, 2648, 2651, 2654, 2666, 2675, 2693, 2696, 2699, 2703, 2706, 2708, 2709,
   2715, 2718, 2720, 2721, 2724, 2751, 2753, 2759, 2760, 2763, 2765, 2781, 2784, 2786, 2790,
   2826, 2828, 2829, 2841, 2844, 2846, 2850, 2858, 2870, 2871, 2874, 2906, 2910, 2913, 2919,
   2921, 2924, 2925, 2928, 2930, 2933, 2934, 2940, 2948, 2951, 2963, 2969, 2993, 3005, 3014,
   3018, 3021, 3023, 3026, 3044, 3045, 3081, 3099, 3101, 3105, 3108, 3110, 3114, 3123, 3131,
   3134, 3135, 3138, 3150, 3158, 3161, 3164, 3168, 3171, 3179, 3180, 3183, 3186, 3189, 3198,
   3210, 3213, 3225, 3234, 3236, 3240, 3264, 3273, 3275, 3276, 3284, 3285, 3288, 3290, 3299,
   3303, 3309, 3318, 3326, 3329, 3330, 3336, 3339, 3345, 3351, 3354, 3366, 3368, 3380, 3381,
   3389, 3390, 3396, 3414, 3416, 3420, 3428, 3431, 3434, 3435, 3441, 3449, 3453, 3455, 3458,
   3474, 3480, 3483, 3485, 3488, 3491, 3495, 3498, 3500, 3506, 3509, 3513, 3519, 3521, 3539,
   3551, 3554, 3560, 3563, 3564, 3588, 3596, 3605, 3606, 3609, 3618, 3621, 3623, 3626, 3653,
   3654, 3660, 3666, 3674, 3675, 3684, 3696, 3705, 3708, 3716, 3725, 3728, 3729, 3738, 3740,
   3743, 3744, 3753, 3761, 3764, 3768, 3770, 3773, 3774, 3780, 3786, 3788, 3791, 3794, 3795,
   3801, 3803, 3819, 3821, 3824, 3836, 3840, 3843, 3845, 3849, 3851, 3863, 3879, 3911, 3914,
   3920, 3926, 3938, 3939, 3941, 3950, 3953, 3959, 3963, 3966, 3968, 3974, 3975, 3981, 4005,
   4008, 4026, 4029, 4061, 4073, 4085, 4089, 4095, 4104, 4110, 4116, 4118, 4121, 4145, 4146,
   4148, 4164, 4176, 4184, 4188, 4194, 4221, 4223, 4250, 4256, 4260, 4263, 4269, 4271, 4298,
   4299, 4311, 4313, 4314, 4320, 4323, 4331, 4334, 4338, 4340, 4344, 4346, 4349, 4353, 4356,
   4359, 4365, 4368, 4370, 4373, 4376, 4380, 4389, 4391, 4403, 4409, 4410, 4418, 4419, 4431,
   4433, 4481, 4484, 4485, 4503, 4505, 4506, 4514, 4520, 4521, 4524, 4533, 4545, 4551, 4554,
   4563, 4566, 4568, 4580, 4586, 4590, 4593, 4599, 4601, 4604, 4610, 4613, 4619, 4620, 4628,
   4640, 4641, 4659, 4661, 4670, 4671, 4674, 4698, 4701, 4709, 4710, 4716, 4718, 4719, 4731,
   4733, 4736, 4739, 4745, 4748, 4760, 4766, 4769, 4773, 4775, 4793, 4809, 4811, 4814, 4815,
   4821, 4824, 4830, 4838, 4839, 4848, 4860, 4866, 4869, 4871, 4874, 4883, 4884, 4890, 4893,
   4895, 4901, 4905, 4908, 4914, 4916, 4919, 4925, 4928, 4929, 4935, 4941, 4943, 4961, 4964,
   4965, 4974, 4983, 4986, 5004, 5166, 5168, 5171, 5195, 5199, 5226, 5228, 5229, 5231, 5243,
   5249, 5250, 5256, 5264, 5265, 5283, 5315, 5319, 5325, 5328, 5331, 5333, 5345, 5354, 5355,
   5361, 5364, 5366, 5369, 5385, 5394, 5418, 5426, 5429, 5430, 5433, 5441, 5444, 5445, 5451,
   5454, 5478, 5486, 5489, 5493, 5496]

private def anchors : List ℕ :=
  [1, 4403, 510, 4419, 44, 4866, 3725, 138, 5249, 158, 4563, 1421, 5366, 21, 5325, 230, 1779,
   4604, 5385, 4916, 9, 50, 4659, 4610, 585, 614, 4116, 4793, 11, 5264, 99, 455, 5166, 4775,
   1071, 4848, 200, 5333, 3351, 5489, 4929, 90, 2063, 5195, 14, 4524, 3, 5345, 5328, 18, 791,
   5444, 4986, 20, 576, 3509, 4710, 5315, 4505, 5478, 30, 3950]

set_option maxRecDepth 8000 in
private theorem checkedChain : chainOK 2 terms = true := by decide +kernel

private def bits := shifts 1 terms

set_option maxRecDepth 8000 in
private theorem checkedAnchors : (anchors.all fun i ↦ bits.testBit i) = true := by decide +kernel

-- If p=2*i+1 and q=2*j+1 then n-1=i+j. Check bits 2 through 9999.
set_option maxRecDepth 8000 in
private theorem checkedCover :
    ((shifts bits anchors >>> 2) &&& (2^9998-1)) = 2^9998-1 := by decide +kernel

private theorem term_of_bit {i : ℕ} (h : bits.testBit i = true) : InGrimm (2*i+1) :=
  chain_sound InGrimm.start checkedChain i (mask_sound h)

private theorem solve {n : ℕ} (hl : 3 ≤ n) (hu : n ≤ 10000) :
    ∃ p q, InGrimm p ∧ InGrimm q ∧ p+q = 2*n := by
  have hc := congrArg (fun m : ℕ ↦ m.testBit (n-3)) checkedCover
  have hk : n-3 < 9998 := by omega
  have he : 2+(n-3) = n-1 := by omega
  change (((shifts bits anchors >>> 2) &&& (2^9998-1)).testBit (n-3)) = _ at hc
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, hk,
    decide_true, Bool.and_true, he] at hc
  obtain ⟨i, hi, hil, hj⟩ := shifts_sound hc
  have hp := term_of_bit (List.all_eq_true.mp checkedAnchors i hi)
  exact ⟨_, _, hp, term_of_bit hj, by omega⟩

end GrimmPrefix

theorem OMA.solution : OMA.R_oeis_a394657_R1.H1 := by
  intro n hl hu
  exact GrimmPrefix.solve hl hu
