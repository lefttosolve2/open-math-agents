import OMAReductions.R_oeis_a237130_R1

-- Step H1 of reduction oeis-a237130.R1 (reductions/oeis-a237130.R1.lean)
-- Credit: @julianibarz

namespace OMA.R_oeis_a237130_R1

open OMA.S_oeis_a237130

private def isGoodK (k : ℕ) : Prop :=
  0 < k ∧ (3 * k - 1).Prime ∧ (3 * k + 1).Prime

private def isGoodM (m : ℕ) : Prop :=
  0 < m ∧ (Nat.totient m - 1).Prime ∧ (Nat.totient m + 1).Prime

-- The witness lists are split into blocks for the arithmetic checks.
private def ks1 : List ℕ :=
  [2, 4, 6, 10, 14, 20, 24, 34, 36, 46, 50, 60, 64, 66, 76, 80]

private theorem ks1_spec : ∀ x ∈ ks1, isGoodK x := by
  simp only [ks1, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  norm_num [isGoodK]

private def ks2 : List ℕ :=
  [90, 94, 104, 116, 140, 144, 154, 174, 190, 200, 206, 214, 220, 270, 274, 276]

private theorem ks2_spec : ∀ x ∈ ks2, isGoodK x := by
  simp only [ks2, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  norm_num [isGoodK]

private def ks3 : List ℕ :=
  [286, 294, 340, 344, 350, 354, 364, 384, 410, 426, 430, 434, 440, 476, 484, 494]

private theorem ks3_spec : ∀ x ∈ ks3, isGoodK x := by
  simp only [ks3, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  norm_num [isGoodK]

private def ks4 : List ℕ :=
  [496, 536, 540, 556, 566, 574, 596, 624, 626, 644, 650, 666, 676, 694, 696, 704]

private theorem ks4_spec : ∀ x ∈ ks4, isGoodK x := by
  simp only [ks4, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  norm_num [isGoodK]

private def ks5 : List ℕ :=
  [710, 714, 746, 756, 770, 780, 794, 850, 864, 886, 896, 904, 910, 930, 934, 990]

private theorem ks5_spec : ∀ x ∈ ks5, isGoodK x := by
  simp only [ks5, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  norm_num [isGoodK]

private def ks6 : List ℕ :=
  [1000, 1040, 1056, 1084, 1086, 1100, 1110, 1120, 1124, 1130, 1154, 1156, 1176, 1180, 1186, 1194]

private theorem ks6_spec : ∀ x ∈ ks6, isGoodK x := by
  simp only [ks6, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  norm_num [isGoodK]

private def ks7 : List ℕ :=
  [1224, 1256, 1274, 1284, 1306, 1310, 1334, 1340, 1350, 1364, 1376, 1386, 1406, 1410, 1414, 1420]

private theorem ks7_spec : ∀ x ∈ ks7, isGoodK x := by
  simp only [ks7, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  norm_num [isGoodK]

private def ks8 : List ℕ :=
  [1424, 1446, 1474, 1494, 1506, 1516, 1546, 1550, 1574, 1596, 1600, 1644, 1656, 1670, 1674, 1700]

private theorem ks8_spec : ∀ x ∈ ks8, isGoodK x := by
  simp only [ks8, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  norm_num [isGoodK]

private def ks9 : List ℕ :=
  [1744, 1760, 1806, 1814, 1826, 1834, 1840, 1880, 1884, 1886, 1914, 1950, 1956, 1960, 2030, 2044]

private theorem ks9_spec : ∀ x ∈ ks9, isGoodK x := by
  simp only [ks9, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  norm_num [isGoodK]

private def ks10 : List ℕ :=
  [2066, 2090, 2100, 2120, 2150, 2184, 2190, 2220, 2230, 2234, 2254, 2260, 2264, 2276, 2290, 2316]

private theorem ks10_spec : ∀ x ∈ ks10, isGoodK x := by
  simp only [ks10, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  norm_num [isGoodK]

private def ks11 : List ℕ :=
  [2320, 2376, 2404, 2436, 2444, 2450, 2486, 2496, 2516, 2520, 2530, 2586, 2626, 2650, 2670, 2696]

private theorem ks11_spec : ∀ x ∈ ks11, isGoodK x := by
  simp only [ks11, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  norm_num [isGoodK]

private def ks12 : List ℕ :=
  [2740, 2744, 2764, 2796, 2810, 2846, 2866, 2876, 2940, 2946, 2954, 2990]

private theorem ks12_spec : ∀ x ∈ ks12, isGoodK x := by
  simp only [ks12, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  norm_num [isGoodK]

private def ks : List ℕ :=
  ks1 ++ ks2 ++ ks3 ++ ks4 ++ ks5 ++ ks6 ++ ks7 ++ ks8 ++ ks9 ++ ks10 ++ ks11 ++ ks12

private theorem ks_spec : ∀ x ∈ ks, isGoodK x := by
  simp only [ks, List.forall_mem_append, and_assoc]
  exact ⟨ks1_spec, ks2_spec, ks3_spec, ks4_spec, ks5_spec, ks6_spec, ks7_spec, ks8_spec, ks9_spec,
    ks10_spec, ks11_spec, ks12_spec⟩

-- Each totient is evaluated from the prime powers in its factorization.
private def ms1 : List ℕ :=
  [7, 8, 9, 10, 12, 13, 14, 19]

private theorem ms1_spec : ∀ x ∈ ms1, isGoodM x := by
  simp only [ms1, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have ht : Nat.totient 7 = 6 := by
      rw [Nat.totient_prime (by norm_num : Nat.Prime 7)]
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 8 = 4 := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num,
        Nat.totient_prime_pow (n := 3) (by norm_num : Nat.Prime 2) (by norm_num)]
      norm_num
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 9 = 6 := by
      rw [show (9 : ℕ) = 3 ^ 2 by norm_num,
        Nat.totient_prime_pow (n := 2) (by norm_num : Nat.Prime 3) (by norm_num)]
      norm_num
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 10 = 4 := by
      rw [show (10 : ℕ) = 2 * 5 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (2) (5)),
        Nat.totient_prime (by norm_num : Nat.Prime 2),
        Nat.totient_prime (by norm_num : Nat.Prime 5)]
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 12 = 4 := by
      rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) (3)),
        Nat.totient_prime_pow (n := 2) (by norm_num : Nat.Prime 2) (by norm_num),
        Nat.totient_prime (by norm_num : Nat.Prime 3)]
      norm_num
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 13 = 12 := by
      rw [Nat.totient_prime (by norm_num : Nat.Prime 13)]
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 14 = 6 := by
      rw [show (14 : ℕ) = 2 * 7 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (2) (7)),
        Nat.totient_prime (by norm_num : Nat.Prime 2),
        Nat.totient_prime (by norm_num : Nat.Prime 7)]
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 19 = 18 := by
      rw [Nat.totient_prime (by norm_num : Nat.Prime 19)]
    norm_num [isGoodM, ht]

private def ms2 : List ℕ :=
  [26, 27, 28, 31, 36, 43, 49, 54]

private theorem ms2_spec : ∀ x ∈ ms2, isGoodM x := by
  simp only [ms2, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have ht : Nat.totient 26 = 12 := by
      rw [show (26 : ℕ) = 2 * 13 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (2) (13)),
        Nat.totient_prime (by norm_num : Nat.Prime 2),
        Nat.totient_prime (by norm_num : Nat.Prime 13)]
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 27 = 18 := by
      rw [show (27 : ℕ) = 3 ^ 3 by norm_num,
        Nat.totient_prime_pow (n := 3) (by norm_num : Nat.Prime 3) (by norm_num)]
      norm_num
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 28 = 12 := by
      rw [show (28 : ℕ) = 2 ^ 2 * 7 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) (7)),
        Nat.totient_prime_pow (n := 2) (by norm_num : Nat.Prime 2) (by norm_num),
        Nat.totient_prime (by norm_num : Nat.Prime 7)]
      norm_num
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 31 = 30 := by
      rw [Nat.totient_prime (by norm_num : Nat.Prime 31)]
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 36 = 12 := by
      rw [show (36 : ℕ) = 2 ^ 2 * 3 ^ 2 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) (3 ^ 2)),
        Nat.totient_prime_pow (n := 2) (by norm_num : Nat.Prime 2) (by norm_num),
        Nat.totient_prime_pow (n := 2) (by norm_num : Nat.Prime 3) (by norm_num)]
      norm_num
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 43 = 42 := by
      rw [Nat.totient_prime (by norm_num : Nat.Prime 43)]
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 49 = 42 := by
      rw [show (49 : ℕ) = 7 ^ 2 by norm_num,
        Nat.totient_prime_pow (n := 2) (by norm_num : Nat.Prime 7) (by norm_num)]
      norm_num
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 54 = 18 := by
      rw [show (54 : ℕ) = 2 * 3 ^ 3 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (2) (3 ^ 3)),
        Nat.totient_prime (by norm_num : Nat.Prime 2),
        Nat.totient_prime_pow (n := 3) (by norm_num : Nat.Prime 3) (by norm_num)]
      norm_num
    norm_num [isGoodM, ht]

private def ms3 : List ℕ :=
  [61, 62, 86, 99, 103, 117, 122, 124]

private theorem ms3_spec : ∀ x ∈ ms3, isGoodM x := by
  simp only [ms3, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have ht : Nat.totient 61 = 60 := by
      rw [Nat.totient_prime (by norm_num : Nat.Prime 61)]
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 62 = 30 := by
      rw [show (62 : ℕ) = 2 * 31 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (2) (31)),
        Nat.totient_prime (by norm_num : Nat.Prime 2),
        Nat.totient_prime (by norm_num : Nat.Prime 31)]
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 86 = 42 := by
      rw [show (86 : ℕ) = 2 * 43 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (2) (43)),
        Nat.totient_prime (by norm_num : Nat.Prime 2),
        Nat.totient_prime (by norm_num : Nat.Prime 43)]
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 99 = 60 := by
      rw [show (99 : ℕ) = 3 ^ 2 * 11 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 2) (11)),
        Nat.totient_prime_pow (n := 2) (by norm_num : Nat.Prime 3) (by norm_num),
        Nat.totient_prime (by norm_num : Nat.Prime 11)]
      norm_num
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 103 = 102 := by
      rw [Nat.totient_prime (by norm_num : Nat.Prime 103)]
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 117 = 72 := by
      rw [show (117 : ℕ) = 3 ^ 2 * 13 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 2) (13)),
        Nat.totient_prime_pow (n := 2) (by norm_num : Nat.Prime 3) (by norm_num),
        Nat.totient_prime (by norm_num : Nat.Prime 13)]
      norm_num
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 122 = 60 := by
      rw [show (122 : ℕ) = 2 * 61 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (2) (61)),
        Nat.totient_prime (by norm_num : Nat.Prime 2),
        Nat.totient_prime (by norm_num : Nat.Prime 61)]
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 124 = 60 := by
      rw [show (124 : ℕ) = 2 ^ 2 * 31 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) (31)),
        Nat.totient_prime_pow (n := 2) (by norm_num : Nat.Prime 2) (by norm_num),
        Nat.totient_prime (by norm_num : Nat.Prime 31)]
      norm_num
    norm_num [isGoodM, ht]

private def ms4 : List ℕ :=
  [146, 148, 181, 186, 193, 199, 209, 221]

private theorem ms4_spec : ∀ x ∈ ms4, isGoodM x := by
  simp only [ms4, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have ht : Nat.totient 146 = 72 := by
      rw [show (146 : ℕ) = 2 * 73 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (2) (73)),
        Nat.totient_prime (by norm_num : Nat.Prime 2),
        Nat.totient_prime (by norm_num : Nat.Prime 73)]
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 148 = 72 := by
      rw [show (148 : ℕ) = 2 ^ 2 * 37 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) (37)),
        Nat.totient_prime_pow (n := 2) (by norm_num : Nat.Prime 2) (by norm_num),
        Nat.totient_prime (by norm_num : Nat.Prime 37)]
      norm_num
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 181 = 180 := by
      rw [Nat.totient_prime (by norm_num : Nat.Prime 181)]
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 186 = 60 := by
      rw [show (186 : ℕ) = 2 * 3 * 31 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (2 * 3) (31)),
        Nat.totient_mul (by norm_num : Nat.Coprime (2) (3)),
        Nat.totient_prime (by norm_num : Nat.Prime 2),
        Nat.totient_prime (by norm_num : Nat.Prime 3),
        Nat.totient_prime (by norm_num : Nat.Prime 31)]
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 193 = 192 := by
      rw [Nat.totient_prime (by norm_num : Nat.Prime 193)]
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 199 = 198 := by
      rw [Nat.totient_prime (by norm_num : Nat.Prime 199)]
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 209 = 180 := by
      rw [show (209 : ℕ) = 11 * 19 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (11) (19)),
        Nat.totient_prime (by norm_num : Nat.Prime 11),
        Nat.totient_prime (by norm_num : Nat.Prime 19)]
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 221 = 192 := by
      rw [show (221 : ℕ) = 13 * 17 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (13) (17)),
        Nat.totient_prime (by norm_num : Nat.Prime 13),
        Nat.totient_prime (by norm_num : Nat.Prime 17)]
    norm_num [isGoodM, ht]

private def ms5 : List ℕ :=
  [222, 228, 234, 271, 291, 305, 324, 325]

private theorem ms5_spec : ∀ x ∈ ms5, isGoodM x := by
  simp only [ms5, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have ht : Nat.totient 222 = 72 := by
      rw [show (222 : ℕ) = 2 * 3 * 37 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (2 * 3) (37)),
        Nat.totient_mul (by norm_num : Nat.Coprime (2) (3)),
        Nat.totient_prime (by norm_num : Nat.Prime 2),
        Nat.totient_prime (by norm_num : Nat.Prime 3),
        Nat.totient_prime (by norm_num : Nat.Prime 37)]
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 228 = 72 := by
      rw [show (228 : ℕ) = 2 ^ 2 * 3 * 19 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2 * 3) (19)),
        Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) (3)),
        Nat.totient_prime_pow (n := 2) (by norm_num : Nat.Prime 2) (by norm_num),
        Nat.totient_prime (by norm_num : Nat.Prime 3),
        Nat.totient_prime (by norm_num : Nat.Prime 19)]
      norm_num
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 234 = 72 := by
      rw [show (234 : ℕ) = 2 * 3 ^ 2 * 13 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (2 * 3 ^ 2) (13)),
        Nat.totient_mul (by norm_num : Nat.Coprime (2) (3 ^ 2)),
        Nat.totient_prime (by norm_num : Nat.Prime 2),
        Nat.totient_prime_pow (n := 2) (by norm_num : Nat.Prime 3) (by norm_num),
        Nat.totient_prime (by norm_num : Nat.Prime 13)]
      norm_num
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 271 = 270 := by
      rw [Nat.totient_prime (by norm_num : Nat.Prime 271)]
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 291 = 192 := by
      rw [show (291 : ℕ) = 3 * 97 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (3) (97)),
        Nat.totient_prime (by norm_num : Nat.Prime 3),
        Nat.totient_prime (by norm_num : Nat.Prime 97)]
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 305 = 240 := by
      rw [show (305 : ℕ) = 5 * 61 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (5) (61)),
        Nat.totient_prime (by norm_num : Nat.Prime 5),
        Nat.totient_prime (by norm_num : Nat.Prime 61)]
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 324 = 108 := by
      rw [show (324 : ℕ) = 2 ^ 2 * 3 ^ 4 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) (3 ^ 4)),
        Nat.totient_prime_pow (n := 2) (by norm_num : Nat.Prime 2) (by norm_num),
        Nat.totient_prime_pow (n := 4) (by norm_num : Nat.Prime 3) (by norm_num)]
      norm_num
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 325 = 240 := by
      rw [show (325 : ℕ) = 5 ^ 2 * 13 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (5 ^ 2) (13)),
        Nat.totient_prime_pow (n := 2) (by norm_num : Nat.Prime 5) (by norm_num),
        Nat.totient_prime (by norm_num : Nat.Prime 13)]
      norm_num
    norm_num [isGoodM, ht]

private def ms6 : List ℕ :=
  [357, 416, 442, 458, 481, 482, 495, 594]

private theorem ms6_spec : ∀ x ∈ ms6, isGoodM x := by
  simp only [ms6, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have ht : Nat.totient 357 = 192 := by
      rw [show (357 : ℕ) = 3 * 7 * 17 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (3 * 7) (17)),
        Nat.totient_mul (by norm_num : Nat.Coprime (3) (7)),
        Nat.totient_prime (by norm_num : Nat.Prime 3),
        Nat.totient_prime (by norm_num : Nat.Prime 7),
        Nat.totient_prime (by norm_num : Nat.Prime 17)]
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 416 = 192 := by
      rw [show (416 : ℕ) = 2 ^ 5 * 13 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 5) (13)),
        Nat.totient_prime_pow (n := 5) (by norm_num : Nat.Prime 2) (by norm_num),
        Nat.totient_prime (by norm_num : Nat.Prime 13)]
      norm_num
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 442 = 192 := by
      rw [show (442 : ℕ) = 2 * 13 * 17 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (2 * 13) (17)),
        Nat.totient_mul (by norm_num : Nat.Coprime (2) (13)),
        Nat.totient_prime (by norm_num : Nat.Prime 2),
        Nat.totient_prime (by norm_num : Nat.Prime 13),
        Nat.totient_prime (by norm_num : Nat.Prime 17)]
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 458 = 228 := by
      rw [show (458 : ℕ) = 2 * 229 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (2) (229)),
        Nat.totient_prime (by norm_num : Nat.Prime 2),
        Nat.totient_prime (by norm_num : Nat.Prime 229)]
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 481 = 432 := by
      rw [show (481 : ℕ) = 13 * 37 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (13) (37)),
        Nat.totient_prime (by norm_num : Nat.Prime 13),
        Nat.totient_prime (by norm_num : Nat.Prime 37)]
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 482 = 240 := by
      rw [show (482 : ℕ) = 2 * 241 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (2) (241)),
        Nat.totient_prime (by norm_num : Nat.Prime 2),
        Nat.totient_prime (by norm_num : Nat.Prime 241)]
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 495 = 240 := by
      rw [show (495 : ℕ) = 3 ^ 2 * 5 * 11 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 2 * 5) (11)),
        Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 2) (5)),
        Nat.totient_prime_pow (n := 2) (by norm_num : Nat.Prime 3) (by norm_num),
        Nat.totient_prime (by norm_num : Nat.Prime 5),
        Nat.totient_prime (by norm_num : Nat.Prime 11)]
      norm_num
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 594 = 180 := by
      rw [show (594 : ℕ) = 2 * 3 ^ 3 * 11 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (2 * 3 ^ 3) (11)),
        Nat.totient_mul (by norm_num : Nat.Coprime (2) (3 ^ 3)),
        Nat.totient_prime (by norm_num : Nat.Prime 2),
        Nat.totient_prime_pow (n := 3) (by norm_num : Nat.Prime 3) (by norm_num),
        Nat.totient_prime (by norm_num : Nat.Prime 11)]
      norm_num
    norm_num [isGoodM, ht]

private def ms7 : List ℕ :=
  [620, 626, 657, 661, 738, 840, 900, 909]

private theorem ms7_spec : ∀ x ∈ ms7, isGoodM x := by
  simp only [ms7, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have ht : Nat.totient 620 = 240 := by
      rw [show (620 : ℕ) = 2 ^ 2 * 5 * 31 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2 * 5) (31)),
        Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) (5)),
        Nat.totient_prime_pow (n := 2) (by norm_num : Nat.Prime 2) (by norm_num),
        Nat.totient_prime (by norm_num : Nat.Prime 5),
        Nat.totient_prime (by norm_num : Nat.Prime 31)]
      norm_num
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 626 = 312 := by
      rw [show (626 : ℕ) = 2 * 313 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (2) (313)),
        Nat.totient_prime (by norm_num : Nat.Prime 2),
        Nat.totient_prime (by norm_num : Nat.Prime 313)]
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 657 = 432 := by
      rw [show (657 : ℕ) = 3 ^ 2 * 73 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 2) (73)),
        Nat.totient_prime_pow (n := 2) (by norm_num : Nat.Prime 3) (by norm_num),
        Nat.totient_prime (by norm_num : Nat.Prime 73)]
      norm_num
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 661 = 660 := by
      rw [Nat.totient_prime (by norm_num : Nat.Prime 661)]
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 738 = 240 := by
      rw [show (738 : ℕ) = 2 * 3 ^ 2 * 41 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (2 * 3 ^ 2) (41)),
        Nat.totient_mul (by norm_num : Nat.Coprime (2) (3 ^ 2)),
        Nat.totient_prime (by norm_num : Nat.Prime 2),
        Nat.totient_prime_pow (n := 2) (by norm_num : Nat.Prime 3) (by norm_num),
        Nat.totient_prime (by norm_num : Nat.Prime 41)]
      norm_num
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 840 = 192 := by
      rw [show (840 : ℕ) = 2 ^ 3 * 3 * 5 * 7 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 3 * 3 * 5) (7)),
        Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 3 * 3) (5)),
        Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 3) (3)),
        Nat.totient_prime_pow (n := 3) (by norm_num : Nat.Prime 2) (by norm_num),
        Nat.totient_prime (by norm_num : Nat.Prime 3),
        Nat.totient_prime (by norm_num : Nat.Prime 5),
        Nat.totient_prime (by norm_num : Nat.Prime 7)]
      norm_num
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 900 = 240 := by
      rw [show (900 : ℕ) = 2 ^ 2 * 3 ^ 2 * 5 ^ 2 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2 * 3 ^ 2) (5 ^ 2)),
        Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 2) (3 ^ 2)),
        Nat.totient_prime_pow (n := 2) (by norm_num : Nat.Prime 2) (by norm_num),
        Nat.totient_prime_pow (n := 2) (by norm_num : Nat.Prime 3) (by norm_num),
        Nat.totient_prime_pow (n := 2) (by norm_num : Nat.Prime 5) (by norm_num)]
      norm_num
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 909 = 600 := by
      rw [show (909 : ℕ) = 3 ^ 2 * 101 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 2) (101)),
        Nat.totient_prime_pow (n := 2) (by norm_num : Nat.Prime 3) (by norm_num),
        Nat.totient_prime (by norm_num : Nat.Prime 101)]
      norm_num
    norm_num [isGoodM, ht]

private def ms8 : List ℕ :=
  [946, 954, 993, 1021, 1089, 1241]

private theorem ms8_spec : ∀ x ∈ ms8, isGoodM x := by
  simp only [ms8, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have ht : Nat.totient 946 = 420 := by
      rw [show (946 : ℕ) = 2 * 11 * 43 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (2 * 11) (43)),
        Nat.totient_mul (by norm_num : Nat.Coprime (2) (11)),
        Nat.totient_prime (by norm_num : Nat.Prime 2),
        Nat.totient_prime (by norm_num : Nat.Prime 11),
        Nat.totient_prime (by norm_num : Nat.Prime 43)]
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 954 = 312 := by
      rw [show (954 : ℕ) = 2 * 3 ^ 2 * 53 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (2 * 3 ^ 2) (53)),
        Nat.totient_mul (by norm_num : Nat.Coprime (2) (3 ^ 2)),
        Nat.totient_prime (by norm_num : Nat.Prime 2),
        Nat.totient_prime_pow (n := 2) (by norm_num : Nat.Prime 3) (by norm_num),
        Nat.totient_prime (by norm_num : Nat.Prime 53)]
      norm_num
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 993 = 660 := by
      rw [show (993 : ℕ) = 3 * 331 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (3) (331)),
        Nat.totient_prime (by norm_num : Nat.Prime 3),
        Nat.totient_prime (by norm_num : Nat.Prime 331)]
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 1021 = 1020 := by
      rw [Nat.totient_prime (by norm_num : Nat.Prime 1021)]
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 1089 = 660 := by
      rw [show (1089 : ℕ) = 3 ^ 2 * 11 ^ 2 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 2) (11 ^ 2)),
        Nat.totient_prime_pow (n := 2) (by norm_num : Nat.Prime 3) (by norm_num),
        Nat.totient_prime_pow (n := 2) (by norm_num : Nat.Prime 11) (by norm_num)]
      norm_num
    norm_num [isGoodM, ht]
  · have ht : Nat.totient 1241 = 1152 := by
      rw [show (1241 : ℕ) = 17 * 73 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (17) (73)),
        Nat.totient_prime (by norm_num : Nat.Prime 17),
        Nat.totient_prime (by norm_num : Nat.Prime 73)]
    norm_num [isGoodM, ht]

private def ms : List ℕ :=
  ms1 ++ ms2 ++ ms3 ++ ms4 ++ ms5 ++ ms6 ++ ms7 ++ ms8

private theorem ms_spec : ∀ x ∈ ms, isGoodM x := by
  simp only [ms, List.forall_mem_append, and_assoc]
  exact ⟨ms1_spec, ms2_spec, ms3_spec, ms4_spec, ms5_spec, ms6_spec, ms7_spec, ms8_spec⟩

-- Shifting by each list entry adds that entry to each represented index.
private def shiftUnion (xs : List ℕ) (mask : ℕ) : ℕ :=
  match xs with
  | [] => 0
  | x :: xs => (mask <<< x) ||| shiftUnion xs mask

private def required : ℕ := ((1 <<< 2992) - 1) <<< 9

private def covered : ℕ := shiftUnion ms (shiftUnion ks 1)

set_option maxRecDepth 4096 in
private theorem coverage : covered &&& required = required := by
  rfl


private theorem shiftUnion_sound {xs : List ℕ} {mask n : ℕ}
    (h : (shiftUnion xs mask).testBit n = true) :
    ∃ x ∈ xs, x ≤ n ∧ mask.testBit (n - x) = true := by
  induction xs with
  | nil => simp [shiftUnion] at h
  | cons x xs ih =>
    simp only [shiftUnion, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨x, List.mem_cons_self, h⟩
    · obtain ⟨y, hy, hyn, hyBit⟩ := ih h
      exact ⟨y, List.mem_cons_of_mem _ hy, hyn, hyBit⟩

private theorem range_bit {start width n : ℕ} (hl : start ≤ n) (hu : n - start < width) :
    ((((1 : ℕ) <<< width) - 1) <<< start).testBit n = true := by
  rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
  simp [hl, hu]

private theorem exists_representation {n : ℕ} (hl : 8 < n) (hu : n ≤ 3000) :
    ∃ k m, P n k m := by
  have hrequired : required.testBit n = true :=
    range_bit (show 9 ≤ n by omega) (show n - 9 < 2992 by omega)
  have hbit := congrArg (fun b : ℕ => b.testBit n) coverage
  change (covered &&& required).testBit n = required.testBit n at hbit
  rw [Nat.testBit_and, hrequired, Bool.and_true] at hbit
  obtain ⟨m, hm, hmn, hbit⟩ :=
    shiftUnion_sound (xs := ms) (mask := shiftUnion ks 1) hbit
  obtain ⟨k, hk, hkn, hbit⟩ := shiftUnion_sound (xs := ks) hbit
  change (2 ^ (0 : ℕ) : ℕ).testBit (n - m - k) = true at hbit
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hbit
  obtain ⟨hkpos, hkleft, hkright⟩ := ks_spec k hk
  obtain ⟨hmpos, hmleft, hmright⟩ := ms_spec m hm
  exact ⟨k, m, hkpos, hmpos, by omega, hkleft, hkright, hmleft, hmright⟩

theorem finite_range : H1 := by
  intro n hl hu
  obtain ⟨k, m, h⟩ := exists_representation hl hu
  have hf : {t : ℕ × ℕ | P n t.1 t.2}.Finite := by
    refine (Set.finite_Iic (a := n)).prod (Set.finite_Iic (a := n)) |>.subset ?_
    rintro ⟨i, j⟩ hij
    change P n i j at hij
    change i ≤ n ∧ j ≤ n
    have hsum := hij.2.2.1
    omega
  exact (Set.ncard_pos hf).2 ⟨(k, m), h⟩

end OMA.R_oeis_a237130_R1

theorem OMA.solution : OMA.R_oeis_a237130_R1.H1 := by
  exact OMA.R_oeis_a237130_R1.finite_range

