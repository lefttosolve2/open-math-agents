import OMAReductions.R_oeis_a319012_R1

-- Step oeis-a319012.R1.H1: hypothesis H1 of reduction oeis-a319012.R1
-- Credit: @Stewasev
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 16 → (IsSquare (OMA.S_oeis_a319012.a n) ↔ n = 2 ∨ n = 3)

/-- The first 256 primes. -/
def OMA.A319012H1.L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619]


lemma OMA.A319012H1.prime_0 : ∀ i < 16, Nat.Prime (OMA.A319012H1.L.getD (0 + i) 0) := by
  decide +kernel

lemma OMA.A319012H1.gap_0 : ∀ i < 16, ∀ m < OMA.A319012H1.L.getD (0 + i + 1) 0,
    OMA.A319012H1.L.getD (0 + i) 0 < m → ¬ Nat.Prime m := by
  decide +kernel

lemma OMA.A319012H1.prime_1 : ∀ i < 16, Nat.Prime (OMA.A319012H1.L.getD (16 + i) 0) := by
  decide +kernel

lemma OMA.A319012H1.gap_1 : ∀ i < 16, ∀ m < OMA.A319012H1.L.getD (16 + i + 1) 0,
    OMA.A319012H1.L.getD (16 + i) 0 < m → ¬ Nat.Prime m := by
  decide +kernel

lemma OMA.A319012H1.prime_2 : ∀ i < 16, Nat.Prime (OMA.A319012H1.L.getD (32 + i) 0) := by
  decide +kernel

lemma OMA.A319012H1.gap_2 : ∀ i < 16, ∀ m < OMA.A319012H1.L.getD (32 + i + 1) 0,
    OMA.A319012H1.L.getD (32 + i) 0 < m → ¬ Nat.Prime m := by
  decide +kernel

lemma OMA.A319012H1.prime_3 : ∀ i < 16, Nat.Prime (OMA.A319012H1.L.getD (48 + i) 0) := by
  decide +kernel

lemma OMA.A319012H1.gap_3 : ∀ i < 16, ∀ m < OMA.A319012H1.L.getD (48 + i + 1) 0,
    OMA.A319012H1.L.getD (48 + i) 0 < m → ¬ Nat.Prime m := by
  decide +kernel

lemma OMA.A319012H1.prime_4 : ∀ i < 16, Nat.Prime (OMA.A319012H1.L.getD (64 + i) 0) := by
  decide +kernel

lemma OMA.A319012H1.gap_4 : ∀ i < 16, ∀ m < OMA.A319012H1.L.getD (64 + i + 1) 0,
    OMA.A319012H1.L.getD (64 + i) 0 < m → ¬ Nat.Prime m := by
  decide +kernel

lemma OMA.A319012H1.prime_5 : ∀ i < 16, Nat.Prime (OMA.A319012H1.L.getD (80 + i) 0) := by
  decide +kernel

lemma OMA.A319012H1.gap_5 : ∀ i < 16, ∀ m < OMA.A319012H1.L.getD (80 + i + 1) 0,
    OMA.A319012H1.L.getD (80 + i) 0 < m → ¬ Nat.Prime m := by
  decide +kernel

lemma OMA.A319012H1.prime_6 : ∀ i < 16, Nat.Prime (OMA.A319012H1.L.getD (96 + i) 0) := by
  decide +kernel

lemma OMA.A319012H1.gap_6 : ∀ i < 16, ∀ m < OMA.A319012H1.L.getD (96 + i + 1) 0,
    OMA.A319012H1.L.getD (96 + i) 0 < m → ¬ Nat.Prime m := by
  decide +kernel

lemma OMA.A319012H1.prime_7 : ∀ i < 16, Nat.Prime (OMA.A319012H1.L.getD (112 + i) 0) := by
  decide +kernel

lemma OMA.A319012H1.gap_7 : ∀ i < 16, ∀ m < OMA.A319012H1.L.getD (112 + i + 1) 0,
    OMA.A319012H1.L.getD (112 + i) 0 < m → ¬ Nat.Prime m := by
  decide +kernel

lemma OMA.A319012H1.prime_8 : ∀ i < 16, Nat.Prime (OMA.A319012H1.L.getD (128 + i) 0) := by
  decide +kernel

lemma OMA.A319012H1.gap_8 : ∀ i < 16, ∀ m < OMA.A319012H1.L.getD (128 + i + 1) 0,
    OMA.A319012H1.L.getD (128 + i) 0 < m → ¬ Nat.Prime m := by
  decide +kernel

lemma OMA.A319012H1.prime_9 : ∀ i < 16, Nat.Prime (OMA.A319012H1.L.getD (144 + i) 0) := by
  decide +kernel

lemma OMA.A319012H1.gap_9 : ∀ i < 16, ∀ m < OMA.A319012H1.L.getD (144 + i + 1) 0,
    OMA.A319012H1.L.getD (144 + i) 0 < m → ¬ Nat.Prime m := by
  decide +kernel

lemma OMA.A319012H1.prime_10 : ∀ i < 16, Nat.Prime (OMA.A319012H1.L.getD (160 + i) 0) := by
  decide +kernel

lemma OMA.A319012H1.gap_10 : ∀ i < 16, ∀ m < OMA.A319012H1.L.getD (160 + i + 1) 0,
    OMA.A319012H1.L.getD (160 + i) 0 < m → ¬ Nat.Prime m := by
  decide +kernel

lemma OMA.A319012H1.prime_11 : ∀ i < 16, Nat.Prime (OMA.A319012H1.L.getD (176 + i) 0) := by
  decide +kernel

lemma OMA.A319012H1.gap_11 : ∀ i < 16, ∀ m < OMA.A319012H1.L.getD (176 + i + 1) 0,
    OMA.A319012H1.L.getD (176 + i) 0 < m → ¬ Nat.Prime m := by
  decide +kernel

lemma OMA.A319012H1.prime_12 : ∀ i < 16, Nat.Prime (OMA.A319012H1.L.getD (192 + i) 0) := by
  decide +kernel

lemma OMA.A319012H1.gap_12 : ∀ i < 16, ∀ m < OMA.A319012H1.L.getD (192 + i + 1) 0,
    OMA.A319012H1.L.getD (192 + i) 0 < m → ¬ Nat.Prime m := by
  decide +kernel

lemma OMA.A319012H1.prime_13 : ∀ i < 16, Nat.Prime (OMA.A319012H1.L.getD (208 + i) 0) := by
  decide +kernel

lemma OMA.A319012H1.gap_13 : ∀ i < 16, ∀ m < OMA.A319012H1.L.getD (208 + i + 1) 0,
    OMA.A319012H1.L.getD (208 + i) 0 < m → ¬ Nat.Prime m := by
  decide +kernel

lemma OMA.A319012H1.prime_14 : ∀ i < 16, Nat.Prime (OMA.A319012H1.L.getD (224 + i) 0) := by
  decide +kernel

lemma OMA.A319012H1.gap_14 : ∀ i < 16, ∀ m < OMA.A319012H1.L.getD (224 + i + 1) 0,
    OMA.A319012H1.L.getD (224 + i) 0 < m → ¬ Nat.Prime m := by
  decide +kernel

lemma OMA.A319012H1.prime_15 : ∀ i < 16, Nat.Prime (OMA.A319012H1.L.getD (240 + i) 0) := by
  decide +kernel

lemma OMA.A319012H1.gap_15 : ∀ i < 15, ∀ m < OMA.A319012H1.L.getD (240 + i + 1) 0,
    OMA.A319012H1.L.getD (240 + i) 0 < m → ¬ Nat.Prime m := by
  decide +kernel

lemma OMA.A319012H1.prime (i : ℕ) (hi : i < 256) : Nat.Prime (OMA.A319012H1.L.getD i 0) := by
  obtain ⟨c, j, hj, rfl⟩ : ∃ c j, j < 16 ∧ i = 16 * c + j := ⟨i / 16, i % 16, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod i 16).symm⟩
  have hc : c < 16 := by omega
  rw [show 16 * c + j = 16 * c + j from rfl]
  interval_cases c
  · simpa using OMA.A319012H1.prime_0 j hj
  · simpa using OMA.A319012H1.prime_1 j hj
  · simpa using OMA.A319012H1.prime_2 j hj
  · simpa using OMA.A319012H1.prime_3 j hj
  · simpa using OMA.A319012H1.prime_4 j hj
  · simpa using OMA.A319012H1.prime_5 j hj
  · simpa using OMA.A319012H1.prime_6 j hj
  · simpa using OMA.A319012H1.prime_7 j hj
  · simpa using OMA.A319012H1.prime_8 j hj
  · simpa using OMA.A319012H1.prime_9 j hj
  · simpa using OMA.A319012H1.prime_10 j hj
  · simpa using OMA.A319012H1.prime_11 j hj
  · simpa using OMA.A319012H1.prime_12 j hj
  · simpa using OMA.A319012H1.prime_13 j hj
  · simpa using OMA.A319012H1.prime_14 j hj
  · simpa using OMA.A319012H1.prime_15 j hj

lemma OMA.A319012H1.gap (i : ℕ) (hi : i < 255) : ∀ m < OMA.A319012H1.L.getD (i + 1) 0,
    OMA.A319012H1.L.getD i 0 < m → ¬ Nat.Prime m := by
  obtain ⟨c, j, hj, rfl⟩ : ∃ c j, j < 16 ∧ i = 16 * c + j := ⟨i / 16, i % 16, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod i 16).symm⟩
  have hc : c < 16 := by omega
  interval_cases c
  · simpa using OMA.A319012H1.gap_0 j (by omega)
  · simpa using OMA.A319012H1.gap_1 j (by omega)
  · simpa using OMA.A319012H1.gap_2 j (by omega)
  · simpa using OMA.A319012H1.gap_3 j (by omega)
  · simpa using OMA.A319012H1.gap_4 j (by omega)
  · simpa using OMA.A319012H1.gap_5 j (by omega)
  · simpa using OMA.A319012H1.gap_6 j (by omega)
  · simpa using OMA.A319012H1.gap_7 j (by omega)
  · simpa using OMA.A319012H1.gap_8 j (by omega)
  · simpa using OMA.A319012H1.gap_9 j (by omega)
  · simpa using OMA.A319012H1.gap_10 j (by omega)
  · simpa using OMA.A319012H1.gap_11 j (by omega)
  · simpa using OMA.A319012H1.gap_12 j (by omega)
  · simpa using OMA.A319012H1.gap_13 j (by omega)
  · simpa using OMA.A319012H1.gap_14 j (by omega)
  · simpa using OMA.A319012H1.gap_15 j (by omega)

lemma OMA.A319012H1.count_between (a b : ℕ) (hab : a < b) (ha : Nat.Prime a)
    (h : ∀ m < b, a < m → ¬ Nat.Prime m) :
    Nat.count Nat.Prime b = Nat.count Nat.Prime a + 1 := by
  have key : ∀ k, a + 1 + k ≤ b → Nat.count Nat.Prime (a + 1 + k) = Nat.count Nat.Prime a + 1 := by
    intro k
    induction k with
    | zero => intro _; rw [Nat.count_succ]; simp [ha]
    | succ k ih =>
      intro hk
      rw [show a + 1 + (k + 1) = (a + 1 + k) + 1 by omega, Nat.count_succ, ih (by omega)]
      simp [h (a + 1 + k) (by omega) (by omega)]
  have := key (b - a - 1) (by omega)
  rwa [show a + 1 + (b - a - 1) = b by omega] at this

lemma OMA.A319012H1.count : ∀ i < 256, Nat.count Nat.Prime (OMA.A319012H1.L.getD i 0) = i := by
  intro i
  induction i with
  | zero => intro _; decide
  | succ i ih =>
    intro hi
    rw [OMA.A319012H1.count_between _ _ ?_ (OMA.A319012H1.prime i (by omega))
      (OMA.A319012H1.gap i (by omega)), ih (by omega)]
    have : ∀ j < 255, OMA.A319012H1.L.getD j 0 < OMA.A319012H1.L.getD (j + 1) 0 := by decide +kernel
    exact this i (by omega)

lemma OMA.A319012H1.nth_eq (i : ℕ) (hi : i < 256) :
    Nat.nth Nat.Prime i = OMA.A319012H1.L.getD i 0 := by
  have := Nat.nth_count (OMA.A319012H1.prime i hi)
  rwa [OMA.A319012H1.count i hi] at this

lemma OMA.A319012H1.table : ∀ n ≤ 16, 1 ≤ n →
    (IsSquare (∑ i ∈ Finset.Icc 1 n, OMA.A319012H1.L.getD (n * (i - 1) + i - 1) 0) ↔ n = 2 ∨ n = 3) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a319012_R1.H1 := by
  intro n h1 h16
  have ha : OMA.S_oeis_a319012.a n =
      ∑ i ∈ Finset.Icc 1 n, OMA.A319012H1.L.getD (n * (i - 1) + i - 1) 0 := by
    unfold OMA.S_oeis_a319012.a
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    apply OMA.A319012H1.nth_eq
    have : n * (i - 1) ≤ 16 * 15 := Nat.mul_le_mul h16 (by omega)
    omega
  rw [ha]
  exact OMA.A319012H1.table n h16 h1
