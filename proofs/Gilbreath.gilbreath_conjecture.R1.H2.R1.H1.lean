import OMAReductions.R_Gilbreath_gilbreath_conjecture_R1_H2_R1

-- Step Gilbreath.gilbreath_conjecture.R1.H2.R1.H1
/-! Gilbreath's array for the first `502` primes, evaluated by the kernel. The primes `p_0, …, p_501`
(`p_501 = 3583`) are identified through `Nat.nth_count`: each listed value is prime and no number strictly
between consecutive listed values is prime, so `Nat.count Nat.Prime (P j) = j`. Rows of absolute differences
are computed on lists (`zipWith`), which agree with `Gilbreath.d` entrywise. -/
namespace OMA.P_Gilbreath_R1_H2_R1_H1

/-- The first `502` primes. -/
def P : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
    197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
    311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
    431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547,
    557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
    661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797,
    809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929,
    937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039,
    1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153,
    1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279,
    1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409,
    1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499,
    1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613,
    1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741,
    1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873,
    1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999,
    2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113,
    2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251,
    2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371,
    2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477,
    2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647,
    2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731,
    2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857,
    2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001,
    3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163,
    3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299,
    3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407,
    3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539,
    3541, 3547, 3557, 3559, 3571, 3581, 3583]

theorem hlen : P.length = 502 := by decide +kernel

/-- Trial division up to `60` decides primality below `3600`. -/
theorem prime_of_trial (p : ℕ) (h2 : 2 ≤ p) (hlt : p < 3600)
    (h : ∀ m < 60, 2 ≤ m → m * m ≤ p → p % m ≠ 0) : p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm2 hmle hdvd => ?_⟩
  have hm : m * m ≤ p := Nat.le_sqrt.mp hmle
  have hm60 : m < 60 := by nlinarith
  exact h m hm60 hm2 hm (Nat.mod_eq_zero_of_dvd hdvd)

theorem hprime' : ∀ j < 502, 2 ≤ P.getD j 0 ∧ P.getD j 0 < 3600 ∧
    ∀ m < 60, 2 ≤ m → m * m ≤ P.getD j 0 → P.getD j 0 % m ≠ 0 := by
  decide +kernel

theorem hprime (j : ℕ) (hj : j < 502) : (P.getD j 0).Prime := by
  obtain ⟨h2, hlt, h⟩ := hprime' j hj
  exact prime_of_trial _ h2 hlt h

theorem hmono : ∀ j < 501, P.getD j 0 < P.getD (j + 1) 0 := by decide +kernel

theorem hgap' : ∀ j < 501, ∀ k < P.getD (j + 1) 0 - P.getD j 0, 0 < k →
    ∃ m < 60, 2 ≤ m ∧ m * m ≤ P.getD j 0 + k ∧ (P.getD j 0 + k) % m = 0 := by
  decide +kernel

theorem hgap (j : ℕ) (hj : j < 501) (k : ℕ) (hk : k < P.getD (j + 1) 0 - P.getD j 0) (hk0 : 0 < k) :
    ¬ (P.getD j 0 + k).Prime := by
  obtain ⟨m, _, hm2, hmm, hmod⟩ := hgap' j hj k hk hk0
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hmod) hm2 (by nlinarith)

theorem count_eq : ∀ j < 502, Nat.count Nat.Prime (P.getD j 0) = j := by
  intro j
  induction j with
  | zero => intro _; decide +kernel
  | succ j ih =>
    intro hj
    have hlt := hmono j (by omega)
    obtain ⟨g, hg⟩ : ∃ g, P.getD (j + 1) 0 = P.getD j 0 + g :=
      ⟨_, (Nat.add_sub_cancel' hlt.le).symm⟩
    have hc : Nat.count (fun k => (P.getD j 0 + k).Prime) g = 1 := by
      rw [Nat.count_eq_card_filter_range]
      have hs : (Finset.range g).filter (fun k => (P.getD j 0 + k).Prime) = {0} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hk, hp⟩
          by_contra h0
          exact hgap j (by omega) k (by omega) (Nat.pos_of_ne_zero h0) hp
        · rintro rfl
          exact ⟨by omega, by simpa using hprime j (by omega)⟩
      rw [hs, Finset.card_singleton]
    rw [hg, Nat.count_add, ih (by omega), hc]

theorem nth_eq (j : ℕ) (hj : j < 502) : Nat.nth Nat.Prime j = P.getD j 0 := by
  have h := Nat.nth_count (hprime j hj)
  rwa [count_eq j hj] at h

/-- Absolute difference on `ℕ`. -/
def adiff (a b : ℕ) : ℕ := if a ≤ b then b - a else a - b

theorem adiff_eq (a b : ℕ) : adiff a b = Int.natAbs ((b : ℤ) - a) := by
  unfold adiff
  split_ifs with h
  · rw [← Nat.cast_sub h]; rfl
  · rw [show ((b : ℤ) - a) = -((a - b : ℕ) : ℤ) by push_cast [Nat.le_of_not_le h]; ring,
      Int.natAbs_neg]; rfl

/-- One row of absolute differences. -/
def rowC (l : List ℕ) : List ℕ := List.zipWith adiff l l.tail

theorem rowC_length (l : List ℕ) : (rowC l).length = l.length - 1 := by
  simp [rowC]

theorem rowC_getD (l : List ℕ) (j : ℕ) (hj : j + 1 < l.length) :
    (rowC l).getD j 0 = Int.natAbs ((l.getD (j + 1) 0 : ℤ) - l.getD j 0) := by
  have h1 : j < (rowC l).length := by rw [rowC_length]; omega
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by omega),
    ← adiff_eq]
  simp [rowC, List.getElem_zipWith, List.getElem_tail]

theorem rows_length : ∀ k, (rowC^[k] P).length = 502 - k := by
  intro k
  induction k with
  | zero => simp [hlen]
  | succ k ih => rw [Function.iterate_succ_apply', rowC_length, ih]; omega

theorem d_eq : ∀ k j, j + k < 502 → Gilbreath.d k j = (rowC^[k] P).getD j 0 := by
  intro k
  induction k with
  | zero => intro j hj; simpa [Gilbreath.d] using nth_eq j (by omega)
  | succ k ih =>
    intro j hj
    rw [Function.iterate_succ_apply', rowC_getD _ _ (by rw [rows_length]; omega),
      ← ih j (by omega), ← ih (j + 1) (by omega)]
    rfl

end OMA.P_Gilbreath_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R1.H1 := by
  rw [OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R1.H1, OMA.P_Gilbreath_R1_H2_R1_H1.d_eq 500 0 (by norm_num),
    OMA.P_Gilbreath_R1_H2_R1_H1.d_eq 500 1 (by norm_num)]
  decide +kernel
