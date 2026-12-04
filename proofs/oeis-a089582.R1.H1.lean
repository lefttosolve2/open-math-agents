import OMAReductions.R_oeis_a089582_R1

open OMA.S_oeis_a089582

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]

private lemma smallPrimes_cover : ∀ q < 61, q.Prime → q ∈ smallPrimes := by decide +kernel
private lemma smallPrimes_ge2 : ∀ q ∈ smallPrimes, 2 ≤ q := by decide +kernel

private def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && smallPrimes.all (fun q => decide (p < q * q ∨ p % q ≠ 0))

private lemma isPrimeB_sound (p : ℕ) (hp : p < 3721) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨hp2, hall⟩
  by_contra hnp
  have h1 : p ≠ 1 := by omega
  have hmf : p.minFac.Prime := Nat.minFac_prime h1
  have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hlt : p.minFac < 61 := by nlinarith
  have hmem : p.minFac ∈ smallPrimes := smallPrimes_cover p.minFac hlt hmf
  have hq := hall p.minFac hmem
  have hdvd : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
  rcases hq with hlt2 | hne
  · nlinarith
  · exact hne hdvd

private lemma isPrimeB_complete (p : ℕ) (hp : p.Prime) : isPrimeB p = true := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hp.two_le, fun q hq => ?_⟩
  by_cases hlt : p < q * q
  · exact Or.inl hlt
  · right
    intro hmod
    have hq2 := smallPrimes_ge2 q hq
    rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl
    · omega
    · nlinarith

private def primes501 : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
  179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
  283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
  419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541,
  547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
  661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809,
  811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
  947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069,
  1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223,
  1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373,
  1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511,
  1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657,
  1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811,
  1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987,
  1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129,
  2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287,
  2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423,
  2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617,
  2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741,
  2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903,
  2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079,
  3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257,
  3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413,
  3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571,
  3581
]

private def checkSeq : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, [] => true
  | 0, _, _, _ :: _ => false
  | fuel + 1, _, _, [] => true
  | fuel + 1, m, c, p :: rest =>
    if isPrimeB m then
      decide (m = p ∧ m < 3721) && checkSeq fuel (m + 1) (c + 1) rest
    else
      decide (m < 3721) && checkSeq fuel (m + 1) c (p :: rest)

private lemma checkSeq_sound : ∀ (fuel m c : ℕ) (L : List ℕ),
    c = Nat.count Nat.Prime m →
    checkSeq fuel m c L = true →
    ∀ j : ℕ, j < L.length → Nat.nth Nat.Prime (c + j) = L.getD j 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro m c L _ h j hj
    cases L with
    | nil => simp at hj
    | cons _ _ => simp [checkSeq] at h
  | succ f ih =>
    intro m c L hc h j hj
    cases L with
    | nil => simp at hj
    | cons p rest =>
      simp only [checkSeq] at h
      split_ifs at h with hpb
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨⟨rfl, hmlt⟩, hrest⟩
        have hmp : m.Prime := isPrimeB_sound m hmlt hpb
        have hc' : c + 1 = Nat.count Nat.Prime (m + 1) := by
          rw [Nat.count_succ, if_pos hmp, hc]
        cases j with
        | zero =>
          simp only [Nat.add_zero, List.getD_cons_zero]
          rw [hc]; exact Nat.nth_count hmp
        | succ j' =>
          simp only [List.getD_cons_succ]
          simp only [List.length_cons] at hj
          rw [show c + (j' + 1) = (c + 1) + j' by omega]
          exact ih (m + 1) (c + 1) rest hc' hrest j' (by omega)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨hmlt, hrest⟩
        have hnp : ¬ m.Prime := fun hp => hpb (isPrimeB_complete m hp)
        have hc' : c = Nat.count Nat.Prime (m + 1) := by
          rw [Nat.count_succ, if_neg hnp, hc, add_zero]
        exact ih (m + 1) c (p :: rest) hc' hrest j hj

private lemma primes501_ok : checkSeq 3586 0 0 primes501 = true := by decide +kernel
private lemma primes501_len : primes501.length = 501 := by decide +kernel

private def diffRow : List ℕ → List ℕ
  | a :: b :: rest => Nat.dist b a :: diffRow (b :: rest)
  | _ => []

private lemma diffRow_length : ∀ (L : List ℕ), (diffRow L).length = L.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest => by
    simp only [diffRow, List.length_cons, diffRow_length (b :: rest)]
    omega

private lemma diffRow_getD : ∀ (L : List ℕ) (i : ℕ), i + 1 < L.length →
    (diffRow L).getD i 0 = Nat.dist (L.getD (i + 1) 0) (L.getD i 0)
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | a :: b :: rest, 0, _ => by simp [diffRow]
  | a :: b :: rest, i + 1, h => by
    simp only [diffRow, List.getD_cons_succ]
    exact diffRow_getD (b :: rest) i (by simp only [List.length_cons] at h ⊢; omega)

private lemma iter_diffRow_length (k : ℕ) (L : List ℕ) :
    (diffRow^[k] L).length = L.length - k := by
  induction k generalizing L with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, diffRow_length]
    omega

private lemma iter_diffRow_eq (k : ℕ) :
    ∀ i : ℕ, i + k < 501 → (diffRow^[k] primes501).getD i 0 = d k i := by
  induction k with
  | zero =>
    intro i hi
    simp only [Function.iterate_zero, id_eq, d]
    have h := checkSeq_sound 3586 0 0 primes501 (by simp) primes501_ok i
    rw [primes501_len, Nat.zero_add] at h
    exact (h hi).symm
  | succ k ih =>
    intro i hi
    rw [Function.iterate_succ_apply']
    have hlen : (diffRow^[k] primes501).length = 501 - k := by
      rw [iter_diffRow_length, primes501_len]
    have hdist : d (k + 1) i = Nat.dist (d k (i + 1)) (d k i) := by
      show Int.natAbs ((d k (i + 1) : ℤ) - (d k i : ℤ)) = Nat.dist (d k (i + 1)) (d k i)
      unfold Nat.dist
      omega
    rw [hdist, diffRow_getD _ _ (by rw [hlen]; omega), ih i (by omega), ih (i + 1) (by omega)]

private def checkRows : ℕ → List ℕ → Bool
  | 0, _ => true
  | steps + 1, row =>
    let next := diffRow row
    decide (next.getD 0 0 = 1) && checkRows steps next

private lemma checkRows_sound : ∀ (steps : ℕ) (row : List ℕ),
    checkRows steps row = true →
    ∀ j : ℕ, 1 ≤ j → j ≤ steps → (diffRow^[j] row).getD 0 0 = 1 := by
  intro steps
  induction steps with
  | zero => intro _ _ j h1 h2; omega
  | succ s ih =>
    intro row h j h1 h2
    simp only [checkRows, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hj1 : j = 1
    · subst hj1; simpa using h.1
    · have hj' : j = (j - 1) + 1 := by omega
      rw [hj', Function.iterate_succ_apply]
      exact ih (diffRow row) h.2 (j - 1) (by omega) (by omega)

private lemma rows_ok : checkRows 500 primes501 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a089582_R1.H1 := by
  intro k hk1 hk500
  rw [← iter_diffRow_eq k 0 (by omega)]
  exact checkRows_sound 500 primes501 rows_ok k hk1 hk500
