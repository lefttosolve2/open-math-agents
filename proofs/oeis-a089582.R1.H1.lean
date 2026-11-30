import OMAReductions.R_oeis_a089582_R1
import Mathlib

/-!
The first 501 primes are listed and matched against a trial-division walk through the integers,
which identifies the list with the enumeration of the primes. The rows of absolute differences
are then recomputed from the list by the kernel, and each of the rows 1 to 500 starts with 1.
-/

namespace A089582Bounded

private def trial (n d : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => (n % d != 0) && trial n (d + 1) len

private theorem trial_spec (n d len : ℕ) :
    trial n d len = true ↔ ∀ k : ℕ, d ≤ k → k < d + len → ¬ k ∣ n := by
  induction len generalizing d with
  | zero => simp only [trial, add_zero, true_iff]; omega
  | succ len ih =>
    simp only [trial, Bool.and_eq_true, bne_iff_ne, ih, Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨h, hs⟩ k lo hi
      by_cases eq : k = d
      · simpa [eq] using h
      · exact hs k (by omega) (by omega)
    · intro h
      exact ⟨h d (by omega) (by omega), fun k lo hi => h k (by omega) (by omega)⟩

private def sieve (n : ℕ) : Bool :=
  decide (2 ≤ n) && trial n 2 (n.sqrt - 1)

private theorem sieve_spec (n : ℕ) : sieve n = true ↔ n.Prime := by
  simp only [sieve, Bool.and_eq_true, decide_eq_true_eq, trial_spec]
  constructor
  · rintro ⟨hn, h⟩
    by_contra notPrime
    have fac := Nat.minFac_prime (show n ≠ 1 by omega)
    have hs := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) notPrime)
    exact h n.minFac fac.two_le (by omega) (Nat.minFac_dvd n)
  · intro hp
    refine ⟨hp.two_le, fun k lo hi => ?_⟩
    have sk := Nat.sqrt_lt_self hp.one_lt
    have : k < n := by omega
    exact (Nat.prime_def_lt'.mp hp).2 k lo this


private def walk : ℕ → ℕ → List ℕ → Bool
  | 0, _, l => l.isEmpty
  | fuel + 1, n, l =>
    if sieve n then
      match l with
      | [] => true
      | p :: t => p == n && walk fuel (n + 1) t
    else walk fuel (n + 1) l

private theorem walk_spec (fuel n : ℕ) (l : List ℕ) (h : walk fuel n l = true) (j : ℕ)
    (hj : j < l.length) : Nat.nth Nat.Prime (Nat.count Nat.Prime n + j) = l.getD j 0 := by
  induction fuel generalizing n l j with
  | zero =>
    simp only [walk, List.isEmpty_iff] at h
    subst h
    simp at hj
  | succ fuel ih =>
    unfold walk at h
    by_cases hs : sieve n = true
    · rw [if_pos hs] at h
      have hp : n.Prime := (sieve_spec n).mp hs
      cases l with
      | nil => simp at hj
      | cons p t =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, ht⟩ := h
        cases j with
        | zero => simpa using Nat.nth_count hp
        | succ i =>
          have := ih (p + 1) t ht i (by simpa using hj)
          rw [Nat.count_succ, if_pos hp] at this
          rw [show Nat.count Nat.Prime p + (i + 1) = Nat.count Nat.Prime p + 1 + i by omega, this]
          simp
    · rw [if_neg hs] at h
      have hp : ¬ n.Prime := fun hp => hs ((sieve_spec n).mpr hp)
      have := ih (n + 1) l h j hj
      rwa [Nat.count_succ, if_neg hp, Nat.add_zero] at this

private def diffs : List ℕ → List ℕ
  | a :: b :: t => Nat.dist b a :: diffs (b :: t)
  | _ => []

private theorem diffs_length (l : List ℕ) : (diffs l).length = l.length - 1 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t =>
      simp only [diffs, List.length_cons] at ih ⊢
      omega

private theorem diffs_getD (l : List ℕ) (j : ℕ) (hj : j + 1 < l.length) :
    (diffs l).getD j 0 = Nat.dist (l.getD (j + 1) 0) (l.getD j 0) := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a t ih =>
    cases t with
    | nil => simp at hj
    | cons b t =>
      cases j with
      | zero => simp [diffs]
      | succ i =>
        have := ih i (by simpa using hj)
        simpa [diffs] using this

private def heads : ℕ → List ℕ → Bool
  | 0, _ => true
  | n + 1, l => (diffs l).getD 0 0 == 1 && heads n (diffs l)

private theorem heads_spec (n : ℕ) (l : List ℕ) (h : heads n l = true) (k : ℕ) (lo : 1 ≤ k)
    (hi : k ≤ n) : (diffs^[k] l).getD 0 0 = 1 := by
  induction n generalizing l k with
  | zero => omega
  | succ n ih =>
    simp only [heads, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    cases k with
    | zero => exact h.1
    | succ m => exact ih (diffs l) h.2 (m + 1) (by omega) (by omega)

private def plist : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
  101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
  197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
  311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
  431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547,
  557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
  661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797,
  809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929,
  937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049,
  1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163,
  1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283,
  1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423,
  1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511,
  1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619,
  1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747,
  1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877,
  1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003,
  2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129,
  2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267,
  2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377,
  2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503,
  2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657,
  2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741,
  2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861,
  2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011,
  3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167,
  3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301,
  3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413,
  3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541,
  3547, 3557, 3559, 3571, 3581]

private theorem plist_len : plist.length = 501 := by decide +kernel

private theorem plist_walk : walk 3582 0 plist = true := by decide +kernel

private theorem plist_heads : heads 500 plist = true := by decide +kernel

private theorem iter_length (k : ℕ) : (diffs^[k] plist).length = 501 - k := by
  induction k with
  | zero => exact plist_len
  | succ k ih => rw [Function.iterate_succ_apply', diffs_length, ih]; omega

private theorem core (G : ℕ → ℕ → ℕ) (h0 : ∀ j, G 0 j = Nat.nth Nat.Prime j)
    (hs : ∀ k j, G (k + 1) j = Nat.dist (G k (j + 1)) (G k j)) :
    ∀ k : ℕ, 1 ≤ k → k ≤ 500 → G k 0 = 1 := by
  have key : ∀ k j : ℕ, k + j ≤ 500 → G k j = (diffs^[k] plist).getD j 0 := by
    intro k
    induction k with
    | zero =>
      intro j hj
      have := walk_spec _ 0 plist plist_walk j (by rw [plist_len]; omega)
      rw [Nat.count_zero, Nat.zero_add] at this
      rw [h0, this]
      rfl
    | succ k ih =>
      intro j hj
      rw [hs, ih (j + 1) (by omega), ih j (by omega), Function.iterate_succ_apply',
        diffs_getD _ _ (by rw [iter_length]; omega)]
  intro k lo hi
  rw [key k 0 (by omega)]
  exact heads_spec 500 plist plist_heads k lo hi

end A089582Bounded

theorem OMA.solution : OMA.R_oeis_a089582_R1.H1 := by
  intro k lo hi
  exact A089582Bounded.core OMA.S_oeis_a089582.d (fun _ => rfl)
    (fun k j => by
      show OMA.S_oeis_a089582.differences (OMA.S_oeis_a089582.d k) j = _
      unfold OMA.S_oeis_a089582.differences Nat.dist
      omega) k lo hi
