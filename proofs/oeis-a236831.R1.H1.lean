import OMAReductions.R_oeis_a236831_R1
import Mathlib

-- Step oeis-a236831.R1.H1: for each 13 < n <= 3000 an explicit q (p = n - q); the q-th prime is read from a table of the first 750 primes, which is certified against Nat.nth via a kernel walk of the prime counting function. Checked in 29 kernel chunks.

namespace OMAHelp_np
def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, m => if n < m * m then true else if n % m = 0 then false else noDiv n f (m + 1)
lemma noDiv_spec (n : ℕ) : ∀ f m, noDiv n f m = true → n < (m + f) * (m + f) →
    ∀ d, m ≤ d → d * d ≤ n → ¬ d ∣ n := by
  intro f
  induction f with
  | zero =>
    intro m _ h d hd hdd _
    have : m * m ≤ d * d := Nat.mul_le_mul hd hd
    simp at h
    omega
  | succ f ih =>
    intro m hnd h d hd hdd hdvd
    simp only [noDiv] at hnd
    by_cases h1 : n < m * m
    · have : m * m ≤ d * d := Nat.mul_le_mul hd hd
      omega
    · rw [if_neg h1] at hnd
      by_cases h2 : n % m = 0
      · rw [if_pos h2] at hnd; exact Bool.noConfusion hnd
      · rw [if_neg h2] at hnd
        rcases Nat.eq_or_lt_of_le hd with h3 | h3
        · subst h3; exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (m + 1) hnd (by rw [show m + 1 + f = m + (f + 1) by omega]; exact h) d h3 hdd hdvd
def isP (n : ℕ) : Bool := decide (2 ≤ n) && noDiv n n 2
lemma prime_of_isP {n : ℕ} (h : isP n = true) : n.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h⟩ := h
  by_contra hp
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  have hpr := Nat.minFac_prime (show n ≠ 1 by omega)
  refine noDiv_spec n n 2 h (by nlinarith) n.minFac hpr.two_le (by rw [← sq]; exact hsq) (Nat.minFac_dvd n)
lemma noDiv_of_prime {n : ℕ} (hp : n.Prime) : ∀ f m, 2 ≤ m → noDiv n f m = true := by
  intro f
  induction f with
  | zero => intro m _; rfl
  | succ f ih =>
    intro m hm
    simp only [noDiv]
    by_cases h1 : n < m * m
    · rw [if_pos h1]
    · rw [if_neg h1]
      by_cases h2 : n % m = 0
      · exfalso
        have hmn : m < n := by nlinarith
        rcases hp.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero h2) with h | h <;> omega
      · rw [if_neg h2]; exact ih (m + 1) (by omega)
lemma isP_of_prime {n : ℕ} (hp : n.Prime) : isP n = true := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hp.two_le, noDiv_of_prime hp n 2 le_rfl⟩
lemma prime_iff_isP (n : ℕ) : n.Prime ↔ isP n = true := ⟨isP_of_prime, prime_of_isP⟩
end OMAHelp_np
namespace OMAHelp_np
lemma ext_range (Q : ℕ → Prop) (a C : ℕ) (h1 : ∀ n < a, Q n) (h2 : ∀ i < C, Q (a + i)) :
    ∀ n < a + C, Q n := by
  intro n hn
  by_cases h : n < a
  · exact h1 n h
  · have := h2 (n - a) (by omega)
    rwa [show a + (n - a) = n by omega] at this
end OMAHelp_np

namespace OMAHelp_af
def allFrom {α : Type} (P : ℕ → α → Bool) : ℕ → List α → Bool
  | _, [] => true
  | n, a :: l => P n a && allFrom P (n + 1) l
lemma allFrom_spec {α : Type} (P : ℕ → α → Bool) : ∀ (l : List α) (n : ℕ),
    allFrom P n l = true → ∀ i < l.length, ∃ a, P (n + i) a = true
  | [], n, _, i, hi => absurd hi (by simp)
  | a :: l, n, h, i, hi => by
    simp only [allFrom, Bool.and_eq_true] at h
    rcases i with _ | i
    · exact ⟨a, by simpa using h.1⟩
    · obtain ⟨b, hb⟩ := allFrom_spec P l (n + 1) h.2 i (by simpa using hi)
      exact ⟨b, by rwa [show n + (i + 1) = n + 1 + i by omega]⟩
end OMAHelp_af

namespace OMAHelp_lem
lemma tri_le (z : ℕ) : z ≤ z * (z + 1) / 2 := by
  apply (Nat.le_div_iff_mul_le (by norm_num)).mpr
  rcases Nat.eq_zero_or_pos z with rfl | h
  · simp
  · nlinarith
lemma tet_le (z : ℕ) : z ≤ z * (z + 1) * (z + 2) / 6 := by
  apply (Nat.le_div_iff_mul_le (by norm_num)).mpr
  rcases Nat.eq_zero_or_pos z with rfl | h
  · simp
  · have : 6 ≤ (z + 1) * (z + 2) := by nlinarith
    nlinarith
lemma hex_le (x : ℕ) (hx : 0 < x) : x ≤ x * (2 * x - 1) := by
  have : 1 ≤ 2 * x - 1 := by omega
  nlinarith
lemma tot_sq (y : ℕ) : y ≤ Nat.totient (y ^ 2) := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  have h := Nat.totient_gcd_mul_totient_mul y y
  rw [Nat.gcd_self] at h
  have hp : 0 < Nat.totient y := Nat.totient_pos.mpr hy
  have e : Nat.totient (y * y) = Nat.totient y * y := by
    rw [mul_assoc] at h; exact Nat.eq_of_mul_eq_mul_left hp h
  rw [sq, e]; nlinarith
def tf (x : ℕ) : ℕ := if x = 1 then 1 else x * (x - 1)
lemma tot_tf (x : ℕ) (h : x = 1 ∨ x.Prime) : Nat.totient (x ^ 2) = tf x := by
  rcases h with rfl | hp
  · simp [tf]
  · rw [Nat.totient_prime_pow hp (by norm_num), tf, if_neg hp.one_lt.ne']
    simp
end OMAHelp_lem
namespace OMAHelp_lem
lemma tot_sq_eq (y : ℕ) : Nat.totient (y ^ 2) = y * Nat.totient y := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  have h := Nat.totient_gcd_mul_totient_mul y y
  rw [Nat.gcd_self] at h
  have hp : 0 < Nat.totient y := Nat.totient_pos.mpr hy
  rw [mul_assoc] at h
  rw [sq, Nat.eq_of_mul_eq_mul_left hp h, mul_comm]
end OMAHelp_lem

namespace OMAHelp_walk
def walk (step : ℕ → ℕ → ℕ) (P : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, x, y => x == y
  | k + 1, n, x, y => P n x && walk step P k (n + 1) (step n x) y
lemma walk_spec (step : ℕ → ℕ → ℕ) (P : ℕ → ℕ → Bool) (f : ℕ → ℕ)
    (hs : ∀ n, f (n + 1) = step n (f n)) : ∀ k n y, walk step P k n (f n) y = true →
    (∀ j < k, P (n + j) (f (n + j)) = true) ∧ f (n + k) = y := by
  intro k
  induction k with
  | zero => intro n y h; simp only [walk, beq_iff_eq] at h; exact ⟨fun j hj => absurd hj (by omega), h⟩
  | succ k ih =>
    intro n y h
    simp only [walk, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rw [← hs] at h2
    obtain ⟨a, b⟩ := ih (n + 1) y h2
    refine ⟨fun j hj => ?_, by rw [show n + (k + 1) = n + 1 + k by omega]; exact b⟩
    rcases j with _ | j
    · simpa using h1
    · have := a j (by omega); rwa [show n + 1 + j = n + (j + 1) by omega] at this
end OMAHelp_walk

namespace OMAHelp_nth
open OMAHelp_np OMAHelp_walk
lemma count_step (n : ℕ) : Nat.count Nat.Prime (n + 1) =
    (fun m x => x + if isP m = true then 1 else 0) n (Nat.count Nat.Prime n) := by
  show _ = _ + _
  rw [Nat.count_succ]
  by_cases h : Nat.Prime n
  · rw [if_pos h, if_pos (isP_of_prime h)]
  · rw [if_neg h, if_neg (fun h' => h (prime_of_isP h'))]
lemma getD_strict (L : List ℕ) (h : ∀ i < L.length - 1, L.getD i 0 < L.getD (i + 1) 0) :
    ∀ a b, a < b → b < L.length → L.getD a 0 < L.getD b 0 := by
  intro a b hab hb
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with h1 | h1
    · exact lt_trans (ih h1 (by omega)) (h b (by omega))
    · subst h1; exact h a (by omega)
lemma getD_inj (L : List ℕ) (h : ∀ i < L.length - 1, L.getD i 0 < L.getD (i + 1) 0)
    (a b : ℕ) (ha : a < L.length) (hb : b < L.length) (e : L.getD a 0 = L.getD b 0) : a = b := by
  rcases lt_trichotomy a b with h1 | h1 | h1
  · exact absurd e (ne_of_lt (getD_strict L h a b h1 hb))
  · exact h1
  · exact absurd e.symm (ne_of_lt (getD_strict L h b a h1 ha))
lemma nth_of (L : List ℕ) (hinc : ∀ i < L.length - 1, L.getD i 0 < L.getD (i + 1) 0)
    (hp : ∀ i < L.length, isP (L.getD i 0) = true) (N : ℕ) (hN : L.getD (L.length - 1) 0 < N)
    (hw : ∀ q < N, isP q = true → Nat.count Nat.Prime q < L.length ∧ L.getD (Nat.count Nat.Prime q) 0 = q) :
    ∀ k < L.length, Nat.nth Nat.Prime k = L.getD k 0 := by
  intro k hk
  have hq := hp k hk
  have hle : L.getD k 0 ≤ L.getD (L.length - 1) 0 := by
    rcases Nat.lt_or_ge k (L.length - 1) with h | h
    · exact le_of_lt (getD_strict L hinc k _ h (by omega))
    · rw [show k = L.length - 1 by omega]
  obtain ⟨h1, h2⟩ := hw _ (by omega) hq
  have e := getD_inj L hinc _ _ h1 hk h2
  calc Nat.nth Nat.Prime k = Nat.nth Nat.Prime (Nat.count Nat.Prime (L.getD k 0)) := by rw [e]
    _ = L.getD k 0 := Nat.nth_count (prime_of_isP hq)
end OMAHelp_nth

namespace OMAHelp_w
open OMAHelp_np OMAHelp_lem OMAHelp_walk OMAHelp_nth
def PT : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693]
def STEP : ℕ → ℕ → ℕ := fun m x => x + if isP m = true then 1 else 0
def PW : ℕ → ℕ → Bool := fun n x => decide (isP n = true → x < 750 ∧ PT.getD x 0 = n)
def PP : ℕ → ℕ → Bool := fun n q => decide (13 < n → 0 < q ∧ q < n ∧ q ≤ 750 ∧ isP (n - q) = true ∧ isP (n - q + 2) = true ∧ isP (n - q + PT.getD (q - 1) 0 + 1) = true)
def L0 : List (ℕ) := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 4, 5, 12, 7, 8, 3, 10, 5, 6, 13, 8, 9, 10, 17, 18, 13, 14, 27, 4, 5, 6, 7, 20, 9, 10, 11, 12, 13, 14, 3, 16, 5, 30, 7, 8, 21, 10, 11, 12, 13, 26, 15, 28, 17, 18, 19, 20, 33, 4, 5, 6, 25, 8, 9, 10, 29, 12, 13, 14, 15, 4, 5, 36, 7, 20, 51, 10, 11, 12, 13, 56, 27, 28, 17, 30, 19, 32, 33, 22, 53, 36, 79, 26, 39, 28, 29, 42, 31, 86, 3, 4, 5, 36, 37, 68, 3, 10, 41, 12, 43, 8, 9, 10, 11, 18, 13, 14, 63, 22, 17, 24, 25, 20, 21, 70, 23, 24, 31, 32, 27, 34, 35, 66, 79, 32, 39, 70, 5, 6, 43, 8, 87, 10, 47, 90, 13, 14, 81, 4, 17, 6, 7, 50, 9, 10, 11, 24, 13, 14, 15, 58, 95, 18, 67, 32, 21, 22, 23, 24, 67, 26, 105, 28, 41, 30, 31, 32, 75, 46, 5, 6, 7, 8, 39, 118, 11, 42, 85, 14, 3, 4, 17, 18, 61, 8, 51, 52, 11, 6, 13, 26, 15, 10, 11, 30, 13, 14, 33, 16, 17, 24, 37, 20, 21, 22, 23, 72, 85, 44, 87, 34, 29, 30, 37, 50, 3, 34, 5, 6, 43, 56, 9, 10, 59, 42, 13, 14, 63, 16, 5, 48, 7, 110, 9, 10, 11, 12, 13, 14, 27, 16, 29, 60, 19, 20, 21]
def L1 : List (ℕ) := [34, 125, 36, 25, 128, 75, 28, 29, 30, 31, 44, 75, 4, 5, 6, 37, 50, 9, 52, 41, 12, 13, 14, 15, 46, 5, 18, 19, 62, 111, 10, 11, 24, 25, 56, 27, 70, 29, 30, 19, 20, 63, 34, 35, 36, 25, 26, 69, 28, 41, 72, 31, 44, 3, 34, 35, 36, 37, 8, 39, 52, 41, 12, 13, 86, 15, 58, 59, 18, 19, 20, 63, 52, 53, 24, 25, 68, 69, 28, 29, 60, 31, 32, 33, 64, 35, 36, 67, 68, 3, 70, 5, 72, 43, 8, 45, 88, 11, 90, 13, 50, 81, 16, 95, 18, 55, 20, 21, 88, 23, 60, 133, 26, 63, 94, 29, 30, 67, 32, 69, 34, 101, 36, 145, 116, 75, 40, 77, 78, 109, 44, 123, 46, 83, 48, 85, 50, 87, 52, 89, 54, 133, 176, 57, 58, 95, 126, 61, 62, 129, 64, 65, 144, 133, 104, 105, 136, 71, 138, 109, 140, 75, 142, 5, 6, 247, 8, 9, 10]
def L2 : List (ℕ) := [161, 12, 13, 14, 15, 4, 5, 90, 7, 20, 129, 10, 11, 24, 97, 26, 15, 208, 17, 168, 19, 20, 33, 172, 35, 24, 37, 146, 39, 40, 29, 42, 271, 32, 3, 34, 47, 48, 7, 122, 39, 10, 53, 12, 13, 56, 15, 46, 17, 18, 49, 50, 63, 22, 53, 54, 67, 26, 57, 28, 29, 180, 73, 32, 33, 34, 77, 36, 37, 68, 81, 262, 41, 42, 43, 86, 45, 46, 47, 78, 91, 50, 93, 52, 83, 318, 55, 98, 87, 58, 59, 60, 103, 92, 63, 64, 287, 108, 97, 8, 69, 70, 185, 72, 13, 116, 15, 106, 107, 78, 79, 20, 81, 22, 113, 114, 25, 200, 87, 88, 29, 120, 91, 32, 33, 34, 125, 36, 97, 98, 141, 322, 41, 102, 145, 104, 45, 106, 47, 150, 109, 50, 111, 4, 155]
def L3 : List (ℕ) := [54, 7, 116, 9, 10, 11, 12, 121, 14, 15, 154, 125, 18, 67, 20, 21, 160, 23, 24, 133, 356, 27, 28, 77, 30, 139, 32, 81, 4, 35, 6, 7, 8, 87, 40, 11, 42, 13, 14, 15, 16, 17, 18, 49, 308, 21, 52, 23, 6, 55, 26, 9, 10, 29, 168, 13, 14, 63, 34, 17, 36, 37, 68, 21, 40, 23, 72, 73, 26, 3, 76, 5, 48, 7, 8, 129, 34, 11, 36, 13, 56, 87, 136, 17, 60, 19, 44, 63, 64, 47, 6, 7, 26, 9, 52, 11, 210, 13, 32, 57, 76, 17, 78, 19, 62, 21, 22, 23, 42, 25, 26, 45, 70, 29, 30, 31, 74, 33, 52, 35, 36, 79, 38, 39, 82, 41, 84, 103, 44, 45, 46, 107, 48, 49, 92, 141, 70, 95, 54, 73, 146, 57, 148, 59, 60, 103]
def L4 : List (ℕ) := [62, 63, 64, 125, 66, 67, 68, 87, 70, 71, 72, 91, 74, 75, 166, 77, 120, 79, 80, 219, 124, 83, 84, 127, 86, 87, 88, 107, 90, 181, 152, 111, 94, 113, 96, 337, 98, 141, 100, 191, 102, 103, 104, 105, 106, 305, 150, 109, 128, 171, 172, 113, 114, 115, 116, 117, 118, 179, 120, 121, 140, 141, 166, 167, 126, 145, 146, 171, 148, 131, 372, 175, 152, 177, 136, 137, 138, 229, 158, 141, 142, 143, 144, 145, 146, 165, 238, 209, 150, 193, 212, 153, 172, 5, 6, 7, 8, 159, 10, 161, 162, 163, 14, 3, 4, 209, 168, 7, 20]
def L5 : List (ℕ) := [21, 262, 5, 12, 13, 26, 237, 10, 11, 18, 31, 32, 33, 16, 17, 24, 25, 188, 39, 22, 23, 42, 193, 26, 195, 46, 29, 30, 199, 50, 3, 34, 35, 54, 43, 8, 9, 10, 47, 42, 43, 44, 63, 16, 47, 18, 217, 20, 51, 22, 23, 24, 223, 56, 3, 76, 29, 30, 67, 230, 81, 10, 233, 12, 85, 38, 15, 40, 17, 42, 43, 20, 93, 94, 47, 24, 79, 26, 51, 52, 29, 54, 31, 32, 33, 34, 35, 36, 37, 62, 39, 94, 41, 42, 265, 116, 117, 106, 47, 72, 49, 74, 75, 124, 53, 126, 79, 110, 57, 58, 83, 60, 85, 86, 87, 64, 89, 90, 67, 140, 69, 70, 383, 96, 73, 134]
def L6 : List (ℕ) := [99, 100, 131, 78, 79, 80, 81, 82, 137, 108, 85, 110, 159, 112, 353, 312, 115, 92, 165, 94, 95, 156, 157, 122, 159, 100, 101, 102, 127, 104, 105, 106, 131, 132, 109, 110, 111, 136, 113, 336, 175, 116, 141, 382, 341, 174, 121, 146, 123, 178, 197, 126, 199, 128, 129, 190, 131, 396, 157, 158, 207, 190, 209, 138, 193, 212, 141, 202, 5, 6, 169, 8, 171, 10, 11, 210, 13, 14, 225, 4, 155, 216, 7, 8, 21, 10, 11, 12, 25, 236, 27, 226, 17, 18, 193, 20, 171, 232, 5, 6, 25, 8]
def L7 : List (ℕ) := [39, 40, 419, 12, 13, 14, 15, 4, 17, 240, 19, 50, 21, 10, 11, 42, 13, 26, 15, 46, 59, 18, 19, 32, 33, 202, 425, 24, 55, 26, 39, 40, 29, 42, 211, 32, 3, 34, 5, 36, 7, 50, 39, 52, 11, 12, 55, 278, 45, 58, 17, 18, 49, 20, 81, 22, 53, 24, 55, 26, 87, 70, 29, 72, 91, 32, 33, 34, 77, 78, 37, 68, 39, 82, 83, 84, 43, 86, 45, 46, 47, 78, 49, 50, 81, 82, 83, 96, 97, 98, 57, 130, 89, 60, 103, 104, 63, 94, 5, 66, 67, 8, 69, 10, 101, 72, 13, 134, 75, 118, 77, 18, 79, 20, 81, 22, 83, 156, 25]
def L8 : List (ℕ) := [146, 129, 28, 89, 120, 31, 32, 33, 34, 35, 36, 97, 98, 39, 142, 131, 144, 145, 146, 105, 106, 179, 150, 343, 50, 111, 172, 113, 144, 55, 116, 159, 58, 59, 60, 121, 332, 63, 154, 125, 156, 67, 68, 69, 160, 131, 72, 163, 176, 75, 136, 167, 78, 79, 140, 81, 4, 83, 204, 217, 8, 87, 10, 89, 180, 91, 152, 15, 16, 17, 18, 19, 20, 21, 100, 101, 24, 25, 104, 105, 208, 167, 168, 211, 32, 33, 172, 233, 36, 115, 176, 177, 178, 41, 120, 181, 44, 45, 46, 215, 48, 127, 50]
def L9 : List (ℕ) := [3, 190, 5, 6, 55, 8, 9, 10, 197, 60, 13, 14, 243, 4, 5, 6, 7, 68, 207, 10, 11, 12, 73, 212, 3, 76, 77, 78, 7, 8, 159, 280, 23, 36, 85, 254, 165, 40, 17, 42, 91, 20, 33, 4, 35, 96, 25, 38, 51, 28, 101, 42, 13, 32, 15, 16, 35, 18, 37, 62, 51, 22, 41, 24, 43, 56, 27, 28, 29, 30, 31, 32, 63, 34, 53, 36, 55, 38, 39, 40, 41, 60, 43, 74, 63, 64, 47, 48, 139, 50, 51, 52, 83, 54, 73, 56, 99, 88, 59, 60, 289, 62, 63, 82, 83, 66, 85, 68, 69, 70, 341, 102]
def L10 : List (ℕ) := [343, 74, 75, 106, 77, 246, 79, 98, 249, 82, 113, 84, 85, 104, 105, 88, 107, 90, 91, 320, 135, 94, 185, 96, 115, 140, 129, 100, 101, 102, 331, 104, 123, 196, 107, 108, 127, 140, 3, 112, 5, 342, 115, 8, 9, 286, 11, 120, 139, 14, 123, 16, 17, 18, 127, 20, 171, 130, 23, 132, 151, 362, 27, 4, 167, 156, 157, 8, 141, 10, 11, 12, 13, 164, 15, 40, 17, 42, 43, 20, 153, 22, 173, 186, 25, 26, 327, 28, 53, 162, 31, 32, 3, 4, 5, 60, 7, 62, 3, 10]
def L11 : List (ℕ) := [5, 204, 13, 344, 9, 70, 47, 18, 19, 14, 201, 76, 53, 18, 25, 20, 57, 22, 23, 60, 31, 32, 33, 34, 29, 30, 67, 32, 201, 34, 35, 42, 205, 98, 75, 226, 41, 42, 49, 80, 81, 52, 47, 54, 109, 110, 51, 58, 59, 222, 223, 92, 63, 58, 95, 120, 121, 98, 261, 70, 65, 126, 127, 278, 75, 106, 77, 72, 133, 74, 75, 76, 77, 246, 79, 140, 81, 118, 143, 120, 91, 86, 123, 94, 89, 90, 127, 98, 129, 94, 95, 102, 97, 158, 99, 100, 107, 138, 109, 110]
def L12 : List (ℕ) := [111, 142, 113, 108, 109, 110, 171, 118, 149, 120, 121, 116, 117, 154, 119, 306, 157, 122, 3, 160, 5, 6, 295, 8, 135, 10, 299, 138, 133, 194, 141, 4, 17, 18, 7, 140, 177, 142, 143, 12, 181, 14, 15, 184, 149, 30, 319, 158, 21, 22, 323, 24, 553, 26, 27, 220, 41, 30, 31, 44, 333, 34, 203, 48, 37, 38, 39, 52, 209, 42, 43, 56, 57, 58, 47, 60, 49, 62, 219, 190, 53, 54, 55, 194, 57, 10, 11, 60, 13, 62, 75, 16, 65, 204, 67]
def L13 : List (ℕ) := [80, 21, 22, 71, 72, 73, 74, 75, 76, 29, 78, 247, 80, 81, 94, 5, 84, 427, 38, 9, 220, 41, 90, 91, 14, 105, 46, 47, 18, 97, 98, 51, 22, 629, 24, 115, 56, 27, 406, 5, 30, 61, 8, 249, 64, 11, 12, 67, 38, 249, 40, 41, 18, 19, 122, 123, 22, 125, 24, 79, 26, 51, 82, 29, 54, 133, 86, 135, 34, 35, 36, 37, 278, 39, 142, 41, 144, 43, 146, 147, 148, 47, 282, 49, 50, 105, 76, 77, 54, 55, 110, 159, 58, 59, 60, 85, 86]
def L14 : List (ℕ) := [63, 298, 179, 66, 67, 122, 69, 124, 185, 6, 73, 188, 9, 100, 77, 132, 181, 14, 81, 82, 17, 186, 85, 140, 21, 22, 23, 24, 193, 26, 117, 94, 95, 30, 199, 98, 153, 124, 101, 126, 205, 38, 105, 160, 107, 132, 43, 602, 135, 46, 47, 48, 169, 50, 171, 52, 53, 54, 121, 356, 123, 178, 149, 60, 229, 62, 369, 64, 371, 156, 133, 188, 189, 70, 71, 252, 379, 74, 243, 142, 167, 144, 145, 170, 81, 148, 173]
def L15 : List (ℕ) := [84, 205, 254, 3, 4, 209, 90, 7, 92, 159, 10, 5, 264, 13, 98, 9, 10, 17, 18, 103, 104, 171, 16, 173, 108, 277, 20, 21, 28, 449, 180, 31, 26, 297, 34, 29, 120, 37, 212, 39, 34, 35, 36, 43, 194, 45, 130, 47, 132, 43, 224, 135, 52, 47, 204, 55, 206, 51, 58, 209, 54, 145, 56, 63, 238, 149, 240, 7, 8, 153, 70, 245, 156, 13, 278, 15, 160, 281, 18, 19, 20, 525, 22, 77, 234, 25, 80, 9, 10, 83, 12]
def L16 : List (ℕ) := [91, 14, 15, 16, 35, 18, 19, 92, 39, 22, 41, 24, 253, 98, 27, 46, 47, 30, 103, 32, 33, 34, 35, 198, 109, 38, 381, 58, 41, 42, 43, 44, 63, 64, 47, 210, 121, 50, 3, 70, 305, 6, 55, 8, 75, 10, 11, 132, 13, 62, 81, 136, 227, 66, 67, 20, 69, 88, 23, 24, 91, 26, 147, 76, 77, 30, 79, 32, 243, 34, 5, 84, 85, 38, 87, 160, 89, 42, 13, 320, 93, 16, 17, 18, 97, 20, 99, 52, 23, 120, 121, 26, 27, 58, 29, 30, 61]
def L17 : List (ℕ) := [110, 111, 64, 65, 36, 133, 116, 117, 70, 41, 72, 139, 44, 75, 76, 47, 48, 79, 290, 81, 52, 53, 132, 85, 86, 3, 4, 89, 60, 7, 92, 213, 10, 5, 144, 373, 146, 9, 70, 17, 18, 13, 14, 153, 16, 77, 108, 25, 80, 21, 628, 83, 114, 85, 32, 87, 34, 497, 120, 7, 8, 171, 10, 11, 36, 13, 38, 99, 46, 41, 42, 19, 44, 255, 4, 5, 6, 55, 26, 9, 142, 11, 54, 31, 32, 57, 34, 5, 66, 37, 8, 21, 64, 23]
def L18 : List (ℕ) := [12, 157, 158, 45, 28, 29, 18, 49, 20, 33, 22, 77, 36, 25, 26, 39, 58, 29, 42, 31, 32, 177, 34, 47, 36, 49, 152, 39, 94, 53, 54, 43, 56, 45, 46, 239, 60, 193, 50, 63, 52, 53, 54, 55, 68, 57, 118, 251, 60, 91, 74, 117, 178, 119, 66, 67, 80, 81, 82, 101, 126, 127, 218, 75, 106, 77, 78, 79, 80, 93, 94, 113, 96, 349, 116, 87, 100, 101, 102, 91, 92, 123, 94, 125, 210, 109, 98, 3, 100, 101, 6]
def L19 : List (ℕ) := [163, 104, 105, 10, 11, 120, 109, 14, 111, 226, 17, 144, 175, 20, 21, 118, 149, 120, 121, 26, 27, 154, 29, 30, 127, 128, 3, 34, 143, 6, 163, 8, 135, 10, 41, 168, 13, 14, 141, 46, 155, 144, 145, 20, 21, 22, 23, 24, 151, 152, 27, 184, 29, 30, 61, 32, 159, 64, 35, 174, 163, 218, 165, 40, 41, 360, 43, 182, 75, 46, 527, 204, 175, 80, 9, 10, 11, 12, 13, 56, 15, 58, 89, 18, 19, 20, 21, 22, 23, 24]
def L20 : List (ℕ) := [193, 26, 195, 28, 71, 30, 31, 32, 33, 4, 5, 204, 7, 38, 39, 82, 11, 12, 13, 14, 225, 16, 17, 90, 217, 20, 51, 52, 23, 126, 25, 26, 57, 28, 257, 60, 31, 104, 33, 64, 137, 108, 247, 38, 69, 70, 71, 42, 43, 74, 75, 4, 5, 78, 7, 80, 81, 10, 83, 54, 13, 86, 57, 88, 17, 60, 91, 62, 63, 94, 137, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 34, 35, 108, 37, 80, 39, 424, 113, 186, 157]
def L21 : List (ℕ) := [188, 45, 88, 47, 90, 49, 92, 303, 52, 125, 54, 127, 98, 129, 202, 59, 60, 103, 104, 63, 64, 107, 66, 67, 68, 69, 70, 113, 72, 73, 188, 147, 148, 149, 120, 121, 80, 81, 82, 155, 126, 127, 200, 129, 160, 89, 132, 205, 92, 207, 136, 167, 168, 139, 98, 171, 172, 143, 102, 145, 176, 105, 178, 107, 150, 151, 152, 255, 184, 113, 114, 157, 116, 369, 190, 191, 120, 163, 194]
def L22 : List (ℕ) := [267, 166, 167, 126, 199, 200, 129, 172, 131, 174, 373, 176, 177, 208, 377, 138, 211, 140, 183, 142, 257, 144, 187, 146, 189, 190, 221, 222, 151, 224, 195, 196, 197, 270, 157, 230, 159, 160, 161, 276, 235, 206, 165, 208, 167, 210, 169, 284, 213, 4, 173, 318, 247, 218, 177, 10, 251, 222, 13, 14, 225, 226, 17, 186, 19, 20, 189, 190, 23, 234, 25]
def L23 : List (ℕ) := [308, 267, 28, 29, 30, 31, 272, 33, 34, 35, 204, 37, 38, 249, 250, 41, 42, 43, 452, 285, 46, 215, 258, 7, 362, 261, 10, 53, 54, 13, 296, 57, 298, 299, 228, 19, 20, 63, 22, 233, 234, 25, 26, 69, 28, 71, 72, 31, 284, 33, 34, 35, 288, 37, 290, 81, 82, 293, 294, 253, 296, 45, 46, 47, 300, 49, 302, 93, 94, 53, 54, 265, 338, 57, 340, 341]
def L24 : List (ℕ) := [312, 313, 104, 105, 64, 107, 66, 391, 518, 3, 112, 113, 6, 115, 8, 75, 10, 11, 120, 13, 80, 81, 16, 83, 18, 127, 20, 21, 88, 23, 342, 133, 134, 93, 94, 29, 378, 139, 32, 3, 34, 5, 312, 313, 8, 9, 106, 11, 150, 13, 14, 153, 16, 113, 18, 157, 50, 327, 22, 401, 24, 121, 26, 27, 4, 29, 30, 7, 8, 129, 10, 35, 12, 13, 38, 387, 40, 71, 348, 43, 422, 75]
def L25 : List (ℕ) := [22, 5, 24, 397, 8, 9, 28, 83, 12, 151, 32, 15, 34, 17, 18, 19, 20, 21, 64, 65, 24, 43, 374, 27, 28, 71, 30, 31, 32, 75, 172, 35, 54, 37, 110, 39, 40, 41, 84, 505, 116, 45, 64, 749, 48, 49, 68, 51, 52, 53, 96, 73, 98, 57, 58, 197, 60, 103, 62, 63, 4, 5, 6, 67, 68, 141, 10, 71, 72, 115, 14, 15, 16, 77, 18, 7, 20, 153, 100, 11, 24, 13, 128, 225, 28, 17]
def L26 : List (ℕ) := [30, 31, 92, 33, 94, 35, 114, 115, 26, 39, 28, 41, 42, 121, 104, 33, 106, 47, 36, 109, 50, 39, 112, 113, 54, 115, 116, 45, 46, 59, 120, 121, 62, 123, 52, 263, 144, 67, 128, 69, 130, 59, 60, 175, 74, 63, 136, 209, 66, 79, 140, 81, 532, 83, 144, 73, 218, 75, 286, 77, 90, 79, 290, 81, 154, 155, 294, 97, 158, 87, 88, 161, 102, 163, 104, 105, 346, 95, 168]
def L27 : List (ℕ) := [109, 98, 243, 100, 113, 102, 175, 104, 105, 250, 107, 120, 199, 122, 123, 202, 185, 126, 115, 188, 129, 118, 131, 120, 121, 134, 195, 136, 197, 198, 127, 218, 129, 622, 131, 144, 205, 134, 147, 136, 209, 210, 211, 152, 141, 142, 155, 156, 145, 158, 159, 148, 221, 222, 223, 164, 165, 226, 155, 246, 229, 170, 159, 274, 173, 174, 163, 236, 165, 178]
def L28 : List (ℕ) := [167, 240, 181, 182, 171, 172, 173, 246, 187, 176, 177, 10, 11, 324, 13, 254, 297, 16, 395, 186, 19, 20, 189, 22, 203, 264, 25, 338, 195, 208, 29, 30, 199]
end OMAHelp_w

open OMAHelp_np OMAHelp_af OMAHelp_lem OMAHelp_w OMAHelp_walk OMAHelp_nth in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a236831_R1.H1 := by
  have c0 := allFrom_spec PP L0 0 (by decide +kernel)
  have c1 := allFrom_spec PP L1 261 (by decide +kernel)
  have c2 := allFrom_spec PP L2 430 (by decide +kernel)
  have c3 := allFrom_spec PP L3 575 (by decide +kernel)
  have c4 := allFrom_spec PP L4 721 (by decide +kernel)
  have c5 := allFrom_spec PP L5 830 (by decide +kernel)
  have c6 := allFrom_spec PP L6 956 (by decide +kernel)
  have c7 := allFrom_spec PP L7 1058 (by decide +kernel)
  have c8 := allFrom_spec PP L8 1177 (by decide +kernel)
  have c9 := allFrom_spec PP L9 1280 (by decide +kernel)
  have c10 := allFrom_spec PP L10 1392 (by decide +kernel)
  have c11 := allFrom_spec PP L11 1492 (by decide +kernel)
  have c12 := allFrom_spec PP L12 1592 (by decide +kernel)
  have c13 := allFrom_spec PP L13 1687 (by decide +kernel)
  have c14 := allFrom_spec PP L14 1784 (by decide +kernel)
  have c15 := allFrom_spec PP L15 1871 (by decide +kernel)
  have c16 := allFrom_spec PP L16 1962 (by decide +kernel)
  have c17 := allFrom_spec PP L17 2059 (by decide +kernel)
  have c18 := allFrom_spec PP L18 2153 (by decide +kernel)
  have c19 := allFrom_spec PP L19 2244 (by decide +kernel)
  have c20 := allFrom_spec PP L20 2334 (by decide +kernel)
  have c21 := allFrom_spec PP L21 2425 (by decide +kernel)
  have c22 := allFrom_spec PP L22 2504 (by decide +kernel)
  have c23 := allFrom_spec PP L23 2575 (by decide +kernel)
  have c24 := allFrom_spec PP L24 2651 (by decide +kernel)
  have c25 := allFrom_spec PP L25 2733 (by decide +kernel)
  have c26 := allFrom_spec PP L26 2819 (by decide +kernel)
  have c27 := allFrom_spec PP L27 2898 (by decide +kernel)
  have c28 := allFrom_spec PP L28 2968 (by decide +kernel)
  have key : ∀ n < 3001, ∃ w : ℕ, PP n w = true := by
    intro n hn
    by_cases h0 : n < 261
    · obtain ⟨w, hw⟩ := c0 (n - 0) (by rw [show L0.length = 261 from rfl]; omega)
      rw [show 0 + (n - 0) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h1 : n < 430
    · obtain ⟨w, hw⟩ := c1 (n - 261) (by rw [show L1.length = 169 from rfl]; omega)
      rw [show 261 + (n - 261) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h2 : n < 575
    · obtain ⟨w, hw⟩ := c2 (n - 430) (by rw [show L2.length = 145 from rfl]; omega)
      rw [show 430 + (n - 430) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h3 : n < 721
    · obtain ⟨w, hw⟩ := c3 (n - 575) (by rw [show L3.length = 146 from rfl]; omega)
      rw [show 575 + (n - 575) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h4 : n < 830
    · obtain ⟨w, hw⟩ := c4 (n - 721) (by rw [show L4.length = 109 from rfl]; omega)
      rw [show 721 + (n - 721) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h5 : n < 956
    · obtain ⟨w, hw⟩ := c5 (n - 830) (by rw [show L5.length = 126 from rfl]; omega)
      rw [show 830 + (n - 830) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h6 : n < 1058
    · obtain ⟨w, hw⟩ := c6 (n - 956) (by rw [show L6.length = 102 from rfl]; omega)
      rw [show 956 + (n - 956) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h7 : n < 1177
    · obtain ⟨w, hw⟩ := c7 (n - 1058) (by rw [show L7.length = 119 from rfl]; omega)
      rw [show 1058 + (n - 1058) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h8 : n < 1280
    · obtain ⟨w, hw⟩ := c8 (n - 1177) (by rw [show L8.length = 103 from rfl]; omega)
      rw [show 1177 + (n - 1177) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h9 : n < 1392
    · obtain ⟨w, hw⟩ := c9 (n - 1280) (by rw [show L9.length = 112 from rfl]; omega)
      rw [show 1280 + (n - 1280) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h10 : n < 1492
    · obtain ⟨w, hw⟩ := c10 (n - 1392) (by rw [show L10.length = 100 from rfl]; omega)
      rw [show 1392 + (n - 1392) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h11 : n < 1592
    · obtain ⟨w, hw⟩ := c11 (n - 1492) (by rw [show L11.length = 100 from rfl]; omega)
      rw [show 1492 + (n - 1492) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h12 : n < 1687
    · obtain ⟨w, hw⟩ := c12 (n - 1592) (by rw [show L12.length = 95 from rfl]; omega)
      rw [show 1592 + (n - 1592) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h13 : n < 1784
    · obtain ⟨w, hw⟩ := c13 (n - 1687) (by rw [show L13.length = 97 from rfl]; omega)
      rw [show 1687 + (n - 1687) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h14 : n < 1871
    · obtain ⟨w, hw⟩ := c14 (n - 1784) (by rw [show L14.length = 87 from rfl]; omega)
      rw [show 1784 + (n - 1784) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h15 : n < 1962
    · obtain ⟨w, hw⟩ := c15 (n - 1871) (by rw [show L15.length = 91 from rfl]; omega)
      rw [show 1871 + (n - 1871) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h16 : n < 2059
    · obtain ⟨w, hw⟩ := c16 (n - 1962) (by rw [show L16.length = 97 from rfl]; omega)
      rw [show 1962 + (n - 1962) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h17 : n < 2153
    · obtain ⟨w, hw⟩ := c17 (n - 2059) (by rw [show L17.length = 94 from rfl]; omega)
      rw [show 2059 + (n - 2059) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h18 : n < 2244
    · obtain ⟨w, hw⟩ := c18 (n - 2153) (by rw [show L18.length = 91 from rfl]; omega)
      rw [show 2153 + (n - 2153) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h19 : n < 2334
    · obtain ⟨w, hw⟩ := c19 (n - 2244) (by rw [show L19.length = 90 from rfl]; omega)
      rw [show 2244 + (n - 2244) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h20 : n < 2425
    · obtain ⟨w, hw⟩ := c20 (n - 2334) (by rw [show L20.length = 91 from rfl]; omega)
      rw [show 2334 + (n - 2334) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h21 : n < 2504
    · obtain ⟨w, hw⟩ := c21 (n - 2425) (by rw [show L21.length = 79 from rfl]; omega)
      rw [show 2425 + (n - 2425) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h22 : n < 2575
    · obtain ⟨w, hw⟩ := c22 (n - 2504) (by rw [show L22.length = 71 from rfl]; omega)
      rw [show 2504 + (n - 2504) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h23 : n < 2651
    · obtain ⟨w, hw⟩ := c23 (n - 2575) (by rw [show L23.length = 76 from rfl]; omega)
      rw [show 2575 + (n - 2575) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h24 : n < 2733
    · obtain ⟨w, hw⟩ := c24 (n - 2651) (by rw [show L24.length = 82 from rfl]; omega)
      rw [show 2651 + (n - 2651) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h25 : n < 2819
    · obtain ⟨w, hw⟩ := c25 (n - 2733) (by rw [show L25.length = 86 from rfl]; omega)
      rw [show 2733 + (n - 2733) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h26 : n < 2898
    · obtain ⟨w, hw⟩ := c26 (n - 2819) (by rw [show L26.length = 79 from rfl]; omega)
      rw [show 2819 + (n - 2819) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h27 : n < 2968
    · obtain ⟨w, hw⟩ := c27 (n - 2898) (by rw [show L27.length = 70 from rfl]; omega)
      rw [show 2898 + (n - 2898) = n by omega] at hw
      exact ⟨w, hw⟩
    · obtain ⟨w, hw⟩ := c28 (n - 2968) (by rw [show L28.length = 33 from rfl]; omega)
      rw [show 2968 + (n - 2968) = n by omega] at hw
      exact ⟨w, hw⟩
  have e0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero _
  have w0 := walk_spec STEP PW (Nat.count Nat.Prime) count_step 1500 0 239 (by rw [e0]; decide +kernel)
  have e1 : Nat.count Nat.Prime 1500 = 239 := w0.2
  have w1 := walk_spec STEP PW (Nat.count Nat.Prime) count_step 1500 1500 430 (by rw [e1]; decide +kernel)
  have e2 : Nat.count Nat.Prime 3000 = 430 := w1.2
  have w2 := walk_spec STEP PW (Nat.count Nat.Prime) count_step 1500 3000 610 (by rw [e2]; decide +kernel)
  have e3 : Nat.count Nat.Prime 4500 = 610 := w2.2
  have w3 := walk_spec STEP PW (Nat.count Nat.Prime) count_step 1194 4500 750 (by rw [e3]; decide +kernel)
  have e4 : Nat.count Nat.Prime 5694 = 750 := w3.2
  have hnth := nth_of PT (by decide +kernel) (by decide +kernel) 5694 (by decide +kernel) (by
    intro q hq hp
    by_cases h0 : q < 1500
    · have := w0.1 (q - 0) (by omega); rw [show 0 + (q - 0) = q by omega] at this; simp only [PW, decide_eq_true_eq] at this; exact this hp
    by_cases h1 : q < 3000
    · have := w1.1 (q - 1500) (by omega); rw [show 1500 + (q - 1500) = q by omega] at this; simp only [PW, decide_eq_true_eq] at this; exact this hp
    by_cases h2 : q < 4500
    · have := w2.1 (q - 3000) (by omega); rw [show 3000 + (q - 3000) = q by omega] at this; simp only [PW, decide_eq_true_eq] at this; exact this hp
    · have := w3.1 (q - 4500) (by omega); rw [show 4500 + (q - 4500) = q by omega] at this; simp only [PW, decide_eq_true_eq] at this; exact this hp
    )
  intro n h13 hn
  obtain ⟨q, hw⟩ := key n (by omega)
  simp only [PP, decide_eq_true_eq] at hw
  obtain ⟨a, b, c, d, e, f⟩ := hw h13
  refine ⟨n - q, q, a, by omega, prime_of_isP d, prime_of_isP e, ?_⟩
  unfold OMA.S_oeis_a236831.prime
  rw [hnth (q - 1) (by rw [show PT.length = 750 from rfl]; omega)]
  exact prime_of_isP f
