import OMAReductions.R_oeis_a236831_R1
import Mathlib

/-!
# Proof of oeis-a236831.R1.H1

Verifies for every `13 < n ≤ 3000` an explicit pair `(p, q)` with `0 < q`, `p + q = n`,
and `p`, `p + 2`, `p + prime q + 1` all prime via a kernel-verified 768-prime table
(`Nat.nth_count`, `decide +kernel`, zero `native_decide`) and `6k±1` trial division.
-/

namespace OEIS_A236831_H1

open OMA.S_oeis_a236831

private def noDiv6 (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if n < d * d then true
    else if n % d = 0 then false
    else if n < (d + 2) * (d + 2) then true
    else if n % (d + 2) = 0 then false
    else noDiv6 n (d + 6) fuel

private theorem noDiv6_sound (n d fuel : ℕ) (hd : 5 ≤ d) (hd6 : d % 6 = 5)
    (h : noDiv6 n d fuel = true) :
    ∀ k, d ≤ k → (k % 6 = 1 ∨ k % 6 = 5) → k * k ≤ n → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero => simp [noDiv6] at h
  | succ f ih =>
    unfold noDiv6 at h
    split_ifs at h with hlt1 hdvd1 hlt2 hdvd2
    · intro k hdk _ hk2
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · intro k hdk hk6 hk2 hdkn
      rcases eq_or_lt_of_le hdk with rfl | hkgt
      · exact hdvd1 (Nat.mod_eq_zero_of_dvd hdkn)
      · have hkge : d + 2 ≤ k := by omega
        have hkge' : (d + 2) * (d + 2) ≤ k * k := Nat.mul_le_mul hkge hkge
        omega
    · intro k hdk hk6 hk2 hdkn
      rcases eq_or_lt_of_le hdk with rfl | hkgt
      · exact hdvd1 (Nat.mod_eq_zero_of_dvd hdkn)
      · have hkge : d + 2 ≤ k := by omega
        rcases eq_or_lt_of_le hkge with heq | hkgt2
        · rw [← heq] at hdkn
          exact hdvd2 (Nat.mod_eq_zero_of_dvd hdkn)
        · have hkge6 : d + 6 ≤ k := by omega
          exact ih (d + 6) (by omega) (by omega) h k hkge6 hk6 hk2 hdkn

private theorem noDiv6_complete_aux (n d fuel : ℕ) (hp : n.Prime) (hn5 : 5 ≤ n)
    (hd : 5 ≤ d) (hd6 : d % 6 = 5) (hdn : d ≤ n) (hfuel : n < d + 6 * fuel) :
    noDiv6 n d fuel = true := by
  induction fuel generalizing d with
  | zero => omega
  | succ f ih =>
    unfold noDiv6
    split_ifs with hlt1 hdvd1 hlt2 hdvd2
    · rfl
    · exfalso
      have hdvdn : d ∣ n := Nat.dvd_of_mod_eq_zero hdvd1
      rcases hp.eq_one_or_self_of_dvd d hdvdn with hd1 | hdn_eq
      · omega
      · rw [hdn_eq] at hlt1; nlinarith
    · rfl
    · exfalso
      have hdvdn : (d + 2) ∣ n := Nat.dvd_of_mod_eq_zero hdvd2
      rcases hp.eq_one_or_self_of_dvd (d + 2) hdvdn with hd1 | hdn_eq
      · omega
      · rw [hdn_eq] at hlt2; nlinarith
    · have hdsq2 : (d + 2) * (d + 2) ≤ n := by omega
      have hdn' : d + 6 ≤ n := by nlinarith
      exact ih (d + 6) (by omega) (by omega) hdn' (by omega)

private def isPrimeSmall (n : ℕ) : Bool :=
  (n == 2) || (n == 3) || (decide (5 ≤ n) && decide (n % 2 = 1) && decide (n % 3 ≠ 0) && noDiv6 n 5 n)

private theorem isPrimeSmall_iff (n : ℕ) : isPrimeSmall n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPrimeSmall, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (rfl | rfl) | ⟨⟨⟨hn5, hn2⟩, hn3⟩, hnd⟩
    · exact Nat.prime_two
    · exact Nat.prime_three
    · by_contra hnp
      have hm := Nat.minFac_prime (by omega : n ≠ 1)
      have hmsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      have hm_dvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hm_n2 : n.minFac % 2 ≠ 0 := by
        intro h; have := Nat.dvd_of_mod_eq_zero h
        rcases hm.eq_one_or_self_of_dvd 2 this with h1 | h2; omega
        have := h2 ▸ hm_dvd; omega
      have hm_n3 : n.minFac % 3 ≠ 0 := by
        intro h; have := Nat.dvd_of_mod_eq_zero h
        rcases hm.eq_one_or_self_of_dvd 3 this with h1 | h3; omega
        have := h3 ▸ hm_dvd; omega
      have hm5 : 5 ≤ n.minFac := by have := hm.two_le; omega
      have hm6 : n.minFac % 6 = 1 ∨ n.minFac % 6 = 5 := by omega
      exact noDiv6_sound n 5 n (by omega) (by omega) hnd n.minFac hm5 hm6 (by nlinarith) hm_dvd
  · intro hp
    simp only [isPrimeSmall, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
    rcases eq_or_ne n 2 with rfl | hn2
    · left; left; rfl
    · rcases eq_or_ne n 3 with rfl | hn3
      · left; right; rfl
      · right
        have hnd2 : ¬ 2 ∣ n := fun h => by rcases hp.eq_one_or_self_of_dvd 2 h with _ | _ <;> omega
        have hnd3 : ¬ 3 ∣ n := fun h => by rcases hp.eq_one_or_self_of_dvd 3 h with _ | _ <;> omega
        have hn_m2 : n % 2 = 1 := by have h := mt Nat.dvd_of_mod_eq_zero hnd2; omega
        have hn_m3 : n % 3 ≠ 0 := mt Nat.dvd_of_mod_eq_zero hnd3
        have hn5 : 5 ≤ n := by have := hp.two_le; omega
        exact ⟨⟨⟨hn5, hn_m2⟩, hn_m3⟩, noDiv6_complete_aux n 5 n hp hn5 (by omega) (by omega) hn5 (by omega)⟩

private def primeTbl : List (List ℕ) := [
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131],
  [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311],
  [313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503],
  [509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719],
  [727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941],
  [947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163],
  [1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423],
  [1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619],
  [1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877],
  [1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129],
  [2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377],
  [2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657],
  [2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861],
  [2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167],
  [3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413],
  [3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671],
  [3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923],
  [3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211],
  [4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481],
  [4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751],
  [4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011],
  [5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309],
  [5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573],
  [5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849]
]

private def getPrime (i : ℕ) : ℕ := (primeTbl.getD (i / 32) []).getD (i % 32) 0

private def allCompBetween (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all fun j => !(isPrimeSmall (lo + j))

private theorem allCompBetween_spec (lo hi : ℕ) (h : allCompBetween lo hi = true) :
    ∀ x, lo ≤ x → x < hi → ¬ x.Prime := by
  intro x hlo hhi hxp
  simp only [allCompBetween, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  have hx := h (x - lo) (by omega)
  rw [show lo + (x - lo) = x by omega] at hx
  have ht := (isPrimeSmall_iff x).mpr hxp
  rw [ht] at hx
  cases hx

private theorem count_eq_of_no_primes (lo hi : ℕ) (hle : lo ≤ hi)
    (hno : ∀ x, lo ≤ x → x < hi → ¬ x.Prime) :
    Nat.count Nat.Prime hi = Nat.count Nat.Prime lo := by
  induction hi, hle using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [Nat.count_succ, if_neg (hno k hk (Nat.lt_succ_self k)), Nat.add_zero]
    exact ih (fun x h1 h2 => hno x h1 (Nat.lt_succ_of_lt h2))

private def checkPrimesRow (r : ℕ) : Bool :=
  (List.range 32).all fun off =>
    if 768 ≤ r * 32 + off then true
    else
      let lo := if r * 32 + off = 0 then 0 else getPrime (r * 32 + off - 1) + 1
      let p := getPrime (r * 32 + off)
      decide (lo ≤ p) && allCompBetween lo p && isPrimeSmall p

private def checkPrimesBlock (r0 len : ℕ) : Bool :=
  (List.range len).all fun dr => checkPrimesRow (r0 + dr)

private theorem checkPrimes_0 : checkPrimesBlock 0 8 = true := by decide +kernel
private theorem checkPrimes_1 : checkPrimesBlock 8 8 = true := by decide +kernel
private theorem checkPrimes_2 : checkPrimesBlock 16 8 = true := by decide +kernel

private theorem checkPrimesRow_ok : ∀ r < 24, checkPrimesRow r = true := by
  intro r hr
  have hdisj : r < 8 ∨ (8 ≤ r ∧ r < 16) ∨ 16 ≤ r := by omega
  rcases hdisj with h0 | ⟨hlo1, hhi1⟩ | h2
  · have hc := checkPrimes_0
    simp only [checkPrimesBlock, List.all_eq_true, List.mem_range] at hc
    simpa [show 0 + (r - 0) = r by omega] using hc (r - 0) (by omega)
  · have hc := checkPrimes_1
    simp only [checkPrimesBlock, List.all_eq_true, List.mem_range] at hc
    simpa [show 8 + (r - 8) = r by omega] using hc (r - 8) (by omega)
  · have hc := checkPrimes_2
    simp only [checkPrimesBlock, List.all_eq_true, List.mem_range] at hc
    simpa [show 16 + (r - 16) = r by omega] using hc (r - 16) (by omega)

private theorem checkPrimes_spec :
    ∀ k < 768, getPrime k = Nat.nth Nat.Prime k ∧ Nat.count Nat.Prime (getPrime k + 1) = k + 1 := by
  intro k
  induction k with
  | zero =>
    intro _
    have hrow := checkPrimesRow_ok 0 (by omega)
    simp only [checkPrimesRow, List.all_eq_true, List.mem_range] at hrow
    have hitem := hrow 0 (by omega)
    rw [if_neg (by omega), if_pos rfl] at hitem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hitem
    rcases hitem with ⟨⟨hle, hcomp⟩, hpBool⟩
    have hp : (getPrime 0).Prime := (isPrimeSmall_iff _).mp hpBool
    have hcnt : Nat.count Nat.Prime (getPrime 0) = 0 := by
      rw [count_eq_of_no_primes 0 (getPrime 0) hle (allCompBetween_spec 0 _ hcomp)]
      exact @Nat.count_zero Nat.Prime _
    have hnth : Nat.nth Nat.Prime 0 = getPrime 0 := by
      have := Nat.nth_count hp; rwa [hcnt] at this
    refine ⟨hnth.symm, ?_⟩
    rw [Nat.count_succ, if_pos hp, hcnt]
  | succ k ih =>
    intro hk
    have ihk := ih (by omega)
    have hrow := checkPrimesRow_ok ((k + 1) / 32) (by omega)
    simp only [checkPrimesRow, List.all_eq_true, List.mem_range] at hrow
    have hitem := hrow ((k + 1) % 32) (by omega)
    rw [show (k + 1) / 32 * 32 + (k + 1) % 32 = k + 1 by omega,
      if_neg (by omega : ¬ 768 ≤ k + 1),
      if_neg (by omega : k + 1 ≠ 0), Nat.add_sub_cancel] at hitem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hitem
    rcases hitem with ⟨⟨hle, hcomp⟩, hpBool⟩
    have hp : (getPrime (k + 1)).Prime := (isPrimeSmall_iff _).mp hpBool
    have hcnt : Nat.count Nat.Prime (getPrime (k + 1)) = k + 1 := by
      rw [count_eq_of_no_primes (getPrime k + 1) (getPrime (k + 1)) hle (allCompBetween_spec _ _ hcomp), ihk.2]
    have hnth : Nat.nth Nat.Prime (k + 1) = getPrime (k + 1) := by
      have := Nat.nth_count hp; rwa [hcnt] at this
    refine ⟨hnth.symm, ?_⟩
    rw [Nat.count_succ, if_pos hp, hcnt]

private def checkWit (n : ℕ) (w : ℕ × ℕ) : Bool :=
  let p := w.1; let q := w.2
  decide (0 < q) && decide (q ≤ 768) && decide (p + q = n) &&
    isPrimeSmall p && isPrimeSmall (p + 2) && isPrimeSmall (p + getPrime (q - 1) + 1)

private def checkBlk (start : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | w :: ws => checkWit start w && checkBlk (start + 1) ws

private theorem checkBlk_sound (start : ℕ) (ws : List (ℕ × ℕ)) (h : checkBlk start ws = true) :
    ∀ i (hi : i < ws.length), checkWit (start + i) ws[i] = true := by
  induction ws generalizing start with
  | nil => intro i hi; simp at hi
  | cons w rest ih =>
    intro i hi
    simp only [checkBlk, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ j =>
      have := ih (start + 1) h.2 j (by simp at hi; omega)
      rwa [Nat.add_assoc, Nat.add_comm 1 j] at this

private theorem checkWit_sound {n : ℕ} {w : ℕ × ℕ} (h : checkWit n w = true) :
    ∃ p q : ℕ, 0 < q ∧ p + q = n ∧ p.Prime ∧ (p + 2).Prime ∧ (p + prime q + 1).Prime := by
  simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hq0, hq768⟩, hsum⟩, hp1⟩, hp2⟩, hp3⟩
  refine ⟨w.1, w.2, hq0, hsum, (isPrimeSmall_iff _).mp hp1, (isPrimeSmall_iff _).mp hp2, ?_⟩
  have hpr : prime w.2 = getPrime (w.2 - 1) := (checkPrimes_spec (w.2 - 1) (by omega)).1.symm
  rw [hpr]
  exact (isPrimeSmall_iff _).mp hp3

private def wC_0 : List (ℕ × ℕ) := [(11, 3), (11, 4), (11, 5), (5, 12), (11, 7), (11, 8), (17, 3), (11, 10), (17, 5), (17, 6), (11, 13), (17, 8), (17, 9), (17, 10), (11, 17), (11, 18)]
private theorem checkC_0 : checkBlk 14 wC_0 = true := by decide +kernel
private def wC_1 : List (ℕ × ℕ) := [(17, 13), (17, 14), (5, 27), (29, 4), (29, 5), (29, 6), (29, 7), (17, 20), (29, 9), (29, 10), (29, 11), (29, 12), (29, 13), (29, 14), (41, 3), (29, 16)]
private theorem checkC_1 : checkBlk 30 wC_1 = true := by decide +kernel
private def wC_2 : List (ℕ × ℕ) := [(41, 5), (17, 30), (41, 7), (41, 8), (29, 21), (41, 10), (41, 11), (41, 12), (41, 13), (29, 26), (41, 15), (29, 28), (41, 17), (41, 18), (41, 19), (41, 20)]
private theorem checkC_2 : checkBlk 46 wC_2 = true := by decide +kernel
private def wC_3 : List (ℕ × ℕ) := [(29, 33), (59, 4), (59, 5), (59, 6), (41, 25), (59, 8), (59, 9), (59, 10), (41, 29), (59, 12), (59, 13), (59, 14), (59, 15), (71, 4), (71, 5), (41, 36)]
private theorem checkC_3 : checkBlk 62 wC_3 = true := by decide +kernel
private def wC_4 : List (ℕ × ℕ) := [(71, 7), (59, 20), (29, 51), (71, 10), (71, 11), (71, 12), (71, 13), (29, 56), (59, 27), (59, 28), (71, 17), (59, 30), (71, 19), (59, 32), (59, 33), (71, 22)]
private theorem checkC_4 : checkBlk 78 wC_4 = true := by decide +kernel
private def wC_5 : List (ℕ × ℕ) := [(41, 53), (59, 36), (17, 79), (71, 26), (59, 39), (71, 28), (71, 29), (59, 42), (71, 31), (17, 86), (101, 3), (101, 4), (101, 5), (71, 36), (71, 37), (41, 68)]
private theorem checkC_5 : checkBlk 94 wC_5 = true := by decide +kernel
private def wC_6 : List (ℕ × ℕ) := [(107, 3), (101, 10), (71, 41), (101, 12), (71, 43), (107, 8), (107, 9), (107, 10), (107, 11), (101, 18), (107, 13), (107, 14), (59, 63), (101, 22), (107, 17), (101, 24)]
private theorem checkC_6 : checkBlk 110 wC_6 = true := by decide +kernel
private def wC_7 : List (ℕ × ℕ) := [(101, 25), (107, 20), (107, 21), (59, 70), (107, 23), (107, 24), (101, 31), (101, 32), (107, 27), (101, 34), (101, 35), (71, 66), (59, 79), (107, 32), (101, 39), (71, 70)]
private theorem checkC_7 : checkBlk 126 wC_7 = true := by decide +kernel
private def wC_8 : List (ℕ × ℕ) := [(137, 5), (137, 6), (101, 43), (137, 8), (59, 87), (137, 10), (101, 47), (59, 90), (137, 13), (137, 14), (71, 81), (149, 4), (137, 17), (149, 6), (149, 7), (107, 50)]
private theorem checkC_8 : checkBlk 142 wC_8 = true := by decide +kernel
private def wC_9 : List (ℕ × ℕ) := [(149, 9), (149, 10), (149, 11), (137, 24), (149, 13), (149, 14), (149, 15), (107, 58), (71, 95), (149, 18), (101, 67), (137, 32), (149, 21), (149, 22), (149, 23), (149, 24)]
private theorem checkC_9 : checkBlk 158 wC_9 = true := by decide +kernel
private def wC_10 : List (ℕ × ℕ) := [(107, 67), (149, 26), (71, 105), (149, 28), (137, 41), (149, 30), (149, 31), (149, 32), (107, 75), (137, 46), (179, 5), (179, 6), (179, 7), (179, 8), (149, 39), (71, 118)]
private theorem checkC_10 : checkBlk 174 wC_10 = true := by decide +kernel
private def wC_11 : List (ℕ × ℕ) := [(179, 11), (149, 42), (107, 85), (179, 14), (191, 3), (191, 4), (179, 17), (179, 18), (137, 61), (191, 8), (149, 51), (149, 52), (191, 11), (197, 6), (191, 13), (179, 26)]
private theorem checkC_11 : checkBlk 190 wC_11 = true := by decide +kernel
private def wC_12 : List (ℕ × ℕ) := [(191, 15), (197, 10), (197, 11), (179, 30), (197, 13), (197, 14), (179, 33), (197, 16), (197, 17), (191, 24), (179, 37), (197, 20), (197, 21), (197, 22), (197, 23), (149, 72)]
private theorem checkC_12 : checkBlk 206 wC_12 = true := by decide +kernel
private def wC_13 : List (ℕ × ℕ) := [(137, 85), (179, 44), (137, 87), (191, 34), (197, 29), (197, 30), (191, 37), (179, 50), (227, 3), (197, 34), (227, 5), (227, 6), (191, 43), (179, 56), (227, 9), (227, 10)]
private theorem checkC_13 : checkBlk 222 wC_13 = true := by decide +kernel
private def wC_14 : List (ℕ × ℕ) := [(179, 59), (197, 42), (227, 13), (227, 14), (179, 63), (227, 16), (239, 5), (197, 48), (239, 7), (137, 110), (239, 9), (239, 10), (239, 11), (239, 12), (239, 13), (239, 14)]
private theorem checkC_14 : checkBlk 238 wC_14 = true := by decide +kernel
private def wC_15 : List (ℕ × ℕ) := [(227, 27), (239, 16), (227, 29), (197, 60), (239, 19), (239, 20), (239, 21), (227, 34), (137, 125), (227, 36), (239, 25), (137, 128), (191, 75), (239, 28), (239, 29), (239, 30)]
private theorem checkC_15 : checkBlk 254 wC_15 = true := by decide +kernel
private def wC_16 : List (ℕ × ℕ) := [(239, 31), (227, 44), (197, 75), (269, 4), (269, 5), (269, 6), (239, 37), (227, 50), (269, 9), (227, 52), (239, 41), (269, 12), (269, 13), (269, 14), (269, 15), (239, 46)]
private theorem checkC_16 : checkBlk 270 wC_16 = true := by decide +kernel
private def wC_17 : List (ℕ × ℕ) := [(281, 5), (269, 18), (269, 19), (227, 62), (179, 111), (281, 10), (281, 11), (269, 24), (269, 25), (239, 56), (269, 27), (227, 70), (269, 29), (269, 30), (281, 19), (281, 20)]
private theorem checkC_17 : checkBlk 286 wC_17 = true := by decide +kernel
private def wC_18 : List (ℕ × ℕ) := [(239, 63), (269, 34), (269, 35), (269, 36), (281, 25), (281, 26), (239, 69), (281, 28), (269, 41), (239, 72), (281, 31), (269, 44), (311, 3), (281, 34), (281, 35), (281, 36)]
private theorem checkC_18 : checkBlk 302 wC_18 = true := by decide +kernel
private def wC_19 : List (ℕ × ℕ) := [(281, 37), (311, 8), (281, 39), (269, 52), (281, 41), (311, 12), (311, 13), (239, 86), (311, 15), (269, 58), (269, 59), (311, 18), (311, 19), (311, 20), (269, 63), (281, 52)]
private theorem checkC_19 : checkBlk 318 wC_19 = true := by decide +kernel
private def wC_20 : List (ℕ × ℕ) := [(281, 53), (311, 24), (311, 25), (269, 68), (269, 69), (311, 28), (311, 29), (281, 60), (311, 31), (311, 32), (311, 33), (281, 64), (311, 35), (311, 36), (281, 67), (281, 68)]
private theorem checkC_20 : checkBlk 334 wC_20 = true := by decide +kernel
private def wC_21 : List (ℕ × ℕ) := [(347, 3), (281, 70), (347, 5), (281, 72), (311, 43), (347, 8), (311, 45), (269, 88), (347, 11), (269, 90), (347, 13), (311, 50), (281, 81), (347, 16), (269, 95), (347, 18)]
private theorem checkC_21 : checkBlk 350 wC_21 = true := by decide +kernel
private def wC_22 : List (ℕ × ℕ) := [(311, 55), (347, 20), (347, 21), (281, 88), (347, 23), (311, 60), (239, 133), (347, 26), (311, 63), (281, 94), (347, 29), (347, 30), (311, 67), (347, 32), (311, 69), (347, 34)]
private theorem checkC_22 : checkBlk 366 wC_22 = true := by decide +kernel
private def wC_23 : List (ℕ × ℕ) := [(281, 101), (347, 36), (239, 145), (269, 116), (311, 75), (347, 40), (311, 77), (311, 78), (281, 109), (347, 44), (269, 123), (347, 46), (311, 83), (347, 48), (311, 85), (347, 50)]
private theorem checkC_23 : checkBlk 382 wC_23 = true := by decide +kernel
private def wC_24 : List (ℕ × ℕ) := [(311, 87), (347, 52), (311, 89), (347, 54), (269, 133), (227, 176), (347, 57), (347, 58), (311, 95), (281, 126), (347, 61), (347, 62), (281, 129), (347, 64), (347, 65), (269, 144)]
private theorem checkC_24 : checkBlk 398 wC_24 = true := by decide +kernel
private def wC_25 : List (ℕ × ℕ) := [(281, 133), (311, 104), (311, 105), (281, 136), (347, 71), (281, 138), (311, 109), (281, 140), (347, 75), (281, 142), (419, 5), (419, 6), (179, 247), (419, 8), (419, 9), (419, 10)]
private theorem checkC_25 : checkBlk 414 wC_25 = true := by decide +kernel
private def wC_26 : List (ℕ × ℕ) := [(269, 161), (419, 12), (419, 13), (419, 14), (419, 15), (431, 4), (431, 5), (347, 90), (431, 7), (419, 20), (311, 129), (431, 10), (431, 11), (419, 24), (347, 97), (419, 26)]
private theorem checkC_26 : checkBlk 430 wC_26 = true := by decide +kernel
private def wC_27 : List (ℕ × ℕ) := [(431, 15), (239, 208), (431, 17), (281, 168), (431, 19), (431, 20), (419, 33), (281, 172), (419, 35), (431, 24), (419, 37), (311, 146), (419, 39), (419, 40), (431, 29), (419, 42)]
private theorem checkC_27 : checkBlk 446 wC_27 = true := by decide +kernel
private def wC_28 : List (ℕ × ℕ) := [(191, 271), (431, 32), (461, 3), (431, 34), (419, 47), (419, 48), (461, 7), (347, 122), (431, 39), (461, 10), (419, 53), (461, 12), (461, 13), (419, 56), (461, 15), (431, 46)]
private theorem checkC_28 : checkBlk 462 wC_28 = true := by decide +kernel
private def wC_29 : List (ℕ × ℕ) := [(461, 17), (461, 18), (431, 49), (431, 50), (419, 63), (461, 22), (431, 53), (431, 54), (419, 67), (461, 26), (431, 57), (461, 28), (461, 29), (311, 180), (419, 73), (461, 32)]
private theorem checkC_29 : checkBlk 478 wC_29 = true := by decide +kernel
private def wC_30 : List (ℕ × ℕ) := [(461, 33), (461, 34), (419, 77), (461, 36), (461, 37), (431, 68), (419, 81), (239, 262), (461, 41), (461, 42), (461, 43), (419, 86), (461, 45), (461, 46), (461, 47), (431, 78)]
private theorem checkC_30 : checkBlk 494 wC_30 = true := by decide +kernel
private def wC_31 : List (ℕ × ℕ) := [(419, 91), (461, 50), (419, 93), (461, 52), (431, 83), (197, 318), (461, 55), (419, 98), (431, 87), (461, 58), (461, 59), (461, 60), (419, 103), (431, 92), (461, 63), (461, 64)]
private theorem checkC_31 : checkBlk 510 wC_31 = true := by decide +kernel
private def wC_32 : List (ℕ × ℕ) := [(239, 287), (419, 108), (431, 97), (521, 8), (461, 69), (461, 70), (347, 185), (461, 72), (521, 13), (419, 116), (521, 15), (431, 106), (431, 107), (461, 78), (461, 79), (521, 20)]
private theorem checkC_32 : checkBlk 526 wC_32 = true := by decide +kernel
private def wC_33 : List (ℕ × ℕ) := [(461, 81), (521, 22), (431, 113), (431, 114), (521, 25), (347, 200), (461, 87), (461, 88), (521, 29), (431, 120), (461, 91), (521, 32), (521, 33), (521, 34), (431, 125), (521, 36)]
private theorem checkC_33 : checkBlk 542 wC_33 = true := by decide +kernel
private def wC_34 : List (ℕ × ℕ) := [(461, 97), (461, 98), (419, 141), (239, 322), (521, 41), (461, 102), (419, 145), (461, 104), (521, 45), (461, 106), (521, 47), (419, 150), (461, 109), (521, 50), (461, 111), (569, 4)]
private theorem checkC_34 : checkBlk 558 wC_34 = true := by decide +kernel
private def wC_35 : List (ℕ × ℕ) := [(419, 155), (521, 54), (569, 7), (461, 116), (569, 9), (569, 10), (569, 11), (569, 12), (461, 121), (569, 14), (569, 15), (431, 154), (461, 125), (569, 18), (521, 67), (569, 20)]
private theorem checkC_35 : checkBlk 574 wC_35 = true := by decide +kernel
private def wC_36 : List (ℕ × ℕ) := [(569, 21), (431, 160), (569, 23), (569, 24), (461, 133), (239, 356), (569, 27), (569, 28), (521, 77), (569, 30), (461, 139), (569, 32), (521, 81), (599, 4), (569, 35), (599, 6)]
private theorem checkC_36 : checkBlk 590 wC_36 = true := by decide +kernel
private def wC_37 : List (ℕ × ℕ) := [(599, 7), (599, 8), (521, 87), (569, 40), (599, 11), (569, 42), (599, 13), (599, 14), (599, 15), (599, 16), (599, 17), (599, 18), (569, 49), (311, 308), (599, 21), (569, 52)]
private theorem checkC_37 : checkBlk 606 wC_37 = true := by decide +kernel
private def wC_38 : List (ℕ × ℕ) := [(599, 23), (617, 6), (569, 55), (599, 26), (617, 9), (617, 10), (599, 29), (461, 168), (617, 13), (617, 14), (569, 63), (599, 34), (617, 17), (599, 36), (599, 37), (569, 68)]
private theorem checkC_38 : checkBlk 622 wC_38 = true := by decide +kernel
private def wC_39 : List (ℕ × ℕ) := [(617, 21), (599, 40), (617, 23), (569, 72), (569, 73), (617, 26), (641, 3), (569, 76), (641, 5), (599, 48), (641, 7), (641, 8), (521, 129), (617, 34), (641, 11), (617, 36)]
private theorem checkC_39 : checkBlk 638 wC_39 = true := by decide +kernel
private def wC_40 : List (ℕ × ℕ) := [(641, 13), (599, 56), (569, 87), (521, 136), (641, 17), (599, 60), (641, 19), (617, 44), (599, 63), (599, 64), (617, 47), (659, 6), (659, 7), (641, 26), (659, 9), (617, 52)]
private theorem checkC_40 : checkBlk 654 wC_40 = true := by decide +kernel
private def wC_41 : List (ℕ × ℕ) := [(659, 11), (461, 210), (659, 13), (641, 32), (617, 57), (599, 76), (659, 17), (599, 78), (659, 19), (617, 62), (659, 21), (659, 22), (659, 23), (641, 42), (659, 25), (659, 26)]
private theorem checkC_41 : checkBlk 670 wC_41 = true := by decide +kernel
private def wC_42 : List (ℕ × ℕ) := [(641, 45), (617, 70), (659, 29), (659, 30), (659, 31), (617, 74), (659, 33), (641, 52), (659, 35), (659, 36), (617, 79), (659, 38), (659, 39), (617, 82), (659, 41), (617, 84)]
private theorem checkC_42 : checkBlk 686 wC_42 = true := by decide +kernel
private def wC_43 : List (ℕ × ℕ) := [(599, 103), (659, 44), (659, 45), (659, 46), (599, 107), (659, 48), (659, 49), (617, 92), (569, 141), (641, 70), (617, 95), (659, 54), (641, 73), (569, 146), (659, 57), (569, 148)]
private theorem checkC_43 : checkBlk 702 wC_43 = true := by decide +kernel
private def wC_44 : List (ℕ × ℕ) := [(659, 59), (659, 60), (617, 103), (659, 62), (659, 63), (659, 64), (599, 125), (659, 66), (659, 67), (659, 68), (641, 87), (659, 70), (659, 71), (659, 72), (641, 91), (659, 74)]
private theorem checkC_44 : checkBlk 718 wC_44 = true := by decide +kernel
private def wC_45 : List (ℕ × ℕ) := [(659, 75), (569, 166), (659, 77), (617, 120), (659, 79), (659, 80), (521, 219), (617, 124), (659, 83), (659, 84), (617, 127), (659, 86), (659, 87), (659, 88), (641, 107), (659, 90)]
private theorem checkC_45 : checkBlk 734 wC_45 = true := by decide +kernel
private def wC_46 : List (ℕ × ℕ) := [(569, 181), (599, 152), (641, 111), (659, 94), (641, 113), (659, 96), (419, 337), (659, 98), (617, 141), (659, 100), (569, 191), (659, 102), (659, 103), (659, 104), (659, 105), (659, 106)]
private theorem checkC_46 : checkBlk 750 wC_46 = true := by decide +kernel
private def wC_47 : List (ℕ × ℕ) := [(461, 305), (617, 150), (659, 109), (641, 128), (599, 171), (599, 172), (659, 113), (659, 114), (659, 115), (659, 116), (659, 117), (659, 118), (599, 179), (659, 120), (659, 121), (641, 140)]
private theorem checkC_47 : checkBlk 766 wC_47 = true := by decide +kernel
private def wC_48 : List (ℕ × ℕ) := [(641, 141), (617, 166), (617, 167), (659, 126), (641, 145), (641, 146), (617, 171), (641, 148), (659, 131), (419, 372), (617, 175), (641, 152), (617, 177), (659, 136), (659, 137), (659, 138)]
private theorem checkC_48 : checkBlk 782 wC_48 = true := by decide +kernel
private def wC_49 : List (ℕ × ℕ) := [(569, 229), (641, 158), (659, 141), (659, 142), (659, 143), (659, 144), (659, 145), (659, 146), (641, 165), (569, 238), (599, 209), (659, 150), (617, 193), (599, 212), (659, 153), (641, 172)]
private theorem checkC_49 : checkBlk 798 wC_49 = true := by decide +kernel
private def wC_50 : List (ℕ × ℕ) := [(809, 5), (809, 6), (809, 7), (809, 8), (659, 159), (809, 10), (659, 161), (659, 162), (659, 163), (809, 14), (821, 3), (821, 4), (617, 209), (659, 168), (821, 7), (809, 20)]
private theorem checkC_50 : checkBlk 814 wC_50 = true := by decide +kernel
private def wC_51 : List (ℕ × ℕ) := [(809, 21), (569, 262), (827, 5), (821, 12), (821, 13), (809, 26), (599, 237), (827, 10), (827, 11), (821, 18), (809, 31), (809, 32), (809, 33), (827, 16), (827, 17), (821, 24)]
private theorem checkC_51 : checkBlk 830 wC_51 = true := by decide +kernel
private def wC_52 : List (ℕ × ℕ) := [(821, 25), (659, 188), (809, 39), (827, 22), (827, 23), (809, 42), (659, 193), (827, 26), (659, 195), (809, 46), (827, 29), (827, 30), (659, 199), (809, 50), (857, 3), (827, 34)]
private theorem checkC_52 : checkBlk 846 wC_52 = true := by decide +kernel
private def wC_53 : List (ℕ × ℕ) := [(827, 35), (809, 54), (821, 43), (857, 8), (857, 9), (857, 10), (821, 47), (827, 42), (827, 43), (827, 44), (809, 63), (857, 16), (827, 47), (857, 18), (659, 217), (857, 20)]
private theorem checkC_53 : checkBlk 862 wC_53 = true := by decide +kernel
private def wC_54 : List (ℕ × ℕ) := [(827, 51), (857, 22), (857, 23), (857, 24), (659, 223), (827, 56), (881, 3), (809, 76), (857, 29), (857, 30), (821, 67), (659, 230), (809, 81), (881, 10), (659, 233), (881, 12)]
private theorem checkC_54 : checkBlk 878 wC_54 = true := by decide +kernel
private def wC_55 : List (ℕ × ℕ) := [(809, 85), (857, 38), (881, 15), (857, 40), (881, 17), (857, 42), (857, 43), (881, 20), (809, 93), (809, 94), (857, 47), (881, 24), (827, 79), (881, 26), (857, 51), (857, 52)]
private theorem checkC_55 : checkBlk 894 wC_55 = true := by decide +kernel
private def wC_56 : List (ℕ × ℕ) := [(881, 29), (857, 54), (881, 31), (881, 32), (881, 33), (881, 34), (881, 35), (881, 36), (881, 37), (857, 62), (881, 39), (827, 94), (881, 41), (881, 42), (659, 265), (809, 116)]
private theorem checkC_56 : checkBlk 910 wC_56 = true := by decide +kernel
private def wC_57 : List (ℕ × ℕ) := [(809, 117), (821, 106), (881, 47), (857, 72), (881, 49), (857, 74), (857, 75), (809, 124), (881, 53), (809, 126), (857, 79), (827, 110), (881, 57), (881, 58), (857, 83), (881, 60)]
private theorem checkC_57 : checkBlk 926 wC_57 = true := by decide +kernel
private def wC_58 : List (ℕ × ℕ) := [(857, 85), (857, 86), (857, 87), (881, 64), (857, 89), (857, 90), (881, 67), (809, 140), (881, 69), (881, 70), (569, 383), (857, 96), (881, 73), (821, 134), (857, 99), (857, 100)]
private theorem checkC_58 : checkBlk 942 wC_58 = true := by decide +kernel
private def wC_59 : List (ℕ × ℕ) := [(827, 131), (881, 78), (881, 79), (881, 80), (881, 81), (881, 82), (827, 137), (857, 108), (881, 85), (857, 110), (809, 159), (857, 112), (617, 353), (659, 312), (857, 115), (881, 92)]
private theorem checkC_59 : checkBlk 958 wC_59 = true := by decide +kernel
private def wC_60 : List (ℕ × ℕ) := [(809, 165), (881, 94), (881, 95), (821, 156), (821, 157), (857, 122), (821, 159), (881, 100), (881, 101), (881, 102), (857, 127), (881, 104), (881, 105), (881, 106), (857, 131), (857, 132)]
private theorem checkC_60 : checkBlk 974 wC_60 = true := by decide +kernel
private def wC_61 : List (ℕ × ℕ) := [(881, 109), (881, 110), (881, 111), (857, 136), (881, 113), (659, 336), (821, 175), (881, 116), (857, 141), (617, 382), (659, 341), (827, 174), (881, 121), (857, 146), (881, 123), (827, 178)]
private theorem checkC_61 : checkBlk 990 wC_61 = true := by decide +kernel
private def wC_62 : List (ℕ × ℕ) := [(809, 197), (881, 126), (809, 199), (881, 128), (881, 129), (821, 190), (881, 131), (617, 396), (857, 157), (857, 158), (809, 207), (827, 190), (809, 209), (881, 138), (827, 193), (809, 212)]
private theorem checkC_62 : checkBlk 1006 wC_62 = true := by decide +kernel
private def wC_63 : List (ℕ × ℕ) := [(881, 141), (821, 202), (1019, 5), (1019, 6), (857, 169), (1019, 8), (857, 171), (1019, 10), (1019, 11), (821, 210), (1019, 13), (1019, 14), (809, 225), (1031, 4), (881, 155), (821, 216)]
private theorem checkC_63 : checkBlk 1022 wC_63 = true := by decide +kernel
private def wC_64 : List (ℕ × ℕ) := [(1031, 7), (1031, 8), (1019, 21), (1031, 10), (1031, 11), (1031, 12), (1019, 25), (809, 236), (1019, 27), (821, 226), (1031, 17), (1031, 18), (857, 193), (1031, 20), (881, 171), (821, 232)]
private theorem checkC_64 : checkBlk 1038 wC_64 = true := by decide +kernel
private def wC_65 : List (ℕ × ℕ) := [(1049, 5), (1049, 6), (1031, 25), (1049, 8), (1019, 39), (1019, 40), (641, 419), (1049, 12), (1049, 13), (1049, 14), (1049, 15), (1061, 4), (1049, 17), (827, 240), (1049, 19), (1019, 50)]
private theorem checkC_65 : checkBlk 1054 wC_65 = true := by decide +kernel
private def wC_66 : List (ℕ × ℕ) := [(1049, 21), (1061, 10), (1061, 11), (1031, 42), (1061, 13), (1049, 26), (1061, 15), (1031, 46), (1019, 59), (1061, 18), (1061, 19), (1049, 32), (1049, 33), (881, 202), (659, 425), (1061, 24)]
private theorem checkC_66 : checkBlk 1070 wC_66 = true := by decide +kernel
private def wC_67 : List (ℕ × ℕ) := [(1031, 55), (1061, 26), (1049, 39), (1049, 40), (1061, 29), (1049, 42), (881, 211), (1061, 32), (1091, 3), (1061, 34), (1091, 5), (1061, 36), (1091, 7), (1049, 50), (1061, 39), (1049, 52)]
private theorem checkC_67 : checkBlk 1086 wC_67 = true := by decide +kernel
private def wC_68 : List (ℕ × ℕ) := [(1091, 11), (1091, 12), (1049, 55), (827, 278), (1061, 45), (1049, 58), (1091, 17), (1091, 18), (1061, 49), (1091, 20), (1031, 81), (1091, 22), (1061, 53), (1091, 24), (1061, 55), (1091, 26)]
private theorem checkC_68 : checkBlk 1102 wC_68 = true := by decide +kernel
private def wC_69 : List (ℕ × ℕ) := [(1031, 87), (1049, 70), (1091, 29), (1049, 72), (1031, 91), (1091, 32), (1091, 33), (1091, 34), (1049, 77), (1049, 78), (1091, 37), (1061, 68), (1091, 39), (1049, 82), (1049, 83), (1049, 84)]
private theorem checkC_69 : checkBlk 1118 wC_69 = true := by decide +kernel
private def wC_70 : List (ℕ × ℕ) := [(1091, 43), (1049, 86), (1091, 45), (1091, 46), (1091, 47), (1061, 78), (1091, 49), (1091, 50), (1061, 81), (1061, 82), (1061, 83), (1049, 96), (1049, 97), (1049, 98), (1091, 57), (1019, 130)]
private theorem checkC_70 : checkBlk 1134 wC_70 = true := by decide +kernel
private def wC_71 : List (ℕ × ℕ) := [(1061, 89), (1091, 60), (1049, 103), (1049, 104), (1091, 63), (1061, 94), (1151, 5), (1091, 66), (1091, 67), (1151, 8), (1091, 69), (1151, 10), (1061, 101), (1091, 72), (1151, 13), (1031, 134)]
private theorem checkC_71 : checkBlk 1150 wC_71 = true := by decide +kernel
private def wC_72 : List (ℕ × ℕ) := [(1091, 75), (1049, 118), (1091, 77), (1151, 18), (1091, 79), (1151, 20), (1091, 81), (1151, 22), (1091, 83), (1019, 156), (1151, 25), (1031, 146), (1049, 129), (1151, 28), (1091, 89), (1061, 120)]
private theorem checkC_72 : checkBlk 1166 wC_72 = true := by decide +kernel
private def wC_73 : List (ℕ × ℕ) := [(1151, 31), (1151, 32), (1151, 33), (1151, 34), (1151, 35), (1151, 36), (1091, 97), (1091, 98), (1151, 39), (1049, 142), (1061, 131), (1049, 144), (1049, 145), (1049, 146), (1091, 105), (1091, 106)]
private theorem checkC_73 : checkBlk 1182 wC_73 = true := by decide +kernel
private def wC_74 : List (ℕ × ℕ) := [(1019, 179), (1049, 150), (857, 343), (1151, 50), (1091, 111), (1031, 172), (1091, 113), (1061, 144), (1151, 55), (1091, 116), (1049, 159), (1151, 58), (1151, 59), (1151, 60), (1091, 121), (881, 332)]
private theorem checkC_74 : checkBlk 1198 wC_74 = true := by decide +kernel
private def wC_75 : List (ℕ × ℕ) := [(1151, 63), (1061, 154), (1091, 125), (1061, 156), (1151, 67), (1151, 68), (1151, 69), (1061, 160), (1091, 131), (1151, 72), (1061, 163), (1049, 176), (1151, 75), (1091, 136), (1061, 167), (1151, 78)]
private theorem checkC_75 : checkBlk 1214 wC_75 = true := by decide +kernel
private def wC_76 : List (ℕ × ℕ) := [(1151, 79), (1091, 140), (1151, 81), (1229, 4), (1151, 83), (1031, 204), (1019, 217), (1229, 8), (1151, 87), (1229, 10), (1151, 89), (1061, 180), (1151, 91), (1091, 152), (1229, 15), (1229, 16)]
private theorem checkC_76 : checkBlk 1230 wC_76 = true := by decide +kernel
private def wC_77 : List (ℕ × ℕ) := [(1229, 17), (1229, 18), (1229, 19), (1229, 20), (1229, 21), (1151, 100), (1151, 101), (1229, 24), (1229, 25), (1151, 104), (1151, 105), (1049, 208), (1091, 167), (1091, 168), (1049, 211), (1229, 32)]
private theorem checkC_77 : checkBlk 1246 wC_77 = true := by decide +kernel
private def wC_78 : List (ℕ × ℕ) := [(1229, 33), (1091, 172), (1031, 233), (1229, 36), (1151, 115), (1091, 176), (1091, 177), (1091, 178), (1229, 41), (1151, 120), (1091, 181), (1229, 44), (1229, 45), (1229, 46), (1061, 215), (1229, 48)]
private theorem checkC_78 : checkBlk 1262 wC_78 = true := by decide +kernel
private def wC_79 : List (ℕ × ℕ) := [(1151, 127), (1229, 50), (1277, 3), (1091, 190), (1277, 5), (1277, 6), (1229, 55), (1277, 8), (1277, 9), (1277, 10), (1091, 197), (1229, 60), (1277, 13), (1277, 14), (1049, 243), (1289, 4)]
private theorem checkC_79 : checkBlk 1278 wC_79 = true := by decide +kernel
private def wC_80 : List (ℕ × ℕ) := [(1289, 5), (1289, 6), (1289, 7), (1229, 68), (1091, 207), (1289, 10), (1289, 11), (1289, 12), (1229, 73), (1091, 212), (1301, 3), (1229, 76), (1229, 77), (1229, 78), (1301, 7), (1301, 8)]
private theorem checkC_80 : checkBlk 1294 wC_80 = true := by decide +kernel
private def wC_81 : List (ℕ × ℕ) := [(1151, 159), (1031, 280), (1289, 23), (1277, 36), (1229, 85), (1061, 254), (1151, 165), (1277, 40), (1301, 17), (1277, 42), (1229, 91), (1301, 20), (1289, 33), (1319, 4), (1289, 35), (1229, 96)]
private theorem checkC_81 : checkBlk 1310 wC_81 = true := by decide +kernel
private def wC_82 : List (ℕ × ℕ) := [(1301, 25), (1289, 38), (1277, 51), (1301, 28), (1229, 101), (1289, 42), (1319, 13), (1301, 32), (1319, 15), (1319, 16), (1301, 35), (1319, 18), (1301, 37), (1277, 62), (1289, 51), (1319, 22)]
private theorem checkC_82 : checkBlk 1326 wC_82 = true := by decide +kernel
private def wC_83 : List (ℕ × ℕ) := [(1301, 41), (1319, 24), (1301, 43), (1289, 56), (1319, 27), (1319, 28), (1319, 29), (1319, 30), (1319, 31), (1319, 32), (1289, 63), (1319, 34), (1301, 53), (1319, 36), (1301, 55), (1319, 38)]
private theorem checkC_83 : checkBlk 1342 wC_83 = true := by decide +kernel
private def wC_84 : List (ℕ × ℕ) := [(1319, 39), (1319, 40), (1319, 41), (1301, 60), (1319, 43), (1289, 74), (1301, 63), (1301, 64), (1319, 47), (1319, 48), (1229, 139), (1319, 50), (1319, 51), (1319, 52), (1289, 83), (1319, 54)]
private theorem checkC_84 : checkBlk 1358 wC_84 = true := by decide +kernel
private def wC_85 : List (ℕ × ℕ) := [(1301, 73), (1319, 56), (1277, 99), (1289, 88), (1319, 59), (1319, 60), (1091, 289), (1319, 62), (1319, 63), (1301, 82), (1301, 83), (1319, 66), (1301, 85), (1319, 68), (1319, 69), (1319, 70)]
private theorem checkC_85 : checkBlk 1374 wC_85 = true := by decide +kernel
private def wC_86 : List (ℕ × ℕ) := [(1049, 341), (1289, 102), (1049, 343), (1319, 74), (1319, 75), (1289, 106), (1319, 77), (1151, 246), (1319, 79), (1301, 98), (1151, 249), (1319, 82), (1289, 113), (1319, 84), (1319, 85), (1301, 104)]
private theorem checkC_86 : checkBlk 1390 wC_86 = true := by decide +kernel
private def wC_87 : List (ℕ × ℕ) := [(1301, 105), (1319, 88), (1301, 107), (1319, 90), (1319, 91), (1091, 320), (1277, 135), (1319, 94), (1229, 185), (1319, 96), (1301, 115), (1277, 140), (1289, 129), (1319, 100), (1319, 101), (1319, 102)]
private theorem checkC_87 : checkBlk 1406 wC_87 = true := by decide +kernel
private def wC_88 : List (ℕ × ℕ) := [(1091, 331), (1319, 104), (1301, 123), (1229, 196), (1319, 107), (1319, 108), (1301, 127), (1289, 140), (1427, 3), (1319, 112), (1427, 5), (1091, 342), (1319, 115), (1427, 8), (1427, 9), (1151, 286)]
private theorem checkC_88 : checkBlk 1422 wC_88 = true := by decide +kernel
private def wC_89 : List (ℕ × ℕ) := [(1427, 11), (1319, 120), (1301, 139), (1427, 14), (1319, 123), (1427, 16), (1427, 17), (1427, 18), (1319, 127), (1427, 20), (1277, 171), (1319, 130), (1427, 23), (1319, 132), (1301, 151), (1091, 362)]
private theorem checkC_89 : checkBlk 1438 wC_89 = true := by decide +kernel
private def wC_90 : List (ℕ × ℕ) := [(1427, 27), (1451, 4), (1289, 167), (1301, 156), (1301, 157), (1451, 8), (1319, 141), (1451, 10), (1451, 11), (1451, 12), (1451, 13), (1301, 164), (1451, 15), (1427, 40), (1451, 17), (1427, 42)]
private theorem checkC_90 : checkBlk 1454 wC_90 = true := by decide +kernel
private def wC_91 : List (ℕ × ℕ) := [(1427, 43), (1451, 20), (1319, 153), (1451, 22), (1301, 173), (1289, 186), (1451, 25), (1451, 26), (1151, 327), (1451, 28), (1427, 53), (1319, 162), (1451, 31), (1451, 32), (1481, 3), (1481, 4)]
private theorem checkC_91 : checkBlk 1470 wC_91 = true := by decide +kernel
private def wC_92 : List (ℕ × ℕ) := [(1481, 5), (1427, 60), (1481, 7), (1427, 62), (1487, 3), (1481, 10), (1487, 5), (1289, 204), (1481, 13), (1151, 344), (1487, 9), (1427, 70), (1451, 47), (1481, 18), (1481, 19), (1487, 14)]
private theorem checkC_92 : checkBlk 1486 wC_92 = true := by decide +kernel
private def wC_93 : List (ℕ × ℕ) := [(1301, 201), (1427, 76), (1451, 53), (1487, 18), (1481, 25), (1487, 20), (1451, 57), (1487, 22), (1487, 23), (1451, 60), (1481, 31), (1481, 32), (1481, 33), (1481, 34), (1487, 29), (1487, 30)]
private theorem checkC_93 : checkBlk 1502 wC_93 = true := by decide +kernel
private def wC_94 : List (ℕ × ℕ) := [(1451, 67), (1487, 32), (1319, 201), (1487, 34), (1487, 35), (1481, 42), (1319, 205), (1427, 98), (1451, 75), (1301, 226), (1487, 41), (1487, 42), (1481, 49), (1451, 80), (1451, 81), (1481, 52)]
private theorem checkC_94 : checkBlk 1518 wC_94 = true := by decide +kernel
private def wC_95 : List (ℕ × ℕ) := [(1487, 47), (1481, 54), (1427, 109), (1427, 110), (1487, 51), (1481, 58), (1481, 59), (1319, 222), (1319, 223), (1451, 92), (1481, 63), (1487, 58), (1451, 95), (1427, 120), (1427, 121), (1451, 98)]
private theorem checkC_95 : checkBlk 1534 wC_95 = true := by decide +kernel
private def wC_96 : List (ℕ × ℕ) := [(1289, 261), (1481, 70), (1487, 65), (1427, 126), (1427, 127), (1277, 278), (1481, 75), (1451, 106), (1481, 77), (1487, 72), (1427, 133), (1487, 74), (1487, 75), (1487, 76), (1487, 77), (1319, 246)]
private theorem checkC_96 : checkBlk 1550 wC_96 = true := by decide +kernel
private def wC_97 : List (ℕ × ℕ) := [(1487, 79), (1427, 140), (1487, 81), (1451, 118), (1427, 143), (1451, 120), (1481, 91), (1487, 86), (1451, 123), (1481, 94), (1487, 89), (1487, 90), (1451, 127), (1481, 98), (1451, 129), (1487, 94)]
private theorem checkC_97 : checkBlk 1566 wC_97 = true := by decide +kernel
private def wC_98 : List (ℕ × ℕ) := [(1487, 95), (1481, 102), (1487, 97), (1427, 158), (1487, 99), (1487, 100), (1481, 107), (1451, 138), (1481, 109), (1481, 110), (1481, 111), (1451, 142), (1481, 113), (1487, 108), (1487, 109), (1487, 110)]
private theorem checkC_98 : checkBlk 1582 wC_98 = true := by decide +kernel
private def wC_99 : List (ℕ × ℕ) := [(1427, 171), (1481, 118), (1451, 149), (1481, 120), (1481, 121), (1487, 116), (1487, 117), (1451, 154), (1487, 119), (1301, 306), (1451, 157), (1487, 122), (1607, 3), (1451, 160), (1607, 5), (1607, 6)]
private theorem checkC_99 : checkBlk 1598 wC_99 = true := by decide +kernel
private def wC_100 : List (ℕ × ℕ) := [(1319, 295), (1607, 8), (1481, 135), (1607, 10), (1319, 299), (1481, 138), (1487, 133), (1427, 194), (1481, 141), (1619, 4), (1607, 17), (1607, 18), (1619, 7), (1487, 140), (1451, 177), (1487, 142)]
private theorem checkC_100 : checkBlk 1614 wC_100 = true := by decide +kernel
private def wC_101 : List (ℕ × ℕ) := [(1487, 143), (1619, 12), (1451, 181), (1619, 14), (1619, 15), (1451, 184), (1487, 149), (1607, 30), (1319, 319), (1481, 158), (1619, 21), (1619, 22), (1319, 323), (1619, 24), (1091, 553), (1619, 26)]
private theorem checkC_101 : checkBlk 1630 wC_101 = true := by decide +kernel
private def wC_102 : List (ℕ × ℕ) := [(1619, 27), (1427, 220), (1607, 41), (1619, 30), (1619, 31), (1607, 44), (1319, 333), (1619, 34), (1451, 203), (1607, 48), (1619, 37), (1619, 38), (1619, 39), (1607, 52), (1451, 209), (1619, 42)]
private theorem checkC_102 : checkBlk 1646 wC_102 = true := by decide +kernel
private def wC_103 : List (ℕ × ℕ) := [(1619, 43), (1607, 56), (1607, 57), (1607, 58), (1619, 47), (1607, 60), (1619, 49), (1607, 62), (1451, 219), (1481, 190), (1619, 53), (1619, 54), (1619, 55), (1481, 194), (1619, 57), (1667, 10)]
private theorem checkC_103 : checkBlk 1662 wC_103 = true := by decide +kernel
private def wC_104 : List (ℕ × ℕ) := [(1667, 11), (1619, 60), (1667, 13), (1619, 62), (1607, 75), (1667, 16), (1619, 65), (1481, 204), (1619, 67), (1607, 80), (1667, 21), (1667, 22), (1619, 71), (1619, 72), (1619, 73), (1619, 74)]
private theorem checkC_104 : checkBlk 1678 wC_104 = true := by decide +kernel
private def wC_105 : List (ℕ × ℕ) := [(1619, 75), (1619, 76), (1667, 29), (1619, 78), (1451, 247), (1619, 80), (1619, 81), (1607, 94), (1697, 5), (1619, 84), (1277, 427), (1667, 38), (1697, 9), (1487, 220), (1667, 41), (1619, 90)]
private theorem checkC_105 : checkBlk 1694 wC_105 = true := by decide +kernel
private def wC_106 : List (ℕ × ℕ) := [(1619, 91), (1697, 14), (1607, 105), (1667, 46), (1667, 47), (1697, 18), (1619, 97), (1619, 98), (1667, 51), (1697, 22), (1091, 629), (1697, 24), (1607, 115), (1667, 56), (1697, 27), (1319, 406)]
private theorem checkC_106 : checkBlk 1710 wC_106 = true := by decide +kernel
private def wC_107 : List (ℕ × ℕ) := [(1721, 5), (1697, 30), (1667, 61), (1721, 8), (1481, 249), (1667, 64), (1721, 11), (1721, 12), (1667, 67), (1697, 38), (1487, 249), (1697, 40), (1697, 41), (1721, 18), (1721, 19), (1619, 122)]
private theorem checkC_107 : checkBlk 1726 wC_107 = true := by decide +kernel
private def wC_108 : List (ℕ × ℕ) := [(1619, 123), (1721, 22), (1619, 125), (1721, 24), (1667, 79), (1721, 26), (1697, 51), (1667, 82), (1721, 29), (1697, 54), (1619, 133), (1667, 86), (1619, 135), (1721, 34), (1721, 35), (1721, 36)]
private theorem checkC_108 : checkBlk 1742 wC_108 = true := by decide +kernel
private def wC_109 : List (ℕ × ℕ) := [(1721, 37), (1481, 278), (1721, 39), (1619, 142), (1721, 41), (1619, 144), (1721, 43), (1619, 146), (1619, 147), (1619, 148), (1721, 47), (1487, 282), (1721, 49), (1721, 50), (1667, 105), (1697, 76)]
private theorem checkC_109 : checkBlk 1758 wC_109 = true := by decide +kernel
private def wC_110 : List (ℕ × ℕ) := [(1697, 77), (1721, 54), (1721, 55), (1667, 110), (1619, 159), (1721, 58), (1721, 59), (1721, 60), (1697, 85), (1697, 86), (1721, 63), (1487, 298), (1607, 179), (1721, 66), (1721, 67), (1667, 122)]
private theorem checkC_110 : checkBlk 1774 wC_110 = true := by decide +kernel
private def wC_111 : List (ℕ × ℕ) := [(1721, 69), (1667, 124), (1607, 185), (1787, 6), (1721, 73), (1607, 188), (1787, 9), (1697, 100), (1721, 77), (1667, 132), (1619, 181), (1787, 14), (1721, 81), (1721, 82), (1787, 17), (1619, 186)]
private theorem checkC_111 : checkBlk 1790 wC_111 = true := by decide +kernel
private def wC_112 : List (ℕ × ℕ) := [(1721, 85), (1667, 140), (1787, 21), (1787, 22), (1787, 23), (1787, 24), (1619, 193), (1787, 26), (1697, 117), (1721, 94), (1721, 95), (1787, 30), (1619, 199), (1721, 98), (1667, 153), (1697, 124)]
private theorem checkC_112 : checkBlk 1806 wC_112 = true := by decide +kernel
private def wC_113 : List (ℕ × ℕ) := [(1721, 101), (1697, 126), (1619, 205), (1787, 38), (1721, 105), (1667, 160), (1721, 107), (1697, 132), (1787, 43), (1229, 602), (1697, 135), (1787, 46), (1787, 47), (1787, 48), (1667, 169), (1787, 50)]
private theorem checkC_113 : checkBlk 1822 wC_113 = true := by decide +kernel
private def wC_114 : List (ℕ × ℕ) := [(1667, 171), (1787, 52), (1787, 53), (1787, 54), (1721, 121), (1487, 356), (1721, 123), (1667, 178), (1697, 149), (1787, 60), (1619, 229), (1787, 62), (1481, 369), (1787, 64), (1481, 371), (1697, 156)]
private theorem checkC_114 : checkBlk 1838 wC_114 = true := by decide +kernel
private def wC_115 : List (ℕ × ℕ) := [(1721, 133), (1667, 188), (1667, 189), (1787, 70), (1787, 71), (1607, 252), (1481, 379), (1787, 74), (1619, 243), (1721, 142), (1697, 167), (1721, 144), (1721, 145), (1697, 170), (1787, 81), (1721, 148)]
private theorem checkC_115 : checkBlk 1854 wC_115 = true := by decide +kernel
private def wC_116 : List (ℕ × ℕ) := [(1697, 173), (1787, 84), (1667, 205), (1619, 254), (1871, 3), (1871, 4), (1667, 209), (1787, 90), (1871, 7), (1787, 92), (1721, 159), (1871, 10), (1877, 5), (1619, 264), (1871, 13), (1787, 98)]
private theorem checkC_116 : checkBlk 1870 wC_116 = true := by decide +kernel
private def wC_117 : List (ℕ × ℕ) := [(1877, 9), (1877, 10), (1871, 17), (1871, 18), (1787, 103), (1787, 104), (1721, 171), (1877, 16), (1721, 173), (1787, 108), (1619, 277), (1877, 20), (1877, 21), (1871, 28), (1451, 449), (1721, 180)]
private theorem checkC_117 : checkBlk 1886 wC_117 = true := by decide +kernel
private def wC_118 : List (ℕ × ℕ) := [(1871, 31), (1877, 26), (1607, 297), (1871, 34), (1877, 29), (1787, 120), (1871, 37), (1697, 212), (1871, 39), (1877, 34), (1877, 35), (1877, 36), (1871, 43), (1721, 194), (1871, 45), (1787, 130)]
private theorem checkC_118 : checkBlk 1902 wC_118 = true := by decide +kernel
private def wC_119 : List (ℕ × ℕ) := [(1871, 47), (1787, 132), (1877, 43), (1697, 224), (1787, 135), (1871, 52), (1877, 47), (1721, 204), (1871, 55), (1721, 206), (1877, 51), (1871, 58), (1721, 209), (1877, 54), (1787, 145), (1877, 56)]
private theorem checkC_119 : checkBlk 1918 wC_119 = true := by decide +kernel
private def wC_120 : List (ℕ × ℕ) := [(1871, 63), (1697, 238), (1787, 149), (1697, 240), (1931, 7), (1931, 8), (1787, 153), (1871, 70), (1697, 245), (1787, 156), (1931, 13), (1667, 278), (1931, 15), (1787, 160), (1667, 281), (1931, 18)]
private theorem checkC_120 : checkBlk 1934 wC_120 = true := by decide +kernel
private def wC_121 : List (ℕ × ℕ) := [(1931, 19), (1931, 20), (1427, 525), (1931, 22), (1877, 77), (1721, 234), (1931, 25), (1877, 80), (1949, 9), (1949, 10), (1877, 83), (1949, 12), (1871, 91), (1949, 14), (1949, 15), (1949, 16)]
private theorem checkC_121 : checkBlk 1950 wC_121 = true := by decide +kernel
private def wC_122 : List (ℕ × ℕ) := [(1931, 35), (1949, 18), (1949, 19), (1877, 92), (1931, 39), (1949, 22), (1931, 41), (1949, 24), (1721, 253), (1877, 98), (1949, 27), (1931, 46), (1931, 47), (1949, 30), (1877, 103), (1949, 32)]
private theorem checkC_122 : checkBlk 1966 wC_122 = true := by decide +kernel
private def wC_123 : List (ℕ × ℕ) := [(1949, 33), (1949, 34), (1949, 35), (1787, 198), (1877, 109), (1949, 38), (1607, 381), (1931, 58), (1949, 41), (1949, 42), (1949, 43), (1949, 44), (1931, 63), (1931, 64), (1949, 47), (1787, 210)]
private theorem checkC_123 : checkBlk 1982 wC_123 = true := by decide +kernel
private def wC_124 : List (ℕ × ℕ) := [(1877, 121), (1949, 50), (1997, 3), (1931, 70), (1697, 305), (1997, 6), (1949, 55), (1997, 8), (1931, 75), (1997, 10), (1997, 11), (1877, 132), (1997, 13), (1949, 62), (1931, 81), (1877, 136)]
private theorem checkC_124 : checkBlk 1998 wC_124 = true := by decide +kernel
private def wC_125 : List (ℕ × ℕ) := [(1787, 227), (1949, 66), (1949, 67), (1997, 20), (1949, 69), (1931, 88), (1997, 23), (1997, 24), (1931, 91), (1997, 26), (1877, 147), (1949, 76), (1949, 77), (1997, 30), (1949, 79), (1997, 32)]
private theorem checkC_125 : checkBlk 2014 wC_125 = true := by decide +kernel
private def wC_126 : List (ℕ × ℕ) := [(1787, 243), (1997, 34), (2027, 5), (1949, 84), (1949, 85), (1997, 38), (1949, 87), (1877, 160), (1949, 89), (1997, 42), (2027, 13), (1721, 320), (1949, 93), (2027, 16), (2027, 17), (2027, 18)]
private theorem checkC_126 : checkBlk 2030 wC_126 = true := by decide +kernel
private def wC_127 : List (ℕ × ℕ) := [(1949, 97), (2027, 20), (1949, 99), (1997, 52), (2027, 23), (1931, 120), (1931, 121), (2027, 26), (2027, 27), (1997, 58), (2027, 29), (2027, 30), (1997, 61), (1949, 110), (1949, 111), (1997, 64)]
private theorem checkC_127 : checkBlk 2046 wC_127 = true := by decide +kernel
private def wC_128 : List (ℕ × ℕ) := [(1997, 65), (2027, 36), (1931, 133), (1949, 116), (1949, 117), (1997, 70), (2027, 41), (1997, 72), (1931, 139), (2027, 44), (1997, 75), (1997, 76), (2027, 47), (2027, 48), (1997, 79), (1787, 290)]
private theorem checkC_128 : checkBlk 2062 wC_128 = true := by decide +kernel
private def wC_129 : List (ℕ × ℕ) := [(1997, 81), (2027, 52), (2027, 53), (1949, 132), (1997, 85), (1997, 86), (2081, 3), (2081, 4), (1997, 89), (2027, 60), (2081, 7), (1997, 92), (1877, 213), (2081, 10), (2087, 5), (1949, 144)]
private theorem checkC_129 : checkBlk 2078 wC_129 = true := by decide +kernel
private def wC_130 : List (ℕ × ℕ) := [(1721, 373), (1949, 146), (2087, 9), (2027, 70), (2081, 17), (2081, 18), (2087, 13), (2087, 14), (1949, 153), (2087, 16), (2027, 77), (1997, 108), (2081, 25), (2027, 80), (2087, 21), (1481, 628)]
private theorem checkC_130 : checkBlk 2094 wC_130 = true := by decide +kernel
private def wC_131 : List (ℕ × ℕ) := [(2027, 83), (1997, 114), (2027, 85), (2081, 32), (2027, 87), (2081, 34), (1619, 497), (1997, 120), (2111, 7), (2111, 8), (1949, 171), (2111, 10), (2111, 11), (2087, 36), (2111, 13), (2087, 38)]
private theorem checkC_131 : checkBlk 2110 wC_131 = true := by decide +kernel
private def wC_132 : List (ℕ × ℕ) := [(2027, 99), (2081, 46), (2087, 41), (2087, 42), (2111, 19), (2087, 44), (1877, 255), (2129, 4), (2129, 5), (2129, 6), (2081, 55), (2111, 26), (2129, 9), (1997, 142), (2129, 11), (2087, 54)]
private theorem checkC_132 : checkBlk 2126 wC_132 = true := by decide +kernel
private def wC_133 : List (ℕ × ℕ) := [(2111, 31), (2111, 32), (2087, 57), (2111, 34), (2141, 5), (2081, 66), (2111, 37), (2141, 8), (2129, 21), (2087, 64), (2129, 23), (2141, 12), (1997, 157), (1997, 158), (2111, 45), (2129, 28)]
private theorem checkC_133 : checkBlk 2142 wC_133 = true := by decide +kernel
private def wC_134 : List (ℕ × ℕ) := [(2129, 29), (2141, 18), (2111, 49), (2141, 20), (2129, 33), (2141, 22), (2087, 77), (2129, 36), (2141, 25), (2141, 26), (2129, 39), (2111, 58), (2141, 29), (2129, 42), (2141, 31), (2141, 32)]
private theorem checkC_134 : checkBlk 2158 wC_134 = true := by decide +kernel
private def wC_135 : List (ℕ × ℕ) := [(1997, 177), (2141, 34), (2129, 47), (2141, 36), (2129, 49), (2027, 152), (2141, 39), (2087, 94), (2129, 53), (2129, 54), (2141, 43), (2129, 56), (2141, 45), (2141, 46), (1949, 239), (2129, 60)]
private theorem checkC_135 : checkBlk 2174 wC_135 = true := by decide +kernel
private def wC_136 : List (ℕ × ℕ) := [(1997, 193), (2141, 50), (2129, 63), (2141, 52), (2141, 53), (2141, 54), (2141, 55), (2129, 68), (2141, 57), (2081, 118), (1949, 251), (2141, 60), (2111, 91), (2129, 74), (2087, 117), (2027, 178)]
private theorem checkC_136 : checkBlk 2190 wC_136 = true := by decide +kernel
private def wC_137 : List (ℕ × ℕ) := [(2087, 119), (2141, 66), (2141, 67), (2129, 80), (2129, 81), (2129, 82), (2111, 101), (2087, 126), (2087, 127), (1997, 218), (2141, 75), (2111, 106), (2141, 77), (2141, 78), (2141, 79), (2141, 80)]
private theorem checkC_137 : checkBlk 2206 wC_137 = true := by decide +kernel
private def wC_138 : List (ℕ × ℕ) := [(2129, 93), (2129, 94), (2111, 113), (2129, 96), (1877, 349), (2111, 116), (2141, 87), (2129, 100), (2129, 101), (2129, 102), (2141, 91), (2141, 92), (2111, 123), (2141, 94), (2111, 125), (2027, 210)]
private theorem checkC_138 : checkBlk 2222 wC_138 = true := by decide +kernel
private def wC_139 : List (ℕ × ℕ) := [(2129, 109), (2141, 98), (2237, 3), (2141, 100), (2141, 101), (2237, 6), (2081, 163), (2141, 104), (2141, 105), (2237, 10), (2237, 11), (2129, 120), (2141, 109), (2237, 14), (2141, 111), (2027, 226)]
private theorem checkC_139 : checkBlk 2238 wC_139 = true := by decide +kernel
private def wC_140 : List (ℕ × ℕ) := [(2237, 17), (2111, 144), (2081, 175), (2237, 20), (2237, 21), (2141, 118), (2111, 149), (2141, 120), (2141, 121), (2237, 26), (2237, 27), (2111, 154), (2237, 29), (2237, 30), (2141, 127), (2141, 128)]
private theorem checkC_140 : checkBlk 2254 wC_140 = true := by decide +kernel
private def wC_141 : List (ℕ × ℕ) := [(2267, 3), (2237, 34), (2129, 143), (2267, 6), (2111, 163), (2267, 8), (2141, 135), (2267, 10), (2237, 41), (2111, 168), (2267, 13), (2267, 14), (2141, 141), (2237, 46), (2129, 155), (2141, 144)]
private theorem checkC_141 : checkBlk 2270 wC_141 = true := by decide +kernel
private def wC_142 : List (ℕ × ℕ) := [(2141, 145), (2267, 20), (2267, 21), (2267, 22), (2267, 23), (2267, 24), (2141, 151), (2141, 152), (2267, 27), (2111, 184), (2267, 29), (2267, 30), (2237, 61), (2267, 32), (2141, 159), (2237, 64)]
private theorem checkC_142 : checkBlk 2286 wC_142 = true := by decide +kernel
private def wC_143 : List (ℕ × ℕ) := [(2267, 35), (2129, 174), (2141, 163), (2087, 218), (2141, 165), (2267, 40), (2267, 41), (1949, 360), (2267, 43), (2129, 182), (2237, 75), (2267, 46), (1787, 527), (2111, 204), (2141, 175), (2237, 80)]
private theorem checkC_143 : checkBlk 2302 wC_143 = true := by decide +kernel
private def wC_144 : List (ℕ × ℕ) := [(2309, 9), (2309, 10), (2309, 11), (2309, 12), (2309, 13), (2267, 56), (2309, 15), (2267, 58), (2237, 89), (2309, 18), (2309, 19), (2309, 20), (2309, 21), (2309, 22), (2309, 23), (2309, 24)]
private theorem checkC_144 : checkBlk 2318 wC_144 = true := by decide +kernel
private def wC_145 : List (ℕ × ℕ) := [(2141, 193), (2309, 26), (2141, 195), (2309, 28), (2267, 71), (2309, 30), (2309, 31), (2309, 32), (2309, 33), (2339, 4), (2339, 5), (2141, 204), (2339, 7), (2309, 38), (2309, 39), (2267, 82)]
private theorem checkC_145 : checkBlk 2334 wC_145 = true := by decide +kernel
private def wC_146 : List (ℕ × ℕ) := [(2339, 11), (2339, 12), (2339, 13), (2339, 14), (2129, 225), (2339, 16), (2339, 17), (2267, 90), (2141, 217), (2339, 20), (2309, 51), (2309, 52), (2339, 23), (2237, 126), (2339, 25), (2339, 26)]
private theorem checkC_146 : checkBlk 2350 wC_146 = true := by decide +kernel
private def wC_147 : List (ℕ × ℕ) := [(2309, 57), (2339, 28), (2111, 257), (2309, 60), (2339, 31), (2267, 104), (2339, 33), (2309, 64), (2237, 137), (2267, 108), (2129, 247), (2339, 38), (2309, 69), (2309, 70), (2309, 71), (2339, 42)]
private theorem checkC_147 : checkBlk 2366 wC_147 = true := by decide +kernel
private def wC_148 : List (ℕ × ℕ) := [(2339, 43), (2309, 74), (2309, 75), (2381, 4), (2381, 5), (2309, 78), (2381, 7), (2309, 80), (2309, 81), (2381, 10), (2309, 83), (2339, 54), (2381, 13), (2309, 86), (2339, 57), (2309, 88)]
private theorem checkC_148 : checkBlk 2382 wC_148 = true := by decide +kernel
private def wC_149 : List (ℕ × ℕ) := [(2381, 17), (2339, 60), (2309, 91), (2339, 62), (2339, 63), (2309, 94), (2267, 137), (2339, 66), (2339, 67), (2339, 68), (2339, 69), (2339, 70), (2339, 71), (2339, 72), (2339, 73), (2339, 74)]
private theorem checkC_149 : checkBlk 2398 wC_149 = true := by decide +kernel
private def wC_150 : List (ℕ × ℕ) := [(2339, 75), (2381, 34), (2381, 35), (2309, 108), (2381, 37), (2339, 80), (2381, 39), (1997, 424), (2309, 113), (2237, 186), (2267, 157), (2237, 188), (2381, 45), (2339, 88), (2381, 47), (2339, 90)]
private theorem checkC_150 : checkBlk 2414 wC_150 = true := by decide +kernel
private def wC_151 : List (ℕ × ℕ) := [(2381, 49), (2339, 92), (2129, 303), (2381, 52), (2309, 125), (2381, 54), (2309, 127), (2339, 98), (2309, 129), (2237, 202), (2381, 59), (2381, 60), (2339, 103), (2339, 104), (2381, 63), (2381, 64)]
private theorem checkC_151 : checkBlk 2430 wC_151 = true := by decide +kernel
private def wC_152 : List (ℕ × ℕ) := [(2339, 107), (2381, 66), (2381, 67), (2381, 68), (2381, 69), (2381, 70), (2339, 113), (2381, 72), (2381, 73), (2267, 188), (2309, 147), (2309, 148), (2309, 149), (2339, 120), (2339, 121), (2381, 80)]
private theorem checkC_152 : checkBlk 2446 wC_152 = true := by decide +kernel
private def wC_153 : List (ℕ × ℕ) := [(2381, 81), (2381, 82), (2309, 155), (2339, 126), (2339, 127), (2267, 200), (2339, 129), (2309, 160), (2381, 89), (2339, 132), (2267, 205), (2381, 92), (2267, 207), (2339, 136), (2309, 167), (2309, 168)]
private theorem checkC_153 : checkBlk 2462 wC_153 = true := by decide +kernel
private def wC_154 : List (ℕ × ℕ) := [(2339, 139), (2381, 98), (2309, 171), (2309, 172), (2339, 143), (2381, 102), (2339, 145), (2309, 176), (2381, 105), (2309, 178), (2381, 107), (2339, 150), (2339, 151), (2339, 152), (2237, 255), (2309, 184)]
private theorem checkC_154 : checkBlk 2478 wC_154 = true := by decide +kernel
private def wC_155 : List (ℕ × ℕ) := [(2381, 113), (2381, 114), (2339, 157), (2381, 116), (2129, 369), (2309, 190), (2309, 191), (2381, 120), (2339, 163), (2309, 194), (2237, 267), (2339, 166), (2339, 167), (2381, 126), (2309, 199), (2309, 200)]
private theorem checkC_155 : checkBlk 2494 wC_155 = true := by decide +kernel
private def wC_156 : List (ℕ × ℕ) := [(2381, 129), (2339, 172), (2381, 131), (2339, 174), (2141, 373), (2339, 176), (2339, 177), (2309, 208), (2141, 377), (2381, 138), (2309, 211), (2381, 140), (2339, 183), (2381, 142), (2267, 257), (2381, 144)]
private theorem checkC_156 : checkBlk 2510 wC_156 = true := by decide +kernel
private def wC_157 : List (ℕ × ℕ) := [(2339, 187), (2381, 146), (2339, 189), (2339, 190), (2309, 221), (2309, 222), (2381, 151), (2309, 224), (2339, 195), (2339, 196), (2339, 197), (2267, 270), (2381, 157), (2309, 230), (2381, 159), (2381, 160)]
private theorem checkC_157 : checkBlk 2526 wC_157 = true := by decide +kernel
private def wC_158 : List (ℕ × ℕ) := [(2381, 161), (2267, 276), (2309, 235), (2339, 206), (2381, 165), (2339, 208), (2381, 167), (2339, 210), (2381, 169), (2267, 284), (2339, 213), (2549, 4), (2381, 173), (2237, 318), (2309, 247), (2339, 218)]
private theorem checkC_158 : checkBlk 2542 wC_158 = true := by decide +kernel
private def wC_159 : List (ℕ × ℕ) := [(2381, 177), (2549, 10), (2309, 251), (2339, 222), (2549, 13), (2549, 14), (2339, 225), (2339, 226), (2549, 17), (2381, 186), (2549, 19), (2549, 20), (2381, 189), (2381, 190), (2549, 23), (2339, 234)]
private theorem checkC_159 : checkBlk 2558 wC_159 = true := by decide +kernel
private def wC_160 : List (ℕ × ℕ) := [(2549, 25), (2267, 308), (2309, 267), (2549, 28), (2549, 29), (2549, 30), (2549, 31), (2309, 272), (2549, 33), (2549, 34), (2549, 35), (2381, 204), (2549, 37), (2549, 38), (2339, 249), (2339, 250)]
private theorem checkC_160 : checkBlk 2574 wC_160 = true := by decide +kernel
private def wC_161 : List (ℕ × ℕ) := [(2549, 41), (2549, 42), (2549, 43), (2141, 452), (2309, 285), (2549, 46), (2381, 215), (2339, 258), (2591, 7), (2237, 362), (2339, 261), (2591, 10), (2549, 53), (2549, 54), (2591, 13), (2309, 296)]
private theorem checkC_161 : checkBlk 2590 wC_161 = true := by decide +kernel
private def wC_162 : List (ℕ × ℕ) := [(2549, 57), (2309, 298), (2309, 299), (2381, 228), (2591, 19), (2591, 20), (2549, 63), (2591, 22), (2381, 233), (2381, 234), (2591, 25), (2591, 26), (2549, 69), (2591, 28), (2549, 71), (2549, 72)]
private theorem checkC_162 : checkBlk 2606 wC_162 = true := by decide +kernel
private def wC_163 : List (ℕ × ℕ) := [(2591, 31), (2339, 284), (2591, 33), (2591, 34), (2591, 35), (2339, 288), (2591, 37), (2339, 290), (2549, 81), (2549, 82), (2339, 293), (2339, 294), (2381, 253), (2339, 296), (2591, 45), (2591, 46)]
private theorem checkC_163 : checkBlk 2622 wC_163 = true := by decide +kernel
private def wC_164 : List (ℕ × ℕ) := [(2591, 47), (2339, 300), (2591, 49), (2339, 302), (2549, 93), (2549, 94), (2591, 53), (2591, 54), (2381, 265), (2309, 338), (2591, 57), (2309, 340), (2309, 341), (2339, 312), (2339, 313), (2549, 104)]
private theorem checkC_164 : checkBlk 2638 wC_164 = true := by decide +kernel
private def wC_165 : List (ℕ × ℕ) := [(2549, 105), (2591, 64), (2549, 107), (2591, 66), (2267, 391), (2141, 518), (2657, 3), (2549, 112), (2549, 113), (2657, 6), (2549, 115), (2657, 8), (2591, 75), (2657, 10), (2657, 11), (2549, 120)]
private theorem checkC_165 : checkBlk 2654 wC_165 = true := by decide +kernel
private def wC_166 : List (ℕ × ℕ) := [(2657, 13), (2591, 80), (2591, 81), (2657, 16), (2591, 83), (2657, 18), (2549, 127), (2657, 20), (2657, 21), (2591, 88), (2657, 23), (2339, 342), (2549, 133), (2549, 134), (2591, 93), (2591, 94)]
private theorem checkC_166 : checkBlk 2670 wC_166 = true := by decide +kernel
private def wC_167 : List (ℕ × ℕ) := [(2657, 29), (2309, 378), (2549, 139), (2657, 32), (2687, 3), (2657, 34), (2687, 5), (2381, 312), (2381, 313), (2687, 8), (2687, 9), (2591, 106), (2687, 11), (2549, 150), (2687, 13), (2687, 14)]
private theorem checkC_167 : checkBlk 2686 wC_167 = true := by decide +kernel
private def wC_168 : List (ℕ × ℕ) := [(2549, 153), (2687, 16), (2591, 113), (2687, 18), (2549, 157), (2657, 50), (2381, 327), (2687, 22), (2309, 401), (2687, 24), (2591, 121), (2687, 26), (2687, 27), (2711, 4), (2687, 29), (2687, 30)]
private theorem checkC_168 : checkBlk 2702 wC_168 = true := by decide +kernel
private def wC_169 : List (ℕ × ℕ) := [(2711, 7), (2711, 8), (2591, 129), (2711, 10), (2687, 35), (2711, 12), (2711, 13), (2687, 38), (2339, 387), (2687, 40), (2657, 71), (2381, 348), (2687, 43), (2309, 422), (2657, 75), (2711, 22)]
private theorem checkC_169 : checkBlk 2718 wC_169 = true := by decide +kernel
private def wC_170 : List (ℕ × ℕ) := [(2729, 5), (2711, 24), (2339, 397), (2729, 8), (2729, 9), (2711, 28), (2657, 83), (2729, 12), (2591, 151), (2711, 32), (2729, 15), (2711, 34), (2729, 17), (2729, 18), (2729, 19), (2729, 20)]
private theorem checkC_170 : checkBlk 2734 wC_170 = true := by decide +kernel
private def wC_171 : List (ℕ × ℕ) := [(2729, 21), (2687, 64), (2687, 65), (2729, 24), (2711, 43), (2381, 374), (2729, 27), (2729, 28), (2687, 71), (2729, 30), (2729, 31), (2729, 32), (2687, 75), (2591, 172), (2729, 35), (2711, 54)]
private theorem checkC_171 : checkBlk 2750 wC_171 = true := by decide +kernel
private def wC_172 : List (ℕ × ℕ) := [(2729, 37), (2657, 110), (2729, 39), (2729, 40), (2729, 41), (2687, 84), (2267, 505), (2657, 116), (2729, 45), (2711, 64), (2027, 749), (2729, 48), (2729, 49), (2711, 68), (2729, 51), (2729, 52)]
private theorem checkC_172 : checkBlk 2766 wC_172 = true := by decide +kernel
private def wC_173 : List (ℕ × ℕ) := [(2729, 53), (2687, 96), (2711, 73), (2687, 98), (2729, 57), (2729, 58), (2591, 197), (2729, 60), (2687, 103), (2729, 62), (2729, 63), (2789, 4), (2789, 5), (2789, 6), (2729, 67), (2729, 68)]
private theorem checkC_173 : checkBlk 2782 wC_173 = true := by decide +kernel
private def wC_174 : List (ℕ × ℕ) := [(2657, 141), (2789, 10), (2729, 71), (2729, 72), (2687, 115), (2789, 14), (2789, 15), (2789, 16), (2729, 77), (2789, 18), (2801, 7), (2789, 20), (2657, 153), (2711, 100), (2801, 11), (2789, 24)]
private theorem checkC_174 : checkBlk 2798 wC_174 = true := by decide +kernel
private def wC_175 : List (ℕ × ℕ) := [(2801, 13), (2687, 128), (2591, 225), (2789, 28), (2801, 17), (2789, 30), (2789, 31), (2729, 92), (2789, 33), (2729, 94), (2789, 35), (2711, 114), (2711, 115), (2801, 26), (2789, 39), (2801, 28)]
private theorem checkC_175 : checkBlk 2814 wC_175 = true := by decide +kernel
private def wC_176 : List (ℕ × ℕ) := [(2789, 41), (2789, 42), (2711, 121), (2729, 104), (2801, 33), (2729, 106), (2789, 47), (2801, 36), (2729, 109), (2789, 50), (2801, 39), (2729, 112), (2729, 113), (2789, 54), (2729, 115), (2729, 116)]
private theorem checkC_176 : checkBlk 2830 wC_176 = true := by decide +kernel
private def wC_177 : List (ℕ × ℕ) := [(2801, 45), (2801, 46), (2789, 59), (2729, 120), (2729, 121), (2789, 62), (2729, 123), (2801, 52), (2591, 263), (2711, 144), (2789, 67), (2729, 128), (2789, 69), (2729, 130), (2801, 59), (2801, 60)]
private theorem checkC_177 : checkBlk 2846 wC_177 = true := by decide +kernel
private def wC_178 : List (ℕ × ℕ) := [(2687, 175), (2789, 74), (2801, 63), (2729, 136), (2657, 209), (2801, 66), (2789, 79), (2729, 140), (2789, 81), (2339, 532), (2789, 83), (2729, 144), (2801, 73), (2657, 218), (2801, 75), (2591, 286)]
private theorem checkC_178 : checkBlk 2862 wC_178 = true := by decide +kernel
private def wC_179 : List (ℕ × ℕ) := [(2801, 77), (2789, 90), (2801, 79), (2591, 290), (2801, 81), (2729, 154), (2729, 155), (2591, 294), (2789, 97), (2729, 158), (2801, 87), (2801, 88), (2729, 161), (2789, 102), (2729, 163), (2789, 104)]
private theorem checkC_179 : checkBlk 2878 wC_179 = true := by decide +kernel
private def wC_180 : List (ℕ × ℕ) := [(2789, 105), (2549, 346), (2801, 95), (2729, 168), (2789, 109), (2801, 98), (2657, 243), (2801, 100), (2789, 113), (2801, 102), (2729, 175), (2801, 104), (2801, 105), (2657, 250), (2801, 107), (2789, 120)]
private theorem checkC_180 : checkBlk 2894 wC_180 = true := by decide +kernel
private def wC_181 : List (ℕ × ℕ) := [(2711, 199), (2789, 122), (2789, 123), (2711, 202), (2729, 185), (2789, 126), (2801, 115), (2729, 188), (2789, 129), (2801, 118), (2789, 131), (2801, 120), (2801, 121), (2789, 134), (2729, 195), (2789, 136)]
private theorem checkC_181 : checkBlk 2910 wC_181 = true := by decide +kernel
private def wC_182 : List (ℕ × ℕ) := [(2729, 197), (2729, 198), (2801, 127), (2711, 218), (2801, 129), (2309, 622), (2801, 131), (2789, 144), (2729, 205), (2801, 134), (2789, 147), (2801, 136), (2729, 209), (2729, 210), (2729, 211), (2789, 152)]
private theorem checkC_182 : checkBlk 2926 wC_182 = true := by decide +kernel
private def wC_183 : List (ℕ × ℕ) := [(2801, 141), (2801, 142), (2789, 155), (2789, 156), (2801, 145), (2789, 158), (2789, 159), (2801, 148), (2729, 221), (2729, 222), (2729, 223), (2789, 164), (2789, 165), (2729, 226), (2801, 155), (2711, 246)]
private theorem checkC_183 : checkBlk 2942 wC_183 = true := by decide +kernel
private def wC_184 : List (ℕ × ℕ) := [(2729, 229), (2789, 170), (2801, 159), (2687, 274), (2789, 173), (2789, 174), (2801, 163), (2729, 236), (2801, 165), (2789, 178), (2801, 167), (2729, 240), (2789, 181), (2789, 182), (2801, 171), (2801, 172)]
private theorem checkC_184 : checkBlk 2958 wC_184 = true := by decide +kernel
private def wC_185 : List (ℕ × ℕ) := [(2801, 173), (2729, 246), (2789, 187), (2801, 176), (2801, 177), (2969, 10), (2969, 11), (2657, 324), (2969, 13), (2729, 254), (2687, 297), (2969, 16), (2591, 395), (2801, 186), (2969, 19), (2969, 20)]
private theorem checkC_185 : checkBlk 2974 wC_185 = true := by decide +kernel
private def wC_186 : List (ℕ × ℕ) := [(2801, 189), (2969, 22), (2789, 203), (2729, 264), (2969, 25), (2657, 338), (2801, 195), (2789, 208), (2969, 29), (2969, 30), (2801, 199)]
private theorem checkC_186 : checkBlk 2990 wC_186 = true := by decide +kernel

end OEIS_A236831_H1

theorem OMA.solution : OMA.R_oeis_a236831_R1.H1 := by
  intro n hn1 hn2
  by_cases h_0_186 : n ≤ 1517
  · by_cases h_0_93 : n ≤ 765
    · by_cases h_0_46 : n ≤ 397
      · by_cases h_0_23 : n ≤ 205
        · by_cases h_0_11 : n ≤ 109
          · by_cases h_0_5 : n ≤ 61
            · by_cases h_0_2 : n ≤ 45
              · by_cases h_0_1 : n ≤ 29
                · have hlen : n - 14 < OEIS_A236831_H1.wC_0.length := by
                    change n - 14 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 14 _ OEIS_A236831_H1.checkC_0 (n - 14) hlen
                  rw [show 14 + (n - 14) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 30 < OEIS_A236831_H1.wC_1.length := by
                    change n - 30 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 30 _ OEIS_A236831_H1.checkC_1 (n - 30) hlen
                  rw [show 30 + (n - 30) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 46 < OEIS_A236831_H1.wC_2.length := by
                  change n - 46 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 46 _ OEIS_A236831_H1.checkC_2 (n - 46) hlen
                rw [show 46 + (n - 46) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
            · by_cases h_3_5 : n ≤ 93
              · by_cases h_3_4 : n ≤ 77
                · have hlen : n - 62 < OEIS_A236831_H1.wC_3.length := by
                    change n - 62 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 62 _ OEIS_A236831_H1.checkC_3 (n - 62) hlen
                  rw [show 62 + (n - 62) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 78 < OEIS_A236831_H1.wC_4.length := by
                    change n - 78 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 78 _ OEIS_A236831_H1.checkC_4 (n - 78) hlen
                  rw [show 78 + (n - 78) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 94 < OEIS_A236831_H1.wC_5.length := by
                  change n - 94 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 94 _ OEIS_A236831_H1.checkC_5 (n - 94) hlen
                rw [show 94 + (n - 94) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
          · by_cases h_6_11 : n ≤ 157
            · by_cases h_6_8 : n ≤ 141
              · by_cases h_6_7 : n ≤ 125
                · have hlen : n - 110 < OEIS_A236831_H1.wC_6.length := by
                    change n - 110 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 110 _ OEIS_A236831_H1.checkC_6 (n - 110) hlen
                  rw [show 110 + (n - 110) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 126 < OEIS_A236831_H1.wC_7.length := by
                    change n - 126 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 126 _ OEIS_A236831_H1.checkC_7 (n - 126) hlen
                  rw [show 126 + (n - 126) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 142 < OEIS_A236831_H1.wC_8.length := by
                  change n - 142 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 142 _ OEIS_A236831_H1.checkC_8 (n - 142) hlen
                rw [show 142 + (n - 142) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
            · by_cases h_9_11 : n ≤ 189
              · by_cases h_9_10 : n ≤ 173
                · have hlen : n - 158 < OEIS_A236831_H1.wC_9.length := by
                    change n - 158 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 158 _ OEIS_A236831_H1.checkC_9 (n - 158) hlen
                  rw [show 158 + (n - 158) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 174 < OEIS_A236831_H1.wC_10.length := by
                    change n - 174 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 174 _ OEIS_A236831_H1.checkC_10 (n - 174) hlen
                  rw [show 174 + (n - 174) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 190 < OEIS_A236831_H1.wC_11.length := by
                  change n - 190 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 190 _ OEIS_A236831_H1.checkC_11 (n - 190) hlen
                rw [show 190 + (n - 190) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
        · by_cases h_12_23 : n ≤ 301
          · by_cases h_12_17 : n ≤ 253
            · by_cases h_12_14 : n ≤ 237
              · by_cases h_12_13 : n ≤ 221
                · have hlen : n - 206 < OEIS_A236831_H1.wC_12.length := by
                    change n - 206 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 206 _ OEIS_A236831_H1.checkC_12 (n - 206) hlen
                  rw [show 206 + (n - 206) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 222 < OEIS_A236831_H1.wC_13.length := by
                    change n - 222 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 222 _ OEIS_A236831_H1.checkC_13 (n - 222) hlen
                  rw [show 222 + (n - 222) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 238 < OEIS_A236831_H1.wC_14.length := by
                  change n - 238 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 238 _ OEIS_A236831_H1.checkC_14 (n - 238) hlen
                rw [show 238 + (n - 238) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
            · by_cases h_15_17 : n ≤ 285
              · by_cases h_15_16 : n ≤ 269
                · have hlen : n - 254 < OEIS_A236831_H1.wC_15.length := by
                    change n - 254 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 254 _ OEIS_A236831_H1.checkC_15 (n - 254) hlen
                  rw [show 254 + (n - 254) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 270 < OEIS_A236831_H1.wC_16.length := by
                    change n - 270 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 270 _ OEIS_A236831_H1.checkC_16 (n - 270) hlen
                  rw [show 270 + (n - 270) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 286 < OEIS_A236831_H1.wC_17.length := by
                  change n - 286 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 286 _ OEIS_A236831_H1.checkC_17 (n - 286) hlen
                rw [show 286 + (n - 286) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
          · by_cases h_18_23 : n ≤ 349
            · by_cases h_18_20 : n ≤ 333
              · by_cases h_18_19 : n ≤ 317
                · have hlen : n - 302 < OEIS_A236831_H1.wC_18.length := by
                    change n - 302 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 302 _ OEIS_A236831_H1.checkC_18 (n - 302) hlen
                  rw [show 302 + (n - 302) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 318 < OEIS_A236831_H1.wC_19.length := by
                    change n - 318 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 318 _ OEIS_A236831_H1.checkC_19 (n - 318) hlen
                  rw [show 318 + (n - 318) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 334 < OEIS_A236831_H1.wC_20.length := by
                  change n - 334 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 334 _ OEIS_A236831_H1.checkC_20 (n - 334) hlen
                rw [show 334 + (n - 334) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
            · by_cases h_21_23 : n ≤ 381
              · by_cases h_21_22 : n ≤ 365
                · have hlen : n - 350 < OEIS_A236831_H1.wC_21.length := by
                    change n - 350 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 350 _ OEIS_A236831_H1.checkC_21 (n - 350) hlen
                  rw [show 350 + (n - 350) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 366 < OEIS_A236831_H1.wC_22.length := by
                    change n - 366 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 366 _ OEIS_A236831_H1.checkC_22 (n - 366) hlen
                  rw [show 366 + (n - 366) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 382 < OEIS_A236831_H1.wC_23.length := by
                  change n - 382 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 382 _ OEIS_A236831_H1.checkC_23 (n - 382) hlen
                rw [show 382 + (n - 382) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
      · by_cases h_24_46 : n ≤ 589
        · by_cases h_24_35 : n ≤ 493
          · by_cases h_24_29 : n ≤ 445
            · by_cases h_24_26 : n ≤ 429
              · by_cases h_24_25 : n ≤ 413
                · have hlen : n - 398 < OEIS_A236831_H1.wC_24.length := by
                    change n - 398 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 398 _ OEIS_A236831_H1.checkC_24 (n - 398) hlen
                  rw [show 398 + (n - 398) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 414 < OEIS_A236831_H1.wC_25.length := by
                    change n - 414 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 414 _ OEIS_A236831_H1.checkC_25 (n - 414) hlen
                  rw [show 414 + (n - 414) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 430 < OEIS_A236831_H1.wC_26.length := by
                  change n - 430 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 430 _ OEIS_A236831_H1.checkC_26 (n - 430) hlen
                rw [show 430 + (n - 430) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
            · by_cases h_27_29 : n ≤ 477
              · by_cases h_27_28 : n ≤ 461
                · have hlen : n - 446 < OEIS_A236831_H1.wC_27.length := by
                    change n - 446 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 446 _ OEIS_A236831_H1.checkC_27 (n - 446) hlen
                  rw [show 446 + (n - 446) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 462 < OEIS_A236831_H1.wC_28.length := by
                    change n - 462 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 462 _ OEIS_A236831_H1.checkC_28 (n - 462) hlen
                  rw [show 462 + (n - 462) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 478 < OEIS_A236831_H1.wC_29.length := by
                  change n - 478 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 478 _ OEIS_A236831_H1.checkC_29 (n - 478) hlen
                rw [show 478 + (n - 478) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
          · by_cases h_30_35 : n ≤ 541
            · by_cases h_30_32 : n ≤ 525
              · by_cases h_30_31 : n ≤ 509
                · have hlen : n - 494 < OEIS_A236831_H1.wC_30.length := by
                    change n - 494 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 494 _ OEIS_A236831_H1.checkC_30 (n - 494) hlen
                  rw [show 494 + (n - 494) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 510 < OEIS_A236831_H1.wC_31.length := by
                    change n - 510 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 510 _ OEIS_A236831_H1.checkC_31 (n - 510) hlen
                  rw [show 510 + (n - 510) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 526 < OEIS_A236831_H1.wC_32.length := by
                  change n - 526 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 526 _ OEIS_A236831_H1.checkC_32 (n - 526) hlen
                rw [show 526 + (n - 526) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
            · by_cases h_33_35 : n ≤ 573
              · by_cases h_33_34 : n ≤ 557
                · have hlen : n - 542 < OEIS_A236831_H1.wC_33.length := by
                    change n - 542 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 542 _ OEIS_A236831_H1.checkC_33 (n - 542) hlen
                  rw [show 542 + (n - 542) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 558 < OEIS_A236831_H1.wC_34.length := by
                    change n - 558 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 558 _ OEIS_A236831_H1.checkC_34 (n - 558) hlen
                  rw [show 558 + (n - 558) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 574 < OEIS_A236831_H1.wC_35.length := by
                  change n - 574 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 574 _ OEIS_A236831_H1.checkC_35 (n - 574) hlen
                rw [show 574 + (n - 574) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
        · by_cases h_36_46 : n ≤ 685
          · by_cases h_36_41 : n ≤ 637
            · by_cases h_36_38 : n ≤ 621
              · by_cases h_36_37 : n ≤ 605
                · have hlen : n - 590 < OEIS_A236831_H1.wC_36.length := by
                    change n - 590 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 590 _ OEIS_A236831_H1.checkC_36 (n - 590) hlen
                  rw [show 590 + (n - 590) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 606 < OEIS_A236831_H1.wC_37.length := by
                    change n - 606 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 606 _ OEIS_A236831_H1.checkC_37 (n - 606) hlen
                  rw [show 606 + (n - 606) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 622 < OEIS_A236831_H1.wC_38.length := by
                  change n - 622 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 622 _ OEIS_A236831_H1.checkC_38 (n - 622) hlen
                rw [show 622 + (n - 622) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
            · by_cases h_39_41 : n ≤ 669
              · by_cases h_39_40 : n ≤ 653
                · have hlen : n - 638 < OEIS_A236831_H1.wC_39.length := by
                    change n - 638 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 638 _ OEIS_A236831_H1.checkC_39 (n - 638) hlen
                  rw [show 638 + (n - 638) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 654 < OEIS_A236831_H1.wC_40.length := by
                    change n - 654 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 654 _ OEIS_A236831_H1.checkC_40 (n - 654) hlen
                  rw [show 654 + (n - 654) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 670 < OEIS_A236831_H1.wC_41.length := by
                  change n - 670 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 670 _ OEIS_A236831_H1.checkC_41 (n - 670) hlen
                rw [show 670 + (n - 670) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
          · by_cases h_42_46 : n ≤ 733
            · by_cases h_42_44 : n ≤ 717
              · by_cases h_42_43 : n ≤ 701
                · have hlen : n - 686 < OEIS_A236831_H1.wC_42.length := by
                    change n - 686 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 686 _ OEIS_A236831_H1.checkC_42 (n - 686) hlen
                  rw [show 686 + (n - 686) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 702 < OEIS_A236831_H1.wC_43.length := by
                    change n - 702 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 702 _ OEIS_A236831_H1.checkC_43 (n - 702) hlen
                  rw [show 702 + (n - 702) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 718 < OEIS_A236831_H1.wC_44.length := by
                  change n - 718 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 718 _ OEIS_A236831_H1.checkC_44 (n - 718) hlen
                rw [show 718 + (n - 718) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
            · by_cases h_45_46 : n ≤ 749
              · have hlen : n - 734 < OEIS_A236831_H1.wC_45.length := by
                  change n - 734 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 734 _ OEIS_A236831_H1.checkC_45 (n - 734) hlen
                rw [show 734 + (n - 734) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 750 < OEIS_A236831_H1.wC_46.length := by
                  change n - 750 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 750 _ OEIS_A236831_H1.checkC_46 (n - 750) hlen
                rw [show 750 + (n - 750) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
    · by_cases h_47_93 : n ≤ 1149
      · by_cases h_47_70 : n ≤ 957
        · by_cases h_47_58 : n ≤ 861
          · by_cases h_47_52 : n ≤ 813
            · by_cases h_47_49 : n ≤ 797
              · by_cases h_47_48 : n ≤ 781
                · have hlen : n - 766 < OEIS_A236831_H1.wC_47.length := by
                    change n - 766 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 766 _ OEIS_A236831_H1.checkC_47 (n - 766) hlen
                  rw [show 766 + (n - 766) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 782 < OEIS_A236831_H1.wC_48.length := by
                    change n - 782 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 782 _ OEIS_A236831_H1.checkC_48 (n - 782) hlen
                  rw [show 782 + (n - 782) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 798 < OEIS_A236831_H1.wC_49.length := by
                  change n - 798 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 798 _ OEIS_A236831_H1.checkC_49 (n - 798) hlen
                rw [show 798 + (n - 798) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
            · by_cases h_50_52 : n ≤ 845
              · by_cases h_50_51 : n ≤ 829
                · have hlen : n - 814 < OEIS_A236831_H1.wC_50.length := by
                    change n - 814 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 814 _ OEIS_A236831_H1.checkC_50 (n - 814) hlen
                  rw [show 814 + (n - 814) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 830 < OEIS_A236831_H1.wC_51.length := by
                    change n - 830 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 830 _ OEIS_A236831_H1.checkC_51 (n - 830) hlen
                  rw [show 830 + (n - 830) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 846 < OEIS_A236831_H1.wC_52.length := by
                  change n - 846 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 846 _ OEIS_A236831_H1.checkC_52 (n - 846) hlen
                rw [show 846 + (n - 846) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
          · by_cases h_53_58 : n ≤ 909
            · by_cases h_53_55 : n ≤ 893
              · by_cases h_53_54 : n ≤ 877
                · have hlen : n - 862 < OEIS_A236831_H1.wC_53.length := by
                    change n - 862 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 862 _ OEIS_A236831_H1.checkC_53 (n - 862) hlen
                  rw [show 862 + (n - 862) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 878 < OEIS_A236831_H1.wC_54.length := by
                    change n - 878 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 878 _ OEIS_A236831_H1.checkC_54 (n - 878) hlen
                  rw [show 878 + (n - 878) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 894 < OEIS_A236831_H1.wC_55.length := by
                  change n - 894 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 894 _ OEIS_A236831_H1.checkC_55 (n - 894) hlen
                rw [show 894 + (n - 894) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
            · by_cases h_56_58 : n ≤ 941
              · by_cases h_56_57 : n ≤ 925
                · have hlen : n - 910 < OEIS_A236831_H1.wC_56.length := by
                    change n - 910 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 910 _ OEIS_A236831_H1.checkC_56 (n - 910) hlen
                  rw [show 910 + (n - 910) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 926 < OEIS_A236831_H1.wC_57.length := by
                    change n - 926 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 926 _ OEIS_A236831_H1.checkC_57 (n - 926) hlen
                  rw [show 926 + (n - 926) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 942 < OEIS_A236831_H1.wC_58.length := by
                  change n - 942 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 942 _ OEIS_A236831_H1.checkC_58 (n - 942) hlen
                rw [show 942 + (n - 942) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
        · by_cases h_59_70 : n ≤ 1053
          · by_cases h_59_64 : n ≤ 1005
            · by_cases h_59_61 : n ≤ 989
              · by_cases h_59_60 : n ≤ 973
                · have hlen : n - 958 < OEIS_A236831_H1.wC_59.length := by
                    change n - 958 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 958 _ OEIS_A236831_H1.checkC_59 (n - 958) hlen
                  rw [show 958 + (n - 958) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 974 < OEIS_A236831_H1.wC_60.length := by
                    change n - 974 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 974 _ OEIS_A236831_H1.checkC_60 (n - 974) hlen
                  rw [show 974 + (n - 974) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 990 < OEIS_A236831_H1.wC_61.length := by
                  change n - 990 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 990 _ OEIS_A236831_H1.checkC_61 (n - 990) hlen
                rw [show 990 + (n - 990) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
            · by_cases h_62_64 : n ≤ 1037
              · by_cases h_62_63 : n ≤ 1021
                · have hlen : n - 1006 < OEIS_A236831_H1.wC_62.length := by
                    change n - 1006 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1006 _ OEIS_A236831_H1.checkC_62 (n - 1006) hlen
                  rw [show 1006 + (n - 1006) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 1022 < OEIS_A236831_H1.wC_63.length := by
                    change n - 1022 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1022 _ OEIS_A236831_H1.checkC_63 (n - 1022) hlen
                  rw [show 1022 + (n - 1022) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 1038 < OEIS_A236831_H1.wC_64.length := by
                  change n - 1038 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 1038 _ OEIS_A236831_H1.checkC_64 (n - 1038) hlen
                rw [show 1038 + (n - 1038) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
          · by_cases h_65_70 : n ≤ 1101
            · by_cases h_65_67 : n ≤ 1085
              · by_cases h_65_66 : n ≤ 1069
                · have hlen : n - 1054 < OEIS_A236831_H1.wC_65.length := by
                    change n - 1054 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1054 _ OEIS_A236831_H1.checkC_65 (n - 1054) hlen
                  rw [show 1054 + (n - 1054) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 1070 < OEIS_A236831_H1.wC_66.length := by
                    change n - 1070 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1070 _ OEIS_A236831_H1.checkC_66 (n - 1070) hlen
                  rw [show 1070 + (n - 1070) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 1086 < OEIS_A236831_H1.wC_67.length := by
                  change n - 1086 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 1086 _ OEIS_A236831_H1.checkC_67 (n - 1086) hlen
                rw [show 1086 + (n - 1086) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
            · by_cases h_68_70 : n ≤ 1133
              · by_cases h_68_69 : n ≤ 1117
                · have hlen : n - 1102 < OEIS_A236831_H1.wC_68.length := by
                    change n - 1102 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1102 _ OEIS_A236831_H1.checkC_68 (n - 1102) hlen
                  rw [show 1102 + (n - 1102) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 1118 < OEIS_A236831_H1.wC_69.length := by
                    change n - 1118 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1118 _ OEIS_A236831_H1.checkC_69 (n - 1118) hlen
                  rw [show 1118 + (n - 1118) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 1134 < OEIS_A236831_H1.wC_70.length := by
                  change n - 1134 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 1134 _ OEIS_A236831_H1.checkC_70 (n - 1134) hlen
                rw [show 1134 + (n - 1134) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
      · by_cases h_71_93 : n ≤ 1341
        · by_cases h_71_82 : n ≤ 1245
          · by_cases h_71_76 : n ≤ 1197
            · by_cases h_71_73 : n ≤ 1181
              · by_cases h_71_72 : n ≤ 1165
                · have hlen : n - 1150 < OEIS_A236831_H1.wC_71.length := by
                    change n - 1150 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1150 _ OEIS_A236831_H1.checkC_71 (n - 1150) hlen
                  rw [show 1150 + (n - 1150) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 1166 < OEIS_A236831_H1.wC_72.length := by
                    change n - 1166 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1166 _ OEIS_A236831_H1.checkC_72 (n - 1166) hlen
                  rw [show 1166 + (n - 1166) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 1182 < OEIS_A236831_H1.wC_73.length := by
                  change n - 1182 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 1182 _ OEIS_A236831_H1.checkC_73 (n - 1182) hlen
                rw [show 1182 + (n - 1182) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
            · by_cases h_74_76 : n ≤ 1229
              · by_cases h_74_75 : n ≤ 1213
                · have hlen : n - 1198 < OEIS_A236831_H1.wC_74.length := by
                    change n - 1198 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1198 _ OEIS_A236831_H1.checkC_74 (n - 1198) hlen
                  rw [show 1198 + (n - 1198) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 1214 < OEIS_A236831_H1.wC_75.length := by
                    change n - 1214 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1214 _ OEIS_A236831_H1.checkC_75 (n - 1214) hlen
                  rw [show 1214 + (n - 1214) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 1230 < OEIS_A236831_H1.wC_76.length := by
                  change n - 1230 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 1230 _ OEIS_A236831_H1.checkC_76 (n - 1230) hlen
                rw [show 1230 + (n - 1230) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
          · by_cases h_77_82 : n ≤ 1293
            · by_cases h_77_79 : n ≤ 1277
              · by_cases h_77_78 : n ≤ 1261
                · have hlen : n - 1246 < OEIS_A236831_H1.wC_77.length := by
                    change n - 1246 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1246 _ OEIS_A236831_H1.checkC_77 (n - 1246) hlen
                  rw [show 1246 + (n - 1246) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 1262 < OEIS_A236831_H1.wC_78.length := by
                    change n - 1262 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1262 _ OEIS_A236831_H1.checkC_78 (n - 1262) hlen
                  rw [show 1262 + (n - 1262) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 1278 < OEIS_A236831_H1.wC_79.length := by
                  change n - 1278 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 1278 _ OEIS_A236831_H1.checkC_79 (n - 1278) hlen
                rw [show 1278 + (n - 1278) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
            · by_cases h_80_82 : n ≤ 1325
              · by_cases h_80_81 : n ≤ 1309
                · have hlen : n - 1294 < OEIS_A236831_H1.wC_80.length := by
                    change n - 1294 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1294 _ OEIS_A236831_H1.checkC_80 (n - 1294) hlen
                  rw [show 1294 + (n - 1294) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 1310 < OEIS_A236831_H1.wC_81.length := by
                    change n - 1310 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1310 _ OEIS_A236831_H1.checkC_81 (n - 1310) hlen
                  rw [show 1310 + (n - 1310) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 1326 < OEIS_A236831_H1.wC_82.length := by
                  change n - 1326 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 1326 _ OEIS_A236831_H1.checkC_82 (n - 1326) hlen
                rw [show 1326 + (n - 1326) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
        · by_cases h_83_93 : n ≤ 1437
          · by_cases h_83_88 : n ≤ 1389
            · by_cases h_83_85 : n ≤ 1373
              · by_cases h_83_84 : n ≤ 1357
                · have hlen : n - 1342 < OEIS_A236831_H1.wC_83.length := by
                    change n - 1342 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1342 _ OEIS_A236831_H1.checkC_83 (n - 1342) hlen
                  rw [show 1342 + (n - 1342) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 1358 < OEIS_A236831_H1.wC_84.length := by
                    change n - 1358 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1358 _ OEIS_A236831_H1.checkC_84 (n - 1358) hlen
                  rw [show 1358 + (n - 1358) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 1374 < OEIS_A236831_H1.wC_85.length := by
                  change n - 1374 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 1374 _ OEIS_A236831_H1.checkC_85 (n - 1374) hlen
                rw [show 1374 + (n - 1374) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
            · by_cases h_86_88 : n ≤ 1421
              · by_cases h_86_87 : n ≤ 1405
                · have hlen : n - 1390 < OEIS_A236831_H1.wC_86.length := by
                    change n - 1390 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1390 _ OEIS_A236831_H1.checkC_86 (n - 1390) hlen
                  rw [show 1390 + (n - 1390) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 1406 < OEIS_A236831_H1.wC_87.length := by
                    change n - 1406 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1406 _ OEIS_A236831_H1.checkC_87 (n - 1406) hlen
                  rw [show 1406 + (n - 1406) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 1422 < OEIS_A236831_H1.wC_88.length := by
                  change n - 1422 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 1422 _ OEIS_A236831_H1.checkC_88 (n - 1422) hlen
                rw [show 1422 + (n - 1422) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
          · by_cases h_89_93 : n ≤ 1485
            · by_cases h_89_91 : n ≤ 1469
              · by_cases h_89_90 : n ≤ 1453
                · have hlen : n - 1438 < OEIS_A236831_H1.wC_89.length := by
                    change n - 1438 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1438 _ OEIS_A236831_H1.checkC_89 (n - 1438) hlen
                  rw [show 1438 + (n - 1438) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 1454 < OEIS_A236831_H1.wC_90.length := by
                    change n - 1454 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1454 _ OEIS_A236831_H1.checkC_90 (n - 1454) hlen
                  rw [show 1454 + (n - 1454) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 1470 < OEIS_A236831_H1.wC_91.length := by
                  change n - 1470 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 1470 _ OEIS_A236831_H1.checkC_91 (n - 1470) hlen
                rw [show 1470 + (n - 1470) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
            · by_cases h_92_93 : n ≤ 1501
              · have hlen : n - 1486 < OEIS_A236831_H1.wC_92.length := by
                  change n - 1486 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 1486 _ OEIS_A236831_H1.checkC_92 (n - 1486) hlen
                rw [show 1486 + (n - 1486) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 1502 < OEIS_A236831_H1.wC_93.length := by
                  change n - 1502 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 1502 _ OEIS_A236831_H1.checkC_93 (n - 1502) hlen
                rw [show 1502 + (n - 1502) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
  · by_cases h_94_186 : n ≤ 2269
    · by_cases h_94_140 : n ≤ 1901
      · by_cases h_94_117 : n ≤ 1709
        · by_cases h_94_105 : n ≤ 1613
          · by_cases h_94_99 : n ≤ 1565
            · by_cases h_94_96 : n ≤ 1549
              · by_cases h_94_95 : n ≤ 1533
                · have hlen : n - 1518 < OEIS_A236831_H1.wC_94.length := by
                    change n - 1518 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1518 _ OEIS_A236831_H1.checkC_94 (n - 1518) hlen
                  rw [show 1518 + (n - 1518) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 1534 < OEIS_A236831_H1.wC_95.length := by
                    change n - 1534 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1534 _ OEIS_A236831_H1.checkC_95 (n - 1534) hlen
                  rw [show 1534 + (n - 1534) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 1550 < OEIS_A236831_H1.wC_96.length := by
                  change n - 1550 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 1550 _ OEIS_A236831_H1.checkC_96 (n - 1550) hlen
                rw [show 1550 + (n - 1550) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
            · by_cases h_97_99 : n ≤ 1597
              · by_cases h_97_98 : n ≤ 1581
                · have hlen : n - 1566 < OEIS_A236831_H1.wC_97.length := by
                    change n - 1566 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1566 _ OEIS_A236831_H1.checkC_97 (n - 1566) hlen
                  rw [show 1566 + (n - 1566) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 1582 < OEIS_A236831_H1.wC_98.length := by
                    change n - 1582 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1582 _ OEIS_A236831_H1.checkC_98 (n - 1582) hlen
                  rw [show 1582 + (n - 1582) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 1598 < OEIS_A236831_H1.wC_99.length := by
                  change n - 1598 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 1598 _ OEIS_A236831_H1.checkC_99 (n - 1598) hlen
                rw [show 1598 + (n - 1598) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
          · by_cases h_100_105 : n ≤ 1661
            · by_cases h_100_102 : n ≤ 1645
              · by_cases h_100_101 : n ≤ 1629
                · have hlen : n - 1614 < OEIS_A236831_H1.wC_100.length := by
                    change n - 1614 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1614 _ OEIS_A236831_H1.checkC_100 (n - 1614) hlen
                  rw [show 1614 + (n - 1614) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 1630 < OEIS_A236831_H1.wC_101.length := by
                    change n - 1630 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1630 _ OEIS_A236831_H1.checkC_101 (n - 1630) hlen
                  rw [show 1630 + (n - 1630) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 1646 < OEIS_A236831_H1.wC_102.length := by
                  change n - 1646 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 1646 _ OEIS_A236831_H1.checkC_102 (n - 1646) hlen
                rw [show 1646 + (n - 1646) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
            · by_cases h_103_105 : n ≤ 1693
              · by_cases h_103_104 : n ≤ 1677
                · have hlen : n - 1662 < OEIS_A236831_H1.wC_103.length := by
                    change n - 1662 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1662 _ OEIS_A236831_H1.checkC_103 (n - 1662) hlen
                  rw [show 1662 + (n - 1662) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 1678 < OEIS_A236831_H1.wC_104.length := by
                    change n - 1678 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1678 _ OEIS_A236831_H1.checkC_104 (n - 1678) hlen
                  rw [show 1678 + (n - 1678) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 1694 < OEIS_A236831_H1.wC_105.length := by
                  change n - 1694 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 1694 _ OEIS_A236831_H1.checkC_105 (n - 1694) hlen
                rw [show 1694 + (n - 1694) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
        · by_cases h_106_117 : n ≤ 1805
          · by_cases h_106_111 : n ≤ 1757
            · by_cases h_106_108 : n ≤ 1741
              · by_cases h_106_107 : n ≤ 1725
                · have hlen : n - 1710 < OEIS_A236831_H1.wC_106.length := by
                    change n - 1710 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1710 _ OEIS_A236831_H1.checkC_106 (n - 1710) hlen
                  rw [show 1710 + (n - 1710) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 1726 < OEIS_A236831_H1.wC_107.length := by
                    change n - 1726 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1726 _ OEIS_A236831_H1.checkC_107 (n - 1726) hlen
                  rw [show 1726 + (n - 1726) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 1742 < OEIS_A236831_H1.wC_108.length := by
                  change n - 1742 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 1742 _ OEIS_A236831_H1.checkC_108 (n - 1742) hlen
                rw [show 1742 + (n - 1742) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
            · by_cases h_109_111 : n ≤ 1789
              · by_cases h_109_110 : n ≤ 1773
                · have hlen : n - 1758 < OEIS_A236831_H1.wC_109.length := by
                    change n - 1758 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1758 _ OEIS_A236831_H1.checkC_109 (n - 1758) hlen
                  rw [show 1758 + (n - 1758) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 1774 < OEIS_A236831_H1.wC_110.length := by
                    change n - 1774 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1774 _ OEIS_A236831_H1.checkC_110 (n - 1774) hlen
                  rw [show 1774 + (n - 1774) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 1790 < OEIS_A236831_H1.wC_111.length := by
                  change n - 1790 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 1790 _ OEIS_A236831_H1.checkC_111 (n - 1790) hlen
                rw [show 1790 + (n - 1790) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
          · by_cases h_112_117 : n ≤ 1853
            · by_cases h_112_114 : n ≤ 1837
              · by_cases h_112_113 : n ≤ 1821
                · have hlen : n - 1806 < OEIS_A236831_H1.wC_112.length := by
                    change n - 1806 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1806 _ OEIS_A236831_H1.checkC_112 (n - 1806) hlen
                  rw [show 1806 + (n - 1806) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 1822 < OEIS_A236831_H1.wC_113.length := by
                    change n - 1822 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1822 _ OEIS_A236831_H1.checkC_113 (n - 1822) hlen
                  rw [show 1822 + (n - 1822) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 1838 < OEIS_A236831_H1.wC_114.length := by
                  change n - 1838 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 1838 _ OEIS_A236831_H1.checkC_114 (n - 1838) hlen
                rw [show 1838 + (n - 1838) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
            · by_cases h_115_117 : n ≤ 1885
              · by_cases h_115_116 : n ≤ 1869
                · have hlen : n - 1854 < OEIS_A236831_H1.wC_115.length := by
                    change n - 1854 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1854 _ OEIS_A236831_H1.checkC_115 (n - 1854) hlen
                  rw [show 1854 + (n - 1854) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 1870 < OEIS_A236831_H1.wC_116.length := by
                    change n - 1870 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1870 _ OEIS_A236831_H1.checkC_116 (n - 1870) hlen
                  rw [show 1870 + (n - 1870) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 1886 < OEIS_A236831_H1.wC_117.length := by
                  change n - 1886 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 1886 _ OEIS_A236831_H1.checkC_117 (n - 1886) hlen
                rw [show 1886 + (n - 1886) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
      · by_cases h_118_140 : n ≤ 2093
        · by_cases h_118_129 : n ≤ 1997
          · by_cases h_118_123 : n ≤ 1949
            · by_cases h_118_120 : n ≤ 1933
              · by_cases h_118_119 : n ≤ 1917
                · have hlen : n - 1902 < OEIS_A236831_H1.wC_118.length := by
                    change n - 1902 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1902 _ OEIS_A236831_H1.checkC_118 (n - 1902) hlen
                  rw [show 1902 + (n - 1902) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 1918 < OEIS_A236831_H1.wC_119.length := by
                    change n - 1918 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1918 _ OEIS_A236831_H1.checkC_119 (n - 1918) hlen
                  rw [show 1918 + (n - 1918) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 1934 < OEIS_A236831_H1.wC_120.length := by
                  change n - 1934 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 1934 _ OEIS_A236831_H1.checkC_120 (n - 1934) hlen
                rw [show 1934 + (n - 1934) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
            · by_cases h_121_123 : n ≤ 1981
              · by_cases h_121_122 : n ≤ 1965
                · have hlen : n - 1950 < OEIS_A236831_H1.wC_121.length := by
                    change n - 1950 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1950 _ OEIS_A236831_H1.checkC_121 (n - 1950) hlen
                  rw [show 1950 + (n - 1950) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 1966 < OEIS_A236831_H1.wC_122.length := by
                    change n - 1966 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1966 _ OEIS_A236831_H1.checkC_122 (n - 1966) hlen
                  rw [show 1966 + (n - 1966) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 1982 < OEIS_A236831_H1.wC_123.length := by
                  change n - 1982 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 1982 _ OEIS_A236831_H1.checkC_123 (n - 1982) hlen
                rw [show 1982 + (n - 1982) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
          · by_cases h_124_129 : n ≤ 2045
            · by_cases h_124_126 : n ≤ 2029
              · by_cases h_124_125 : n ≤ 2013
                · have hlen : n - 1998 < OEIS_A236831_H1.wC_124.length := by
                    change n - 1998 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 1998 _ OEIS_A236831_H1.checkC_124 (n - 1998) hlen
                  rw [show 1998 + (n - 1998) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 2014 < OEIS_A236831_H1.wC_125.length := by
                    change n - 2014 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2014 _ OEIS_A236831_H1.checkC_125 (n - 2014) hlen
                  rw [show 2014 + (n - 2014) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 2030 < OEIS_A236831_H1.wC_126.length := by
                  change n - 2030 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 2030 _ OEIS_A236831_H1.checkC_126 (n - 2030) hlen
                rw [show 2030 + (n - 2030) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
            · by_cases h_127_129 : n ≤ 2077
              · by_cases h_127_128 : n ≤ 2061
                · have hlen : n - 2046 < OEIS_A236831_H1.wC_127.length := by
                    change n - 2046 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2046 _ OEIS_A236831_H1.checkC_127 (n - 2046) hlen
                  rw [show 2046 + (n - 2046) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 2062 < OEIS_A236831_H1.wC_128.length := by
                    change n - 2062 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2062 _ OEIS_A236831_H1.checkC_128 (n - 2062) hlen
                  rw [show 2062 + (n - 2062) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 2078 < OEIS_A236831_H1.wC_129.length := by
                  change n - 2078 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 2078 _ OEIS_A236831_H1.checkC_129 (n - 2078) hlen
                rw [show 2078 + (n - 2078) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
        · by_cases h_130_140 : n ≤ 2189
          · by_cases h_130_135 : n ≤ 2141
            · by_cases h_130_132 : n ≤ 2125
              · by_cases h_130_131 : n ≤ 2109
                · have hlen : n - 2094 < OEIS_A236831_H1.wC_130.length := by
                    change n - 2094 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2094 _ OEIS_A236831_H1.checkC_130 (n - 2094) hlen
                  rw [show 2094 + (n - 2094) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 2110 < OEIS_A236831_H1.wC_131.length := by
                    change n - 2110 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2110 _ OEIS_A236831_H1.checkC_131 (n - 2110) hlen
                  rw [show 2110 + (n - 2110) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 2126 < OEIS_A236831_H1.wC_132.length := by
                  change n - 2126 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 2126 _ OEIS_A236831_H1.checkC_132 (n - 2126) hlen
                rw [show 2126 + (n - 2126) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
            · by_cases h_133_135 : n ≤ 2173
              · by_cases h_133_134 : n ≤ 2157
                · have hlen : n - 2142 < OEIS_A236831_H1.wC_133.length := by
                    change n - 2142 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2142 _ OEIS_A236831_H1.checkC_133 (n - 2142) hlen
                  rw [show 2142 + (n - 2142) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 2158 < OEIS_A236831_H1.wC_134.length := by
                    change n - 2158 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2158 _ OEIS_A236831_H1.checkC_134 (n - 2158) hlen
                  rw [show 2158 + (n - 2158) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 2174 < OEIS_A236831_H1.wC_135.length := by
                  change n - 2174 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 2174 _ OEIS_A236831_H1.checkC_135 (n - 2174) hlen
                rw [show 2174 + (n - 2174) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
          · by_cases h_136_140 : n ≤ 2237
            · by_cases h_136_138 : n ≤ 2221
              · by_cases h_136_137 : n ≤ 2205
                · have hlen : n - 2190 < OEIS_A236831_H1.wC_136.length := by
                    change n - 2190 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2190 _ OEIS_A236831_H1.checkC_136 (n - 2190) hlen
                  rw [show 2190 + (n - 2190) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 2206 < OEIS_A236831_H1.wC_137.length := by
                    change n - 2206 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2206 _ OEIS_A236831_H1.checkC_137 (n - 2206) hlen
                  rw [show 2206 + (n - 2206) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 2222 < OEIS_A236831_H1.wC_138.length := by
                  change n - 2222 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 2222 _ OEIS_A236831_H1.checkC_138 (n - 2222) hlen
                rw [show 2222 + (n - 2222) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
            · by_cases h_139_140 : n ≤ 2253
              · have hlen : n - 2238 < OEIS_A236831_H1.wC_139.length := by
                  change n - 2238 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 2238 _ OEIS_A236831_H1.checkC_139 (n - 2238) hlen
                rw [show 2238 + (n - 2238) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 2254 < OEIS_A236831_H1.wC_140.length := by
                  change n - 2254 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 2254 _ OEIS_A236831_H1.checkC_140 (n - 2254) hlen
                rw [show 2254 + (n - 2254) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
    · by_cases h_141_186 : n ≤ 2637
      · by_cases h_141_163 : n ≤ 2461
        · by_cases h_141_152 : n ≤ 2365
          · by_cases h_141_146 : n ≤ 2317
            · by_cases h_141_143 : n ≤ 2301
              · by_cases h_141_142 : n ≤ 2285
                · have hlen : n - 2270 < OEIS_A236831_H1.wC_141.length := by
                    change n - 2270 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2270 _ OEIS_A236831_H1.checkC_141 (n - 2270) hlen
                  rw [show 2270 + (n - 2270) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 2286 < OEIS_A236831_H1.wC_142.length := by
                    change n - 2286 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2286 _ OEIS_A236831_H1.checkC_142 (n - 2286) hlen
                  rw [show 2286 + (n - 2286) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 2302 < OEIS_A236831_H1.wC_143.length := by
                  change n - 2302 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 2302 _ OEIS_A236831_H1.checkC_143 (n - 2302) hlen
                rw [show 2302 + (n - 2302) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
            · by_cases h_144_146 : n ≤ 2349
              · by_cases h_144_145 : n ≤ 2333
                · have hlen : n - 2318 < OEIS_A236831_H1.wC_144.length := by
                    change n - 2318 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2318 _ OEIS_A236831_H1.checkC_144 (n - 2318) hlen
                  rw [show 2318 + (n - 2318) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 2334 < OEIS_A236831_H1.wC_145.length := by
                    change n - 2334 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2334 _ OEIS_A236831_H1.checkC_145 (n - 2334) hlen
                  rw [show 2334 + (n - 2334) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 2350 < OEIS_A236831_H1.wC_146.length := by
                  change n - 2350 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 2350 _ OEIS_A236831_H1.checkC_146 (n - 2350) hlen
                rw [show 2350 + (n - 2350) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
          · by_cases h_147_152 : n ≤ 2413
            · by_cases h_147_149 : n ≤ 2397
              · by_cases h_147_148 : n ≤ 2381
                · have hlen : n - 2366 < OEIS_A236831_H1.wC_147.length := by
                    change n - 2366 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2366 _ OEIS_A236831_H1.checkC_147 (n - 2366) hlen
                  rw [show 2366 + (n - 2366) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 2382 < OEIS_A236831_H1.wC_148.length := by
                    change n - 2382 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2382 _ OEIS_A236831_H1.checkC_148 (n - 2382) hlen
                  rw [show 2382 + (n - 2382) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 2398 < OEIS_A236831_H1.wC_149.length := by
                  change n - 2398 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 2398 _ OEIS_A236831_H1.checkC_149 (n - 2398) hlen
                rw [show 2398 + (n - 2398) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
            · by_cases h_150_152 : n ≤ 2445
              · by_cases h_150_151 : n ≤ 2429
                · have hlen : n - 2414 < OEIS_A236831_H1.wC_150.length := by
                    change n - 2414 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2414 _ OEIS_A236831_H1.checkC_150 (n - 2414) hlen
                  rw [show 2414 + (n - 2414) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 2430 < OEIS_A236831_H1.wC_151.length := by
                    change n - 2430 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2430 _ OEIS_A236831_H1.checkC_151 (n - 2430) hlen
                  rw [show 2430 + (n - 2430) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 2446 < OEIS_A236831_H1.wC_152.length := by
                  change n - 2446 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 2446 _ OEIS_A236831_H1.checkC_152 (n - 2446) hlen
                rw [show 2446 + (n - 2446) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
        · by_cases h_153_163 : n ≤ 2557
          · by_cases h_153_158 : n ≤ 2509
            · by_cases h_153_155 : n ≤ 2493
              · by_cases h_153_154 : n ≤ 2477
                · have hlen : n - 2462 < OEIS_A236831_H1.wC_153.length := by
                    change n - 2462 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2462 _ OEIS_A236831_H1.checkC_153 (n - 2462) hlen
                  rw [show 2462 + (n - 2462) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 2478 < OEIS_A236831_H1.wC_154.length := by
                    change n - 2478 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2478 _ OEIS_A236831_H1.checkC_154 (n - 2478) hlen
                  rw [show 2478 + (n - 2478) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 2494 < OEIS_A236831_H1.wC_155.length := by
                  change n - 2494 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 2494 _ OEIS_A236831_H1.checkC_155 (n - 2494) hlen
                rw [show 2494 + (n - 2494) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
            · by_cases h_156_158 : n ≤ 2541
              · by_cases h_156_157 : n ≤ 2525
                · have hlen : n - 2510 < OEIS_A236831_H1.wC_156.length := by
                    change n - 2510 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2510 _ OEIS_A236831_H1.checkC_156 (n - 2510) hlen
                  rw [show 2510 + (n - 2510) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 2526 < OEIS_A236831_H1.wC_157.length := by
                    change n - 2526 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2526 _ OEIS_A236831_H1.checkC_157 (n - 2526) hlen
                  rw [show 2526 + (n - 2526) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 2542 < OEIS_A236831_H1.wC_158.length := by
                  change n - 2542 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 2542 _ OEIS_A236831_H1.checkC_158 (n - 2542) hlen
                rw [show 2542 + (n - 2542) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
          · by_cases h_159_163 : n ≤ 2605
            · by_cases h_159_161 : n ≤ 2589
              · by_cases h_159_160 : n ≤ 2573
                · have hlen : n - 2558 < OEIS_A236831_H1.wC_159.length := by
                    change n - 2558 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2558 _ OEIS_A236831_H1.checkC_159 (n - 2558) hlen
                  rw [show 2558 + (n - 2558) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 2574 < OEIS_A236831_H1.wC_160.length := by
                    change n - 2574 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2574 _ OEIS_A236831_H1.checkC_160 (n - 2574) hlen
                  rw [show 2574 + (n - 2574) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 2590 < OEIS_A236831_H1.wC_161.length := by
                  change n - 2590 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 2590 _ OEIS_A236831_H1.checkC_161 (n - 2590) hlen
                rw [show 2590 + (n - 2590) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
            · by_cases h_162_163 : n ≤ 2621
              · have hlen : n - 2606 < OEIS_A236831_H1.wC_162.length := by
                  change n - 2606 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 2606 _ OEIS_A236831_H1.checkC_162 (n - 2606) hlen
                rw [show 2606 + (n - 2606) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 2622 < OEIS_A236831_H1.wC_163.length := by
                  change n - 2622 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 2622 _ OEIS_A236831_H1.checkC_163 (n - 2622) hlen
                rw [show 2622 + (n - 2622) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
      · by_cases h_164_186 : n ≤ 2829
        · by_cases h_164_175 : n ≤ 2733
          · by_cases h_164_169 : n ≤ 2685
            · by_cases h_164_166 : n ≤ 2669
              · by_cases h_164_165 : n ≤ 2653
                · have hlen : n - 2638 < OEIS_A236831_H1.wC_164.length := by
                    change n - 2638 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2638 _ OEIS_A236831_H1.checkC_164 (n - 2638) hlen
                  rw [show 2638 + (n - 2638) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 2654 < OEIS_A236831_H1.wC_165.length := by
                    change n - 2654 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2654 _ OEIS_A236831_H1.checkC_165 (n - 2654) hlen
                  rw [show 2654 + (n - 2654) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 2670 < OEIS_A236831_H1.wC_166.length := by
                  change n - 2670 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 2670 _ OEIS_A236831_H1.checkC_166 (n - 2670) hlen
                rw [show 2670 + (n - 2670) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
            · by_cases h_167_169 : n ≤ 2717
              · by_cases h_167_168 : n ≤ 2701
                · have hlen : n - 2686 < OEIS_A236831_H1.wC_167.length := by
                    change n - 2686 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2686 _ OEIS_A236831_H1.checkC_167 (n - 2686) hlen
                  rw [show 2686 + (n - 2686) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 2702 < OEIS_A236831_H1.wC_168.length := by
                    change n - 2702 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2702 _ OEIS_A236831_H1.checkC_168 (n - 2702) hlen
                  rw [show 2702 + (n - 2702) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 2718 < OEIS_A236831_H1.wC_169.length := by
                  change n - 2718 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 2718 _ OEIS_A236831_H1.checkC_169 (n - 2718) hlen
                rw [show 2718 + (n - 2718) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
          · by_cases h_170_175 : n ≤ 2781
            · by_cases h_170_172 : n ≤ 2765
              · by_cases h_170_171 : n ≤ 2749
                · have hlen : n - 2734 < OEIS_A236831_H1.wC_170.length := by
                    change n - 2734 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2734 _ OEIS_A236831_H1.checkC_170 (n - 2734) hlen
                  rw [show 2734 + (n - 2734) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 2750 < OEIS_A236831_H1.wC_171.length := by
                    change n - 2750 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2750 _ OEIS_A236831_H1.checkC_171 (n - 2750) hlen
                  rw [show 2750 + (n - 2750) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 2766 < OEIS_A236831_H1.wC_172.length := by
                  change n - 2766 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 2766 _ OEIS_A236831_H1.checkC_172 (n - 2766) hlen
                rw [show 2766 + (n - 2766) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
            · by_cases h_173_175 : n ≤ 2813
              · by_cases h_173_174 : n ≤ 2797
                · have hlen : n - 2782 < OEIS_A236831_H1.wC_173.length := by
                    change n - 2782 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2782 _ OEIS_A236831_H1.checkC_173 (n - 2782) hlen
                  rw [show 2782 + (n - 2782) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 2798 < OEIS_A236831_H1.wC_174.length := by
                    change n - 2798 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2798 _ OEIS_A236831_H1.checkC_174 (n - 2798) hlen
                  rw [show 2798 + (n - 2798) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 2814 < OEIS_A236831_H1.wC_175.length := by
                  change n - 2814 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 2814 _ OEIS_A236831_H1.checkC_175 (n - 2814) hlen
                rw [show 2814 + (n - 2814) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
        · by_cases h_176_186 : n ≤ 2925
          · by_cases h_176_181 : n ≤ 2877
            · by_cases h_176_178 : n ≤ 2861
              · by_cases h_176_177 : n ≤ 2845
                · have hlen : n - 2830 < OEIS_A236831_H1.wC_176.length := by
                    change n - 2830 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2830 _ OEIS_A236831_H1.checkC_176 (n - 2830) hlen
                  rw [show 2830 + (n - 2830) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 2846 < OEIS_A236831_H1.wC_177.length := by
                    change n - 2846 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2846 _ OEIS_A236831_H1.checkC_177 (n - 2846) hlen
                  rw [show 2846 + (n - 2846) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 2862 < OEIS_A236831_H1.wC_178.length := by
                  change n - 2862 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 2862 _ OEIS_A236831_H1.checkC_178 (n - 2862) hlen
                rw [show 2862 + (n - 2862) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
            · by_cases h_179_181 : n ≤ 2909
              · by_cases h_179_180 : n ≤ 2893
                · have hlen : n - 2878 < OEIS_A236831_H1.wC_179.length := by
                    change n - 2878 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2878 _ OEIS_A236831_H1.checkC_179 (n - 2878) hlen
                  rw [show 2878 + (n - 2878) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 2894 < OEIS_A236831_H1.wC_180.length := by
                    change n - 2894 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2894 _ OEIS_A236831_H1.checkC_180 (n - 2894) hlen
                  rw [show 2894 + (n - 2894) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 2910 < OEIS_A236831_H1.wC_181.length := by
                  change n - 2910 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 2910 _ OEIS_A236831_H1.checkC_181 (n - 2910) hlen
                rw [show 2910 + (n - 2910) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
          · by_cases h_182_186 : n ≤ 2973
            · by_cases h_182_184 : n ≤ 2957
              · by_cases h_182_183 : n ≤ 2941
                · have hlen : n - 2926 < OEIS_A236831_H1.wC_182.length := by
                    change n - 2926 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2926 _ OEIS_A236831_H1.checkC_182 (n - 2926) hlen
                  rw [show 2926 + (n - 2926) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
                · have hlen : n - 2942 < OEIS_A236831_H1.wC_183.length := by
                    change n - 2942 < 16; omega
                  have hchk := OEIS_A236831_H1.checkBlk_sound 2942 _ OEIS_A236831_H1.checkC_183 (n - 2942) hlen
                  rw [show 2942 + (n - 2942) = n by omega] at hchk
                  exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 2958 < OEIS_A236831_H1.wC_184.length := by
                  change n - 2958 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 2958 _ OEIS_A236831_H1.checkC_184 (n - 2958) hlen
                rw [show 2958 + (n - 2958) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
            · by_cases h_185_186 : n ≤ 2989
              · have hlen : n - 2974 < OEIS_A236831_H1.wC_185.length := by
                  change n - 2974 < 16; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 2974 _ OEIS_A236831_H1.checkC_185 (n - 2974) hlen
                rw [show 2974 + (n - 2974) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
              · have hlen : n - 2990 < OEIS_A236831_H1.wC_186.length := by
                  change n - 2990 < 11; omega
                have hchk := OEIS_A236831_H1.checkBlk_sound 2990 _ OEIS_A236831_H1.checkC_186 (n - 2990) hlen
                rw [show 2990 + (n - 2990) = n by omega] at hchk
                exact OEIS_A236831_H1.checkWit_sound hchk
