import OMAReductions.R_oeis_a085105_R1
import Mathlib

/-!
# Proof of oeis-a085105.R1.H1

Verifies for every `2 ≤ n ≤ 3000`, `n ≠ 3` a witness `1 ≤ j ≤ n - 1` such that
`psum n j = ∑ i ∈ Finset.range (j + 1), prime (n - i)` is prime, using a kernel-`rfl`
prime table (`Nat.nth_count`, zero `native_decide`) and `6k±1` trial division.
-/

namespace OEIS_A085105_H1

open OMA.S_oeis_a085105

private def noDiv6Fast (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if n < d * d then true
    else
      decide (n % d ≠ 0) &&
      (decide (n % (d + 2) ≠ 0) &&
      (decide (n % (d + 6) ≠ 0) &&
      (decide (n % (d + 8) ≠ 0) &&
      (decide (n % (d + 12) ≠ 0) &&
      (decide (n % (d + 14) ≠ 0) &&
      noDiv6Fast n (d + 18) fuel)))))

private theorem noDiv6Fast_sound (n d fuel : ℕ) (hd : 5 ≤ d) (hd6 : d % 6 = 5)
    (h : noDiv6Fast n d fuel = true) :
    ∀ k, d ≤ k → (k % 6 = 1 ∨ k % 6 = 5) → k * k ≤ n → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero => simp [noDiv6Fast] at h
  | succ f ih =>
    unfold noDiv6Fast at h
    split_ifs at h with hlt
    · intro k hdk _ hk2
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨h0, h2, h6, h8, h12, h14, hrec⟩
      intro k hdk hk6 hk2 hdkn
      by_cases h18 : d + 18 ≤ k
      · exact ih (d + 18) (by omega) (by omega) hrec k h18 hk6 hk2 hdkn
      · have hmod := Nat.mod_eq_zero_of_dvd hdkn
        have hcases : k = d ∨ k = d + 2 ∨ k = d + 6 ∨ k = d + 8 ∨ k = d + 12 ∨ k = d + 14 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction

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

private def isPrimeBool (n : ℕ) : Bool :=
  (n == 2) || (n == 3) || (decide (5 ≤ n) && decide (n % 2 = 1) && decide (n % 3 ≠ 0) && noDiv6Fast n 5 85)

private theorem isPrimeBool_sound {n : ℕ} (h : isPrimeBool n = true) : n.Prime := by
  simp only [isPrimeBool, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (rfl | rfl) | ⟨⟨⟨hn5, hn2⟩, hn3⟩, hnd⟩
  · exact Nat.prime_two
  · exact Nat.prime_three
  · rw [Nat.prime_def_lt']
    refine ⟨by omega, fun k hk2 hkn hd => ?_⟩
    have hnot2 : ¬ 2 ∣ k := fun hk => by have := hk.trans hd; omega
    have hnot3 : ¬ 3 ∣ k := fun hk => by have := hk.trans hd; omega
    have hk6 : k % 6 = 1 ∨ k % 6 = 5 := by omega
    have hnd_s := noDiv6Fast_sound n 5 85 (by omega) (by omega) hnd
    by_cases hsq : k * k ≤ n
    · exact hnd_s k (by omega) hk6 hsq hd
    · obtain ⟨m, hm⟩ := hd
      have hm2 : 2 ≤ m := by nlinarith
      have hm6 : m % 6 = 1 ∨ m % 6 = 5 := by
        have h2m : ¬ 2 ∣ m := fun h2 => by
          have : 2 ∣ n := hm ▸ dvd_mul_of_dvd_right h2 k; omega
        have h3m : ¬ 3 ∣ m := fun h3 => by
          have : 3 ∣ n := hm ▸ dvd_mul_of_dvd_right h3 k; omega
        omega
      exact hnd_s m (by omega) hm6 (by nlinarith) ⟨k, by rw [hm, mul_comm]⟩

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

private def primeTbl0 : List (List ℕ) :=
  [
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
    [5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849],
    [5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133],
    [6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379],
    [6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701],
    [6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971],
    [6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253],
    [7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561],
    [7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853],
    [7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161]
  ]

private def primeTbl1 : List (List ℕ) :=
  [
    [8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443],
    [8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731],
    [8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011],
    [9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311],
    [9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587],
    [9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857],
    [9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973, 10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163],
    [10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459],
    [10463, 10477, 10487, 10499, 10501, 10513, 10529, 10531, 10559, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657, 10663, 10667, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771],
    [10781, 10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909, 10937, 10939, 10949, 10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087],
    [11093, 11113, 11117, 11119, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261, 11273, 11279, 11287, 11299, 11311, 11317, 11321, 11329, 11351, 11353, 11369, 11383, 11393, 11399],
    [11411, 11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593, 11597, 11617, 11621, 11633, 11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731],
    [11743, 11777, 11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897, 11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011],
    [12037, 12041, 12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157, 12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289, 12301, 12323],
    [12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12457, 12473, 12479, 12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539, 12541, 12547, 12553, 12569, 12577, 12583, 12589],
    [12601, 12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12713, 12721, 12739, 12743, 12757, 12763, 12781, 12791, 12799, 12809, 12821, 12823, 12829, 12841, 12853, 12889, 12893, 12899, 12907],
    [12911, 12917, 12919, 12923, 12941, 12953, 12959, 12967, 12973, 12979, 12983, 13001, 13003, 13007, 13009, 13033, 13037, 13043, 13049, 13063, 13093, 13099, 13103, 13109, 13121, 13127, 13147, 13151, 13159, 13163, 13171, 13177],
    [13183, 13187, 13217, 13219, 13229, 13241, 13249, 13259, 13267, 13291, 13297, 13309, 13313, 13327, 13331, 13337, 13339, 13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441, 13451, 13457, 13463, 13469, 13477, 13487, 13499],
    [13513, 13523, 13537, 13553, 13567, 13577, 13591, 13597, 13613, 13619, 13627, 13633, 13649, 13669, 13679, 13681, 13687, 13691, 13693, 13697, 13709, 13711, 13721, 13723, 13729, 13751, 13757, 13759, 13763, 13781, 13789, 13799],
    [13807, 13829, 13831, 13841, 13859, 13873, 13877, 13879, 13883, 13901, 13903, 13907, 13913, 13921, 13931, 13933, 13963, 13967, 13997, 13999, 14009, 14011, 14029, 14033, 14051, 14057, 14071, 14081, 14083, 14087, 14107, 14143],
    [14149, 14153, 14159, 14173, 14177, 14197, 14207, 14221, 14243, 14249, 14251, 14281, 14293, 14303, 14321, 14323, 14327, 14341, 14347, 14369, 14387, 14389, 14401, 14407, 14411, 14419, 14423, 14431, 14437, 14447, 14449, 14461],
    [14479, 14489, 14503, 14519, 14533, 14537, 14543, 14549, 14551, 14557, 14561, 14563, 14591, 14593, 14621, 14627, 14629, 14633, 14639, 14653, 14657, 14669, 14683, 14699, 14713, 14717, 14723, 14731, 14737, 14741, 14747, 14753],
    [14759, 14767, 14771, 14779, 14783, 14797, 14813, 14821, 14827, 14831, 14843, 14851, 14867, 14869, 14879, 14887, 14891, 14897, 14923, 14929, 14939, 14947, 14951, 14957, 14969, 14983, 15013, 15017, 15031, 15053, 15061, 15073],
    [15077, 15083, 15091, 15101, 15107, 15121, 15131, 15137, 15139, 15149, 15161, 15173, 15187, 15193, 15199, 15217, 15227, 15233, 15241, 15259, 15263, 15269, 15271, 15277, 15287, 15289, 15299, 15307, 15313, 15319, 15329, 15331],
    [15349, 15359, 15361, 15373, 15377, 15383, 15391, 15401, 15413, 15427, 15439, 15443, 15451, 15461, 15467, 15473, 15493, 15497, 15511, 15527, 15541, 15551, 15559, 15569, 15581, 15583, 15601, 15607, 15619, 15629, 15641, 15643],
    [15647, 15649, 15661, 15667, 15671, 15679, 15683, 15727, 15731, 15733, 15737, 15739, 15749, 15761, 15767, 15773, 15787, 15791, 15797, 15803, 15809, 15817, 15823, 15859, 15877, 15881, 15887, 15889, 15901, 15907, 15913, 15919],
    [15923, 15937, 15959, 15971, 15973, 15991, 16001, 16007, 16033, 16057, 16061, 16063, 16067, 16069, 16073, 16087, 16091, 16097, 16103, 16111, 16127, 16139, 16141, 16183, 16187, 16189, 16193, 16217, 16223, 16229, 16231, 16249],
    [16253, 16267, 16273, 16301, 16319, 16333, 16339, 16349, 16361, 16363, 16369, 16381, 16411, 16417, 16421, 16427, 16433, 16447, 16451, 16453, 16477, 16481, 16487, 16493, 16519, 16529, 16547, 16553, 16561, 16567, 16573, 16603],
    [16607, 16619, 16631, 16633, 16649, 16651, 16657, 16661, 16673, 16691, 16693, 16699, 16703, 16729, 16741, 16747, 16759, 16763, 16787, 16811, 16823, 16829, 16831, 16843, 16871, 16879, 16883, 16889, 16901, 16903, 16921, 16927],
    [16931, 16937, 16943, 16963, 16979, 16981, 16987, 16993, 17011, 17021, 17027, 17029, 17033, 17041, 17047, 17053, 17077, 17093, 17099, 17107, 17117, 17123, 17137, 17159, 17167, 17183, 17189, 17191, 17203, 17207, 17209, 17231],
    [17239, 17257, 17291, 17293, 17299, 17317, 17321, 17327, 17333, 17341, 17351, 17359, 17377, 17383, 17387, 17389, 17393, 17401, 17417, 17419, 17431, 17443, 17449, 17467, 17471, 17477, 17483, 17489, 17491, 17497, 17509, 17519],
    [17539, 17551, 17569, 17573, 17579, 17581, 17597, 17599, 17609, 17623, 17627, 17657, 17659, 17669, 17681, 17683, 17707, 17713, 17729, 17737, 17747, 17749, 17761, 17783, 17789, 17791, 17807, 17827, 17837, 17839, 17851, 17863]
  ]

private def primeTbl2 : List (List ℕ) :=
  [
    [17881, 17891, 17903, 17909, 17911, 17921, 17923, 17929, 17939, 17957, 17959, 17971, 17977, 17981, 17987, 17989, 18013, 18041, 18043, 18047, 18049, 18059, 18061, 18077, 18089, 18097, 18119, 18121, 18127, 18131, 18133, 18143],
    [18149, 18169, 18181, 18191, 18199, 18211, 18217, 18223, 18229, 18233, 18251, 18253, 18257, 18269, 18287, 18289, 18301, 18307, 18311, 18313, 18329, 18341, 18353, 18367, 18371, 18379, 18397, 18401, 18413, 18427, 18433, 18439],
    [18443, 18451, 18457, 18461, 18481, 18493, 18503, 18517, 18521, 18523, 18539, 18541, 18553, 18583, 18587, 18593, 18617, 18637, 18661, 18671, 18679, 18691, 18701, 18713, 18719, 18731, 18743, 18749, 18757, 18773, 18787, 18793],
    [18797, 18803, 18839, 18859, 18869, 18899, 18911, 18913, 18917, 18919, 18947, 18959, 18973, 18979, 19001, 19009, 19013, 19031, 19037, 19051, 19069, 19073, 19079, 19081, 19087, 19121, 19139, 19141, 19157, 19163, 19181, 19183],
    [19207, 19211, 19213, 19219, 19231, 19237, 19249, 19259, 19267, 19273, 19289, 19301, 19309, 19319, 19333, 19373, 19379, 19381, 19387, 19391, 19403, 19417, 19421, 19423, 19427, 19429, 19433, 19441, 19447, 19457, 19463, 19469],
    [19471, 19477, 19483, 19489, 19501, 19507, 19531, 19541, 19543, 19553, 19559, 19571, 19577, 19583, 19597, 19603, 19609, 19661, 19681, 19687, 19697, 19699, 19709, 19717, 19727, 19739, 19751, 19753, 19759, 19763, 19777, 19793],
    [19801, 19813, 19819, 19841, 19843, 19853, 19861, 19867, 19889, 19891, 19913, 19919, 19927, 19937, 19949, 19961, 19963, 19973, 19979, 19991, 19993, 19997, 20011, 20021, 20023, 20029, 20047, 20051, 20063, 20071, 20089, 20101],
    [20107, 20113, 20117, 20123, 20129, 20143, 20147, 20149, 20161, 20173, 20177, 20183, 20201, 20219, 20231, 20233, 20249, 20261, 20269, 20287, 20297, 20323, 20327, 20333, 20341, 20347, 20353, 20357, 20359, 20369, 20389, 20393],
    [20399, 20407, 20411, 20431, 20441, 20443, 20477, 20479, 20483, 20507, 20509, 20521, 20533, 20543, 20549, 20551, 20563, 20593, 20599, 20611, 20627, 20639, 20641, 20663, 20681, 20693, 20707, 20717, 20719, 20731, 20743, 20747],
    [20749, 20753, 20759, 20771, 20773, 20789, 20807, 20809, 20849, 20857, 20873, 20879, 20887, 20897, 20899, 20903, 20921, 20929, 20939, 20947, 20959, 20963, 20981, 20983, 21001, 21011, 21013, 21017, 21019, 21023, 21031, 21059],
    [21061, 21067, 21089, 21101, 21107, 21121, 21139, 21143, 21149, 21157, 21163, 21169, 21179, 21187, 21191, 21193, 21211, 21221, 21227, 21247, 21269, 21277, 21283, 21313, 21317, 21319, 21323, 21341, 21347, 21377, 21379, 21383],
    [21391, 21397, 21401, 21407, 21419, 21433, 21467, 21481, 21487, 21491, 21493, 21499, 21503, 21517, 21521, 21523, 21529, 21557, 21559, 21563, 21569, 21577, 21587, 21589, 21599, 21601, 21611, 21613, 21617, 21647, 21649, 21661],
    [21673, 21683, 21701, 21713, 21727, 21737, 21739, 21751, 21757, 21767, 21773, 21787, 21799, 21803, 21817, 21821, 21839, 21841, 21851, 21859, 21863, 21871, 21881, 21893, 21911, 21929, 21937, 21943, 21961, 21977, 21991, 21997],
    [22003, 22013, 22027, 22031, 22037, 22039, 22051, 22063, 22067, 22073, 22079, 22091, 22093, 22109, 22111, 22123, 22129, 22133, 22147, 22153, 22157, 22159, 22171, 22189, 22193, 22229, 22247, 22259, 22271, 22273, 22277, 22279],
    [22283, 22291, 22303, 22307, 22343, 22349, 22367, 22369, 22381, 22391, 22397, 22409, 22433, 22441, 22447, 22453, 22469, 22481, 22483, 22501, 22511, 22531, 22541, 22543, 22549, 22567, 22571, 22573, 22613, 22619, 22621, 22637],
    [22639, 22643, 22651, 22669, 22679, 22691, 22697, 22699, 22709, 22717, 22721, 22727, 22739, 22741, 22751, 22769, 22777, 22783, 22787, 22807, 22811, 22817, 22853, 22859, 22861, 22871, 22877, 22901, 22907, 22921, 22937, 22943],
    [22961, 22963, 22973, 22993, 23003, 23011, 23017, 23021, 23027, 23029, 23039, 23041, 23053, 23057, 23059, 23063, 23071, 23081, 23087, 23099, 23117, 23131, 23143, 23159, 23167, 23173, 23189, 23197, 23201, 23203, 23209, 23227],
    [23251, 23269, 23279, 23291, 23293, 23297, 23311, 23321, 23327, 23333, 23339, 23357, 23369, 23371, 23399, 23417, 23431, 23447, 23459, 23473, 23497, 23509, 23531, 23537, 23539, 23549, 23557, 23561, 23563, 23567, 23581, 23593],
    [23599, 23603, 23609, 23623, 23627, 23629, 23633, 23663, 23669, 23671, 23677, 23687, 23689, 23719, 23741, 23743, 23747, 23753, 23761, 23767, 23773, 23789, 23801, 23813, 23819, 23827, 23831, 23833, 23857, 23869, 23873, 23879],
    [23887, 23893, 23899, 23909, 23911, 23917, 23929, 23957, 23971, 23977, 23981, 23993, 24001, 24007, 24019, 24023, 24029, 24043, 24049, 24061, 24071, 24077, 24083, 24091, 24097, 24103, 24107, 24109, 24113, 24121, 24133, 24137],
    [24151, 24169, 24179, 24181, 24197, 24203, 24223, 24229, 24239, 24247, 24251, 24281, 24317, 24329, 24337, 24359, 24371, 24373, 24379, 24391, 24407, 24413, 24419, 24421, 24439, 24443, 24469, 24473, 24481, 24499, 24509, 24517],
    [24527, 24533, 24547, 24551, 24571, 24593, 24611, 24623, 24631, 24659, 24671, 24677, 24683, 24691, 24697, 24709, 24733, 24749, 24763, 24767, 24781, 24793, 24799, 24809, 24821, 24841, 24847, 24851, 24859, 24877, 24889, 24907],
    [24917, 24919, 24923, 24943, 24953, 24967, 24971, 24977, 24979, 24989, 25013, 25031, 25033, 25037, 25057, 25073, 25087, 25097, 25111, 25117, 25121, 25127, 25147, 25153, 25163, 25169, 25171, 25183, 25189, 25219, 25229, 25237],
    [25243, 25247, 25253, 25261, 25301, 25303, 25307, 25309, 25321, 25339, 25343, 25349, 25357, 25367, 25373, 25391, 25409, 25411, 25423, 25439, 25447, 25453, 25457, 25463, 25469, 25471, 25523, 25537, 25541, 25561, 25577, 25579],
    [25583, 25589, 25601, 25603, 25609, 25621, 25633, 25639, 25643, 25657, 25667, 25673, 25679, 25693, 25703, 25717, 25733, 25741, 25747, 25759, 25763, 25771, 25793, 25799, 25801, 25819, 25841, 25847, 25849, 25867, 25873, 25889],
    [25903, 25913, 25919, 25931, 25933, 25939, 25943, 25951, 25969, 25981, 25997, 25999, 26003, 26017, 26021, 26029, 26041, 26053, 26083, 26099, 26107, 26111, 26113, 26119, 26141, 26153, 26161, 26171, 26177, 26183, 26189, 26203],
    [26209, 26227, 26237, 26249, 26251, 26261, 26263, 26267, 26293, 26297, 26309, 26317, 26321, 26339, 26347, 26357, 26371, 26387, 26393, 26399, 26407, 26417, 26423, 26431, 26437, 26449, 26459, 26479, 26489, 26497, 26501, 26513],
    [26539, 26557, 26561, 26573, 26591, 26597, 26627, 26633, 26641, 26647, 26669, 26681, 26683, 26687, 26693, 26699, 26701, 26711, 26713, 26717, 26723, 26729, 26731, 26737, 26759, 26777, 26783, 26801, 26813, 26821, 26833, 26839],
    [26849, 26861, 26863, 26879, 26881, 26891, 26893, 26903, 26921, 26927, 26947, 26951, 26953, 26959, 26981, 26987, 26993, 27011, 27017, 27031, 27043, 27059, 27061, 27067, 27073, 27077, 27091, 27103, 27107, 27109, 27127, 27143],
    [27179, 27191, 27197, 27211, 27239, 27241, 27253, 27259, 27271, 27277, 27281, 27283, 27299, 27329, 27337, 27361, 27367, 27397, 27407, 27409, 27427, 27431, 27437, 27449, 27457]
  ]

private def getPrime (i : ℕ) : ℕ :=
  let r := i / 32
  let c := i % 32
  if r < 32 then (primeTbl0.getD r []).getD c 0
  else if r < 64 then (primeTbl1.getD (r - 32) []).getD c 0
  else (primeTbl2.getD (r - 64) []).getD c 0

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
    if 3001 ≤ r * 32 + off then true
    else
      let lo := if r * 32 + off = 0 then 0 else getPrime (r * 32 + off - 1) + 1
      let p := getPrime (r * 32 + off)
      decide (lo ≤ p) && allCompBetween lo p && isPrimeSmall p

private def checkPrimesBlock (r0 len : ℕ) : Bool :=
  (List.range len).all fun dr => checkPrimesRow (r0 + dr)

private theorem checkPrimes_0 : checkPrimesBlock 0 8 = true := by decide +kernel
private theorem checkPrimes_1 : checkPrimesBlock 8 8 = true := by decide +kernel
private theorem checkPrimes_2 : checkPrimesBlock 16 8 = true := by decide +kernel
private theorem checkPrimes_3 : checkPrimesBlock 24 8 = true := by decide +kernel
private theorem checkPrimes_4 : checkPrimesBlock 32 8 = true := by decide +kernel
private theorem checkPrimes_5 : checkPrimesBlock 40 8 = true := by decide +kernel
private theorem checkPrimes_6 : checkPrimesBlock 48 8 = true := by decide +kernel
private theorem checkPrimes_7 : checkPrimesBlock 56 8 = true := by decide +kernel
private theorem checkPrimes_8 : checkPrimesBlock 64 8 = true := by decide +kernel
private theorem checkPrimes_9 : checkPrimesBlock 72 8 = true := by decide +kernel
private theorem checkPrimes_10 : checkPrimesBlock 80 8 = true := by decide +kernel
private theorem checkPrimes_11 : checkPrimesBlock 88 6 = true := by decide +kernel

private theorem checkPrimesRow_ok : ∀ r < 94, checkPrimesRow r = true := by
  intro r hr
  have hdisj : r < 8 ∨ (8 ≤ r ∧ r < 16) ∨ (16 ≤ r ∧ r < 24) ∨ (24 ≤ r ∧ r < 32) ∨ (32 ≤ r ∧ r < 40) ∨ (40 ≤ r ∧ r < 48) ∨ (48 ≤ r ∧ r < 56) ∨ (56 ≤ r ∧ r < 64) ∨ (64 ≤ r ∧ r < 72) ∨ (72 ≤ r ∧ r < 80) ∨ (80 ≤ r ∧ r < 88) ∨ 88 ≤ r := by omega
  rcases hdisj with h0 | ⟨hlo1, hhi1⟩ | ⟨hlo2, hhi2⟩ | ⟨hlo3, hhi3⟩ | ⟨hlo4, hhi4⟩ | ⟨hlo5, hhi5⟩ | ⟨hlo6, hhi6⟩ | ⟨hlo7, hhi7⟩ | ⟨hlo8, hhi8⟩ | ⟨hlo9, hhi9⟩ | ⟨hlo10, hhi10⟩ | h11
  · have hc := checkPrimes_0
    simp only [checkPrimesBlock, List.all_eq_true, List.mem_range] at hc
    simpa [show 0 + (r - 0) = r by omega] using hc (r - 0) (by omega)
  · have hc := checkPrimes_1
    simp only [checkPrimesBlock, List.all_eq_true, List.mem_range] at hc
    simpa [show 8 + (r - 8) = r by omega] using hc (r - 8) (by omega)
  · have hc := checkPrimes_2
    simp only [checkPrimesBlock, List.all_eq_true, List.mem_range] at hc
    simpa [show 16 + (r - 16) = r by omega] using hc (r - 16) (by omega)
  · have hc := checkPrimes_3
    simp only [checkPrimesBlock, List.all_eq_true, List.mem_range] at hc
    simpa [show 24 + (r - 24) = r by omega] using hc (r - 24) (by omega)
  · have hc := checkPrimes_4
    simp only [checkPrimesBlock, List.all_eq_true, List.mem_range] at hc
    simpa [show 32 + (r - 32) = r by omega] using hc (r - 32) (by omega)
  · have hc := checkPrimes_5
    simp only [checkPrimesBlock, List.all_eq_true, List.mem_range] at hc
    simpa [show 40 + (r - 40) = r by omega] using hc (r - 40) (by omega)
  · have hc := checkPrimes_6
    simp only [checkPrimesBlock, List.all_eq_true, List.mem_range] at hc
    simpa [show 48 + (r - 48) = r by omega] using hc (r - 48) (by omega)
  · have hc := checkPrimes_7
    simp only [checkPrimesBlock, List.all_eq_true, List.mem_range] at hc
    simpa [show 56 + (r - 56) = r by omega] using hc (r - 56) (by omega)
  · have hc := checkPrimes_8
    simp only [checkPrimesBlock, List.all_eq_true, List.mem_range] at hc
    simpa [show 64 + (r - 64) = r by omega] using hc (r - 64) (by omega)
  · have hc := checkPrimes_9
    simp only [checkPrimesBlock, List.all_eq_true, List.mem_range] at hc
    simpa [show 72 + (r - 72) = r by omega] using hc (r - 72) (by omega)
  · have hc := checkPrimes_10
    simp only [checkPrimesBlock, List.all_eq_true, List.mem_range] at hc
    simpa [show 80 + (r - 80) = r by omega] using hc (r - 80) (by omega)
  · have hc := checkPrimes_11
    simp only [checkPrimesBlock, List.all_eq_true, List.mem_range] at hc
    simpa [show 88 + (r - 88) = r by omega] using hc (r - 88) (by omega)

private theorem checkPrimes_spec :
    ∀ k < 3001, getPrime k = Nat.nth Nat.Prime k ∧ Nat.count Nat.Prime (getPrime k + 1) = k + 1 := by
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
      if_neg (by omega : ¬ 3001 ≤ k + 1),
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

private theorem prime_eq (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 3001) : prime i = getPrime (i - 1) := by
  exact (checkPrimes_spec (i - 1) (by omega)).1.symm

private def sumRevPrimes (n : ℕ) : ℕ → ℕ
  | 0 => getPrime (n - 1)
  | j + 1 => sumRevPrimes n j + getPrime (n - (j + 1) - 1)

private theorem sumRevPrimes_eq (n j : ℕ) (hj : j ≤ n - 1) (hn1 : 1 ≤ n) (hn2 : n ≤ 3001) :
    psum n j = sumRevPrimes n j := by
  induction j with
  | zero =>
    unfold psum sumRevPrimes
    simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_zero]
    exact prime_eq n hn1 hn2
  | succ k ih =>
    unfold psum at ih ⊢
    rw [Finset.sum_range_succ, ih (by omega), sumRevPrimes]
    have hk1 : 1 ≤ n - (k + 1) := by omega
    have hk2 : n - (k + 1) ≤ 3001 := by omega
    rw [prime_eq (n - (k + 1)) hk1 hk2]

private def checkWit (n j : ℕ) : Bool :=
  if n = 3 then true else decide (1 ≤ j) && decide (j ≤ n - 1) && isPrimeBool (sumRevPrimes n j)

private def checkBlk (start : ℕ) : List ℕ → Bool
  | [] => true
  | j :: js => checkWit start j && checkBlk (start + 1) js

private theorem checkBlk_sound (start : ℕ) (js : List ℕ) (h : checkBlk start js = true) :
    ∀ i (hi : i < js.length), checkWit (start + i) js[i] = true := by
  induction js generalizing start with
  | nil => intro i hi; simp at hi
  | cons j rest ih =>
    intro i hi
    simp only [checkBlk, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ m =>
      have := ih (start + 1) h.2 m (by simp at hi; omega)
      rwa [Nat.add_assoc, Nat.add_comm 1 m] at this

private theorem checkWit_sound {n j : ℕ} (hn1 : 2 ≤ n) (hn2 : n ≤ 3000) (hne3 : n ≠ 3)
    (h : checkWit n j = true) : ∃ m : ℕ, 1 ≤ m ∧ m ≤ n - 1 ∧ Nat.Prime (psum n m) := by
  unfold checkWit at h
  rw [if_neg hne3] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨j, h.1.1, h.1.2, ?_⟩
  rw [sumRevPrimes_eq n j h.1.2 (by omega) (by omega)]
  exact isPrimeBool_sound h.2

private def jBlk_0 : List ℕ := [1, 0, 3, 2, 2, 2, 4, 2, 2, 2, 2, 2, 4, 2, 6, 6]
private theorem checkBlk_ok_0 : checkBlk 2 jBlk_0 = true := by decide +kernel
private def jBlk_1 : List ℕ := [2, 8, 2, 2, 2, 4, 2, 2, 4, 10, 2, 16, 6, 2, 4, 4]
private theorem checkBlk_ok_1 : checkBlk 18 jBlk_1 = true := by decide +kernel
private def jBlk_2 : List ℕ := [4, 4, 2, 2, 10, 2, 2, 4, 4, 8, 12, 4, 10, 2, 8, 2]
private theorem checkBlk_ok_2 : checkBlk 34 jBlk_2 = true := by decide +kernel
private def jBlk_3 : List ℕ := [10, 4, 2, 8, 4, 8, 12, 6, 24, 12, 2, 4, 2, 2, 2, 12]
private theorem checkBlk_ok_3 : checkBlk 50 jBlk_3 = true := by decide +kernel
private def jBlk_4 : List ℕ := [2, 4, 4, 14, 2, 2, 2, 10, 4, 4, 4, 2, 6, 2, 4, 2]
private theorem checkBlk_ok_4 : checkBlk 66 jBlk_4 = true := by decide +kernel
private def jBlk_5 : List ℕ := [2, 4, 4, 2, 8, 12, 4, 2, 2, 4, 2, 2, 16, 4, 2, 2]
private theorem checkBlk_ok_5 : checkBlk 82 jBlk_5 = true := by decide +kernel
private def jBlk_6 : List ℕ := [12, 2, 10, 6, 4, 2, 4, 10, 4, 42, 4, 4, 4, 16, 6, 4]
private theorem checkBlk_ok_6 : checkBlk 98 jBlk_6 = true := by decide +kernel
private def jBlk_7 : List ℕ := [8, 2, 4, 34, 2, 6, 6, 2, 2, 2, 10, 8, 40, 4, 2, 4]
private theorem checkBlk_ok_7 : checkBlk 114 jBlk_7 = true := by decide +kernel
private def jBlk_8 : List ℕ := [2, 8, 16, 10, 2, 2, 2, 20, 4, 2, 2, 2, 2, 8, 4, 4]
private theorem checkBlk_ok_8 : checkBlk 130 jBlk_8 = true := by decide +kernel
private def jBlk_9 : List ℕ := [4, 2, 2, 16, 2, 36, 2, 4, 4, 2, 12, 4, 6, 4, 4, 4]
private theorem checkBlk_ok_9 : checkBlk 146 jBlk_9 = true := by decide +kernel
private def jBlk_10 : List ℕ := [32, 10, 40, 38, 16, 4, 2, 4, 2, 2, 4, 8, 46, 10, 2, 6]
private theorem checkBlk_ok_10 : checkBlk 162 jBlk_10 = true := by decide +kernel
private def jBlk_11 : List ℕ := [4, 22, 16, 22, 12, 2, 4, 4, 6, 2, 18, 4, 6, 2, 2, 10]
private theorem checkBlk_ok_11 : checkBlk 178 jBlk_11 = true := by decide +kernel
private def jBlk_12 : List ℕ := [10, 2, 18, 2, 2, 2, 4, 30, 4, 2, 6, 8, 18, 4, 10, 2]
private theorem checkBlk_ok_12 : checkBlk 194 jBlk_12 = true := by decide +kernel
private def jBlk_13 : List ℕ := [2, 2, 2, 4, 2, 2, 2, 2, 6, 8, 18, 10, 2, 10, 2, 2]
private theorem checkBlk_ok_13 : checkBlk 210 jBlk_13 = true := by decide +kernel
private def jBlk_14 : List ℕ := [8, 2, 4, 6, 2, 6, 2, 8, 8, 10, 2, 4, 4, 2, 12, 10]
private theorem checkBlk_ok_14 : checkBlk 226 jBlk_14 = true := by decide +kernel
private def jBlk_15 : List ℕ := [10, 2, 16, 4, 36, 2, 8, 4, 2, 2, 6, 48, 2, 8, 38, 4]
private theorem checkBlk_ok_15 : checkBlk 242 jBlk_15 = true := by decide +kernel
private def jBlk_16 : List ℕ := [4, 4, 4, 2, 2, 2, 12, 2, 28, 4, 10, 2, 26, 2, 6, 60]
private theorem checkBlk_ok_16 : checkBlk 258 jBlk_16 = true := by decide +kernel
private def jBlk_17 : List ℕ := [36, 28, 4, 2, 12, 8, 4, 4, 10, 2, 4, 6, 4, 4, 4, 8]
private theorem checkBlk_ok_17 : checkBlk 274 jBlk_17 = true := by decide +kernel
private def jBlk_18 : List ℕ := [12, 2, 14, 26, 6, 22, 2, 4, 12, 2, 2, 4, 4, 6, 6, 38]
private theorem checkBlk_ok_18 : checkBlk 290 jBlk_18 = true := by decide +kernel
private def jBlk_19 : List ℕ := [8, 8, 2, 84, 2, 4, 4, 10, 8, 12, 8, 16, 2, 2, 2, 2]
private theorem checkBlk_ok_19 : checkBlk 306 jBlk_19 = true := by decide +kernel
private def jBlk_20 : List ℕ := [2, 4, 2, 6, 8, 10, 16, 4, 6, 14, 8, 4, 2, 2, 2, 6]
private theorem checkBlk_ok_20 : checkBlk 322 jBlk_20 = true := by decide +kernel
private def jBlk_21 : List ℕ := [10, 2, 2, 30, 44, 2, 2, 6, 2, 2, 2, 2, 12, 2, 10, 2]
private theorem checkBlk_ok_21 : checkBlk 338 jBlk_21 = true := by decide +kernel
private def jBlk_22 : List ℕ := [6, 10, 4, 6, 12, 8, 4, 30, 6, 8, 12, 4, 78, 2, 4, 36]
private theorem checkBlk_ok_22 : checkBlk 354 jBlk_22 = true := by decide +kernel
private def jBlk_23 : List ℕ := [6, 2, 4, 10, 2, 4, 2, 2, 10, 2, 6, 10, 16, 2, 2, 2]
private theorem checkBlk_ok_23 : checkBlk 370 jBlk_23 = true := by decide +kernel
private def jBlk_24 : List ℕ := [4, 2, 2, 8, 4, 2, 2, 2, 8, 2, 4, 26, 2, 2, 4, 2]
private theorem checkBlk_ok_24 : checkBlk 386 jBlk_24 = true := by decide +kernel
private def jBlk_25 : List ℕ := [2, 2, 2, 16, 4, 2, 2, 20, 2, 12, 6, 2, 10, 4, 4, 2]
private theorem checkBlk_ok_25 : checkBlk 402 jBlk_25 = true := by decide +kernel
private def jBlk_26 : List ℕ := [2, 2, 32, 62, 28, 2, 2, 2, 2, 14, 8, 4, 16, 2, 2, 16]
private theorem checkBlk_ok_26 : checkBlk 418 jBlk_26 = true := by decide +kernel
private def jBlk_27 : List ℕ := [4, 4, 4, 2, 2, 14, 14, 16, 8, 2, 8, 2, 2, 2, 2, 10]
private theorem checkBlk_ok_27 : checkBlk 434 jBlk_27 = true := by decide +kernel
private def jBlk_28 : List ℕ := [4, 16, 26, 10, 4, 2, 6, 8, 4, 2, 6, 2, 2, 2, 2, 2]
private theorem checkBlk_ok_28 : checkBlk 450 jBlk_28 = true := by decide +kernel
private def jBlk_29 : List ℕ := [14, 18, 50, 32, 50, 16, 4, 10, 2, 2, 4, 2, 26, 4, 2, 2]
private theorem checkBlk_ok_29 : checkBlk 466 jBlk_29 = true := by decide +kernel
private def jBlk_30 : List ℕ := [4, 4, 8, 6, 2, 2, 2, 2, 2, 14, 6, 18, 2, 2, 2, 2]
private theorem checkBlk_ok_30 : checkBlk 482 jBlk_30 = true := by decide +kernel
private def jBlk_31 : List ℕ := [10, 2, 2, 2, 4, 10, 36, 4, 2, 2, 36, 2, 30, 2, 2, 2]
private theorem checkBlk_ok_31 : checkBlk 498 jBlk_31 = true := by decide +kernel
private def jBlk_32 : List ℕ := [8, 4, 26, 4, 6, 4, 4, 24, 18, 4, 38, 34, 8, 4, 2, 2]
private theorem checkBlk_ok_32 : checkBlk 514 jBlk_32 = true := by decide +kernel
private def jBlk_33 : List ℕ := [22, 2, 18, 2, 14, 2, 6, 2, 2, 6, 2, 12, 8, 4, 4, 8]
private theorem checkBlk_ok_33 : checkBlk 530 jBlk_33 = true := by decide +kernel
private def jBlk_34 : List ℕ := [2, 14, 2, 4, 2, 28, 12, 2, 8, 14, 4, 12, 2, 8, 2, 6]
private theorem checkBlk_ok_34 : checkBlk 546 jBlk_34 = true := by decide +kernel
private def jBlk_35 : List ℕ := [8, 8, 2, 16, 6, 4, 6, 4, 2, 4, 6, 14, 16, 32, 2, 8]
private theorem checkBlk_ok_35 : checkBlk 562 jBlk_35 = true := by decide +kernel
private def jBlk_36 : List ℕ := [2, 12, 4, 14, 4, 6, 4, 6, 2, 4, 4, 4, 10, 10, 10, 2]
private theorem checkBlk_ok_36 : checkBlk 578 jBlk_36 = true := by decide +kernel
private def jBlk_37 : List ℕ := [4, 8, 16, 2, 2, 4, 10, 4, 12, 4, 10, 2, 30, 4, 10, 6]
private theorem checkBlk_ok_37 : checkBlk 594 jBlk_37 = true := by decide +kernel
private def jBlk_38 : List ℕ := [2, 36, 2, 2, 4, 8, 4, 2, 4, 14, 2, 30, 24, 6, 10, 38]
private theorem checkBlk_ok_38 : checkBlk 610 jBlk_38 = true := by decide +kernel
private def jBlk_39 : List ℕ := [8, 4, 2, 6, 6, 10, 4, 42, 10, 6, 14, 34, 2, 4, 8, 2]
private theorem checkBlk_ok_39 : checkBlk 626 jBlk_39 = true := by decide +kernel
private def jBlk_40 : List ℕ := [2, 4, 4, 2, 6, 12, 12, 2, 2, 8, 2, 6, 4, 2, 6, 2]
private theorem checkBlk_ok_40 : checkBlk 642 jBlk_40 = true := by decide +kernel
private def jBlk_41 : List ℕ := [2, 2, 6, 2, 2, 2, 14, 8, 16, 2, 4, 26, 10, 10, 16, 6]
private theorem checkBlk_ok_41 : checkBlk 658 jBlk_41 = true := by decide +kernel
private def jBlk_42 : List ℕ := [6, 2, 10, 2, 2, 2, 18, 14, 2, 2, 10, 10, 10, 4, 2, 6]
private theorem checkBlk_ok_42 : checkBlk 674 jBlk_42 = true := by decide +kernel
private def jBlk_43 : List ℕ := [10, 12, 4, 36, 8, 2, 14, 6, 2, 6, 8, 12, 18, 2, 6, 4]
private theorem checkBlk_ok_43 : checkBlk 690 jBlk_43 = true := by decide +kernel
private def jBlk_44 : List ℕ := [8, 10, 80, 10, 16, 12, 6, 28, 18, 12, 2, 2, 14, 8, 16, 2]
private theorem checkBlk_ok_44 : checkBlk 706 jBlk_44 = true := by decide +kernel
private def jBlk_45 : List ℕ := [2, 4, 2, 14, 6, 2, 18, 2, 2, 2, 6, 18, 2, 14, 4, 14]
private theorem checkBlk_ok_45 : checkBlk 722 jBlk_45 = true := by decide +kernel
private def jBlk_46 : List ℕ := [12, 56, 6, 2, 2, 4, 8, 6, 24, 4, 2, 2, 4, 40, 4, 6]
private theorem checkBlk_ok_46 : checkBlk 738 jBlk_46 = true := by decide +kernel
private def jBlk_47 : List ℕ := [4, 4, 4, 4, 6, 14, 28, 6, 4, 12, 4, 12, 6, 2, 4, 4]
private theorem checkBlk_ok_47 : checkBlk 754 jBlk_47 = true := by decide +kernel
private def jBlk_48 : List ℕ := [18, 2, 18, 2, 4, 8, 2, 2, 4, 4, 2, 8, 4, 2, 4, 46]
private theorem checkBlk_ok_48 : checkBlk 770 jBlk_48 = true := by decide +kernel
private def jBlk_49 : List ℕ := [2, 2, 8, 2, 2, 32, 6, 4, 6, 6, 16, 8, 6, 4, 96, 8]
private theorem checkBlk_ok_49 : checkBlk 786 jBlk_49 = true := by decide +kernel
private def jBlk_50 : List ℕ := [2, 2, 4, 38, 6, 24, 4, 14, 4, 4, 8, 12, 32, 12, 2, 4]
private theorem checkBlk_ok_50 : checkBlk 802 jBlk_50 = true := by decide +kernel
private def jBlk_51 : List ℕ := [10, 16, 12, 2, 20, 36, 10, 60, 2, 62, 4, 2, 2, 12, 20, 2]
private theorem checkBlk_ok_51 : checkBlk 818 jBlk_51 = true := by decide +kernel
private def jBlk_52 : List ℕ := [14, 2, 6, 4, 8, 66, 16, 2, 28, 10, 2, 2, 10, 6, 34, 4]
private theorem checkBlk_ok_52 : checkBlk 834 jBlk_52 = true := by decide +kernel
private def jBlk_53 : List ℕ := [10, 2, 10, 10, 12, 4, 22, 6, 2, 2, 2, 26, 22, 28, 38, 38]
private theorem checkBlk_ok_53 : checkBlk 850 jBlk_53 = true := by decide +kernel
private def jBlk_54 : List ℕ := [2, 32, 2, 4, 2, 2, 4, 2, 8, 48, 24, 6, 8, 2, 6, 24]
private theorem checkBlk_ok_54 : checkBlk 866 jBlk_54 = true := by decide +kernel
private def jBlk_55 : List ℕ := [34, 8, 36, 4, 6, 14, 4, 2, 38, 44, 4, 34, 34, 2, 2, 6]
private theorem checkBlk_ok_55 : checkBlk 882 jBlk_55 = true := by decide +kernel
private def jBlk_56 : List ℕ := [6, 6, 4, 4, 2, 16, 2, 4, 4, 2, 2, 6, 6, 6, 8, 12]
private theorem checkBlk_ok_56 : checkBlk 898 jBlk_56 = true := by decide +kernel
private def jBlk_57 : List ℕ := [2, 2, 46, 2, 2, 2, 2, 2, 4, 8, 2, 4, 18, 2, 4, 4]
private theorem checkBlk_ok_57 : checkBlk 914 jBlk_57 = true := by decide +kernel
private def jBlk_58 : List ℕ := [6, 6, 16, 2, 2, 16, 2, 8, 12, 12, 20, 12, 10, 34, 50, 2]
private theorem checkBlk_ok_58 : checkBlk 930 jBlk_58 = true := by decide +kernel
private def jBlk_59 : List ℕ := [4, 36, 4, 6, 12, 4, 6, 18, 26, 24, 20, 10, 2, 16, 2, 12]
private theorem checkBlk_ok_59 : checkBlk 946 jBlk_59 = true := by decide +kernel
private def jBlk_60 : List ℕ := [32, 4, 32, 10, 2, 10, 4, 6, 4, 6, 2, 4, 14, 2, 2, 4]
private theorem checkBlk_ok_60 : checkBlk 962 jBlk_60 = true := by decide +kernel
private def jBlk_61 : List ℕ := [4, 12, 2, 2, 4, 42, 2, 2, 14, 4, 2, 8, 8, 4, 4, 2]
private theorem checkBlk_ok_61 : checkBlk 978 jBlk_61 = true := by decide +kernel
private def jBlk_62 : List ℕ := [2, 8, 2, 6, 2, 10, 10, 2, 16, 4, 2, 18, 4, 8, 14, 6]
private theorem checkBlk_ok_62 : checkBlk 994 jBlk_62 = true := by decide +kernel
private def jBlk_63 : List ℕ := [14, 34, 2, 2, 2, 42, 12, 6, 6, 8, 10, 2, 8, 8, 34, 22]
private theorem checkBlk_ok_63 : checkBlk 1010 jBlk_63 = true := by decide +kernel
private def jBlk_64 : List ℕ := [2, 2, 6, 14, 20, 14, 2, 4, 4, 6, 8, 6, 8, 8, 2, 4]
private theorem checkBlk_ok_64 : checkBlk 1026 jBlk_64 = true := by decide +kernel
private def jBlk_65 : List ℕ := [6, 4, 10, 62, 10, 22, 8, 36, 4, 2, 4, 6, 16, 10, 2, 2]
private theorem checkBlk_ok_65 : checkBlk 1042 jBlk_65 = true := by decide +kernel
private def jBlk_66 : List ℕ := [6, 24, 24, 6, 4, 2, 12, 2, 4, 4, 2, 2, 12, 46, 8, 10]
private theorem checkBlk_ok_66 : checkBlk 1058 jBlk_66 = true := by decide +kernel
private def jBlk_67 : List ℕ := [6, 10, 8, 48, 2, 22, 16, 6, 50, 6, 8, 2, 2, 6, 40, 4]
private theorem checkBlk_ok_67 : checkBlk 1074 jBlk_67 = true := by decide +kernel
private def jBlk_68 : List ℕ := [2, 8, 6, 2, 2, 16, 42, 2, 4, 12, 6, 2, 6, 34, 18, 2]
private theorem checkBlk_ok_68 : checkBlk 1090 jBlk_68 = true := by decide +kernel
private def jBlk_69 : List ℕ := [2, 6, 2, 6, 10, 24, 50, 68, 6, 16, 2, 12, 8, 6, 6, 2]
private theorem checkBlk_ok_69 : checkBlk 1106 jBlk_69 = true := by decide +kernel
private def jBlk_70 : List ℕ := [4, 8, 4, 10, 10, 4, 28, 24, 6, 4, 6, 2, 10, 10, 12, 4]
private theorem checkBlk_ok_70 : checkBlk 1122 jBlk_70 = true := by decide +kernel
private def jBlk_71 : List ℕ := [4, 2, 26, 4, 2, 6, 28, 4, 12, 2, 16, 18, 18, 6, 10, 40]
private theorem checkBlk_ok_71 : checkBlk 1138 jBlk_71 = true := by decide +kernel
private def jBlk_72 : List ℕ := [2, 6, 2, 4, 6, 8, 2, 4, 8, 20, 6, 8, 42, 4, 24, 6]
private theorem checkBlk_ok_72 : checkBlk 1154 jBlk_72 = true := by decide +kernel
private def jBlk_73 : List ℕ := [2, 6, 28, 10, 2, 38, 12, 4, 2, 8, 14, 6, 2, 8, 10, 22]
private theorem checkBlk_ok_73 : checkBlk 1170 jBlk_73 = true := by decide +kernel
private def jBlk_74 : List ℕ := [14, 6, 6, 2, 24, 42, 14, 14, 14, 2, 18, 22, 10, 2, 2, 14]
private theorem checkBlk_ok_74 : checkBlk 1186 jBlk_74 = true := by decide +kernel
private def jBlk_75 : List ℕ := [6, 2, 4, 4, 4, 16, 66, 6, 4, 4, 10, 12, 2, 4, 10, 2]
private theorem checkBlk_ok_75 : checkBlk 1202 jBlk_75 = true := by decide +kernel
private def jBlk_76 : List ℕ := [2, 6, 2, 2, 10, 12, 2, 10, 18, 6, 62, 24, 2, 2, 4, 20]
private theorem checkBlk_ok_76 : checkBlk 1218 jBlk_76 = true := by decide +kernel
private def jBlk_77 : List ℕ := [2, 22, 2, 16, 18, 20, 10, 18, 2, 2, 6, 4, 2, 4, 4, 2]
private theorem checkBlk_ok_77 : checkBlk 1234 jBlk_77 = true := by decide +kernel
private def jBlk_78 : List ℕ := [2, 4, 36, 18, 6, 2, 2, 6, 14, 8, 12, 10, 12, 14, 2, 4]
private theorem checkBlk_ok_78 : checkBlk 1250 jBlk_78 = true := by decide +kernel
private def jBlk_79 : List ℕ := [2, 8, 16, 8, 2, 10, 2, 4, 2, 6, 26, 14, 6, 12, 58, 2]
private theorem checkBlk_ok_79 : checkBlk 1266 jBlk_79 = true := by decide +kernel
private def jBlk_80 : List ℕ := [8, 12, 12, 8, 2, 2, 2, 8, 2, 20, 10, 6, 6, 38, 2, 42]
private theorem checkBlk_ok_80 : checkBlk 1282 jBlk_80 = true := by decide +kernel
private def jBlk_81 : List ℕ := [4, 4, 12, 24, 10, 10, 10, 14, 16, 2, 50, 22, 10, 30, 54, 4]
private theorem checkBlk_ok_81 : checkBlk 1298 jBlk_81 = true := by decide +kernel
private def jBlk_82 : List ℕ := [2, 2, 12, 2, 72, 2, 8, 2, 2, 2, 12, 6, 16, 32, 2, 20]
private theorem checkBlk_ok_82 : checkBlk 1314 jBlk_82 = true := by decide +kernel
private def jBlk_83 : List ℕ := [12, 8, 8, 2, 2, 6, 2, 2, 4, 4, 12, 4, 2, 2, 16, 16]
private theorem checkBlk_ok_83 : checkBlk 1330 jBlk_83 = true := by decide +kernel
private def jBlk_84 : List ℕ := [8, 22, 2, 6, 18, 12, 2, 6, 4, 2, 2, 2, 28, 8, 24, 2]
private theorem checkBlk_ok_84 : checkBlk 1346 jBlk_84 = true := by decide +kernel
private def jBlk_85 : List ℕ := [2, 2, 6, 10, 14, 14, 74, 6, 2, 4, 2, 10, 6, 14, 4, 18]
private theorem checkBlk_ok_85 : checkBlk 1362 jBlk_85 = true := by decide +kernel
private def jBlk_86 : List ℕ := [20, 14, 2, 2, 14, 18, 2, 10, 20, 24, 8, 2, 2, 8, 4, 2]
private theorem checkBlk_ok_86 : checkBlk 1378 jBlk_86 = true := by decide +kernel
private def jBlk_87 : List ℕ := [4, 2, 20, 2, 18, 2, 12, 8, 12, 4, 2, 2, 2, 6, 4, 16]
private theorem checkBlk_ok_87 : checkBlk 1394 jBlk_87 = true := by decide +kernel
private def jBlk_88 : List ℕ := [2, 12, 2, 10, 20, 8, 6, 12, 2, 46, 2, 12, 12, 2, 2, 30]
private theorem checkBlk_ok_88 : checkBlk 1410 jBlk_88 = true := by decide +kernel
private def jBlk_89 : List ℕ := [4, 10, 8, 2, 12, 6, 4, 4, 10, 6, 2, 4, 6, 12, 4, 20]
private theorem checkBlk_ok_89 : checkBlk 1426 jBlk_89 = true := by decide +kernel
private def jBlk_90 : List ℕ := [4, 4, 8, 18, 32, 2, 20, 4, 10, 4, 2, 12, 32, 14, 2, 4]
private theorem checkBlk_ok_90 : checkBlk 1442 jBlk_90 = true := by decide +kernel
private def jBlk_91 : List ℕ := [10, 2, 12, 4, 2, 4, 4, 4, 2, 24, 2, 4, 2, 2, 2, 6]
private theorem checkBlk_ok_91 : checkBlk 1458 jBlk_91 = true := by decide +kernel
private def jBlk_92 : List ℕ := [6, 2, 8, 2, 4, 6, 2, 2, 2, 2, 20, 12, 2, 30, 28, 2]
private theorem checkBlk_ok_92 : checkBlk 1474 jBlk_92 = true := by decide +kernel
private def jBlk_93 : List ℕ := [4, 8, 14, 14, 2, 10, 10, 4, 2, 10, 10, 6, 2, 14, 6, 6]
private theorem checkBlk_ok_93 : checkBlk 1490 jBlk_93 = true := by decide +kernel
private def jBlk_94 : List ℕ := [8, 10, 10, 16, 2, 28, 4, 6, 14, 18, 6, 4, 2, 6, 12, 66]
private theorem checkBlk_ok_94 : checkBlk 1506 jBlk_94 = true := by decide +kernel
private def jBlk_95 : List ℕ := [2, 28, 8, 20, 2, 6, 6, 2, 4, 4, 10, 20, 34, 8, 2, 4]
private theorem checkBlk_ok_95 : checkBlk 1522 jBlk_95 = true := by decide +kernel
private def jBlk_96 : List ℕ := [12, 2, 4, 2, 54, 6, 10, 4, 8, 16, 20, 10, 22, 2, 4, 2]
private theorem checkBlk_ok_96 : checkBlk 1538 jBlk_96 = true := by decide +kernel
private def jBlk_97 : List ℕ := [2, 4, 22, 16, 12, 4, 12, 12, 18, 8, 28, 28, 30, 22, 2, 8]
private theorem checkBlk_ok_97 : checkBlk 1554 jBlk_97 = true := by decide +kernel
private def jBlk_98 : List ℕ := [4, 14, 2, 6, 8, 2, 2, 6, 8, 30, 20, 22, 28, 2, 4, 6]
private theorem checkBlk_ok_98 : checkBlk 1570 jBlk_98 = true := by decide +kernel
private def jBlk_99 : List ℕ := [4, 2, 4, 2, 32, 14, 38, 18, 4, 4, 12, 8, 8, 2, 22, 2]
private theorem checkBlk_ok_99 : checkBlk 1586 jBlk_99 = true := by decide +kernel
private def jBlk_100 : List ℕ := [4, 4, 10, 28, 2, 10, 10, 2, 2, 6, 2, 4, 14, 14, 4, 2]
private theorem checkBlk_ok_100 : checkBlk 1602 jBlk_100 = true := by decide +kernel
private def jBlk_101 : List ℕ := [16, 58, 2, 4, 2, 2, 12, 10, 2, 8, 14, 10, 6, 2, 4, 10]
private theorem checkBlk_ok_101 : checkBlk 1618 jBlk_101 = true := by decide +kernel
private def jBlk_102 : List ℕ := [6, 2, 8, 60, 4, 2, 6, 4, 16, 2, 4, 30, 20, 18, 30, 4]
private theorem checkBlk_ok_102 : checkBlk 1634 jBlk_102 = true := by decide +kernel
private def jBlk_103 : List ℕ := [2, 2, 4, 10, 2, 14, 2, 6, 4, 2, 2, 40, 4, 4, 2, 14]
private theorem checkBlk_ok_103 : checkBlk 1650 jBlk_103 = true := by decide +kernel
private def jBlk_104 : List ℕ := [4, 2, 30, 2, 10, 4, 8, 6, 10, 2, 18, 4, 16, 22, 18, 8]
private theorem checkBlk_ok_104 : checkBlk 1666 jBlk_104 = true := by decide +kernel
private def jBlk_105 : List ℕ := [6, 10, 4, 2, 6, 2, 22, 8, 2, 8, 4, 2, 28, 70, 14, 18]
private theorem checkBlk_ok_105 : checkBlk 1682 jBlk_105 = true := by decide +kernel
private def jBlk_106 : List ℕ := [16, 26, 6, 18, 26, 2, 14, 14, 6, 2, 26, 4, 28, 8, 8, 4]
private theorem checkBlk_ok_106 : checkBlk 1698 jBlk_106 = true := by decide +kernel
private def jBlk_107 : List ℕ := [2, 22, 4, 50, 30, 6, 4, 4, 2, 14, 2, 8, 26, 4, 4, 18]
private theorem checkBlk_ok_107 : checkBlk 1714 jBlk_107 = true := by decide +kernel
private def jBlk_108 : List ℕ := [2, 18, 18, 4, 4, 4, 12, 6, 6, 2, 30, 4, 2, 6, 4, 2]
private theorem checkBlk_ok_108 : checkBlk 1730 jBlk_108 = true := by decide +kernel
private def jBlk_109 : List ℕ := [12, 2, 4, 8, 8, 8, 6, 32, 2, 4, 2, 2, 6, 24, 14, 8]
private theorem checkBlk_ok_109 : checkBlk 1746 jBlk_109 = true := by decide +kernel
private def jBlk_110 : List ℕ := [2, 12, 22, 10, 2, 42, 2, 16, 84, 10, 10, 12, 2, 4, 6, 6]
private theorem checkBlk_ok_110 : checkBlk 1762 jBlk_110 = true := by decide +kernel
private def jBlk_111 : List ℕ := [2, 10, 20, 2, 16, 4, 2, 4, 2, 4, 12, 32, 28, 24, 2, 14]
private theorem checkBlk_ok_111 : checkBlk 1778 jBlk_111 = true := by decide +kernel
private def jBlk_112 : List ℕ := [34, 24, 2, 4, 2, 20, 36, 6, 12, 2, 2, 14, 14, 4, 6, 8]
private theorem checkBlk_ok_112 : checkBlk 1794 jBlk_112 = true := by decide +kernel
private def jBlk_113 : List ℕ := [20, 12, 10, 4, 2, 4, 2, 4, 16, 4, 14, 16, 14, 2, 4, 4]
private theorem checkBlk_ok_113 : checkBlk 1810 jBlk_113 = true := by decide +kernel
private def jBlk_114 : List ℕ := [12, 2, 6, 6, 2, 24, 4, 6, 4, 6, 58, 34, 8, 14, 16, 22]
private theorem checkBlk_ok_114 : checkBlk 1826 jBlk_114 = true := by decide +kernel
private def jBlk_115 : List ℕ := [2, 24, 6, 6, 12, 36, 4, 30, 10, 8, 2, 42, 8, 16, 10, 18]
private theorem checkBlk_ok_115 : checkBlk 1842 jBlk_115 = true := by decide +kernel
private def jBlk_116 : List ℕ := [2, 2, 14, 2, 56, 36, 4, 68, 28, 32, 4, 6, 4, 72, 10, 4]
private theorem checkBlk_ok_116 : checkBlk 1858 jBlk_116 = true := by decide +kernel
private def jBlk_117 : List ℕ := [12, 24, 2, 2, 24, 2, 2, 4, 12, 6, 8, 14, 12, 30, 34, 2]
private theorem checkBlk_ok_117 : checkBlk 1874 jBlk_117 = true := by decide +kernel
private def jBlk_118 : List ℕ := [8, 14, 4, 24, 2, 2, 8, 4, 10, 10, 22, 20, 42, 16, 12, 6]
private theorem checkBlk_ok_118 : checkBlk 1890 jBlk_118 = true := by decide +kernel
private def jBlk_119 : List ℕ := [2, 2, 32, 4, 2, 4, 14, 2, 18, 28, 12, 14, 2, 6, 6, 2]
private theorem checkBlk_ok_119 : checkBlk 1906 jBlk_119 = true := by decide +kernel
private def jBlk_120 : List ℕ := [8, 10, 4, 30, 8, 2, 8, 2, 14, 8, 4, 4, 2, 6, 24, 6]
private theorem checkBlk_ok_120 : checkBlk 1922 jBlk_120 = true := by decide +kernel
private def jBlk_121 : List ℕ := [24, 24, 12, 6, 8, 8, 2, 26, 2, 4, 2, 66, 6, 6, 8, 18]
private theorem checkBlk_ok_121 : checkBlk 1938 jBlk_121 = true := by decide +kernel
private def jBlk_122 : List ℕ := [6, 4, 4, 14, 2, 18, 8, 22, 16, 2, 4, 4, 14, 22, 10, 18]
private theorem checkBlk_ok_122 : checkBlk 1954 jBlk_122 = true := by decide +kernel
private def jBlk_123 : List ℕ := [8, 4, 4, 36, 2, 10, 2, 4, 6, 2, 2, 4, 6, 4, 2, 2]
private theorem checkBlk_ok_123 : checkBlk 1970 jBlk_123 = true := by decide +kernel
private def jBlk_124 : List ℕ := [4, 2, 4, 18, 20, 18, 18, 6, 10, 10, 2, 38, 8, 2, 40, 4]
private theorem checkBlk_ok_124 : checkBlk 1986 jBlk_124 = true := by decide +kernel
private def jBlk_125 : List ℕ := [2, 12, 2, 2, 28, 12, 6, 2, 30, 8, 6, 6, 28, 26, 22, 2]
private theorem checkBlk_ok_125 : checkBlk 2002 jBlk_125 = true := by decide +kernel
private def jBlk_126 : List ℕ := [2, 20, 4, 2, 2, 2, 6, 18, 30, 2, 20, 36, 8, 14, 20, 44]
private theorem checkBlk_ok_126 : checkBlk 2018 jBlk_126 = true := by decide +kernel
private def jBlk_127 : List ℕ := [26, 2, 12, 6, 2, 50, 16, 32, 4, 6, 4, 4, 2, 2, 8, 16]
private theorem checkBlk_ok_127 : checkBlk 2034 jBlk_127 = true := by decide +kernel
private def jBlk_128 : List ℕ := [10, 10, 14, 10, 8, 4, 2, 2, 4, 6, 2, 10, 42, 12, 6, 8]
private theorem checkBlk_ok_128 : checkBlk 2050 jBlk_128 = true := by decide +kernel
private def jBlk_129 : List ℕ := [4, 4, 16, 2, 4, 8, 10, 14, 8, 6, 24, 2, 6, 4, 16, 6]
private theorem checkBlk_ok_129 : checkBlk 2066 jBlk_129 = true := by decide +kernel
private def jBlk_130 : List ℕ := [14, 2, 2, 12, 2, 32, 14, 4, 8, 2, 10, 6, 2, 18, 8, 2]
private theorem checkBlk_ok_130 : checkBlk 2082 jBlk_130 = true := by decide +kernel
private def jBlk_131 : List ℕ := [4, 2, 8, 8, 2, 8, 2, 34, 2, 2, 24, 4, 8, 8, 14, 8]
private theorem checkBlk_ok_131 : checkBlk 2098 jBlk_131 = true := by decide +kernel
private def jBlk_132 : List ℕ := [2, 2, 4, 2, 42, 6, 34, 2, 4, 30, 2, 2, 12, 8, 2, 12]
private theorem checkBlk_ok_132 : checkBlk 2114 jBlk_132 = true := by decide +kernel
private def jBlk_133 : List ℕ := [8, 8, 4, 22, 2, 6, 10, 4, 18, 4, 30, 2, 36, 4, 20, 2]
private theorem checkBlk_ok_133 : checkBlk 2130 jBlk_133 = true := by decide +kernel
private def jBlk_134 : List ℕ := [2, 36, 2, 12, 12, 22, 18, 14, 4, 2, 42, 20, 2, 30, 2, 22]
private theorem checkBlk_ok_134 : checkBlk 2146 jBlk_134 = true := by decide +kernel
private def jBlk_135 : List ℕ := [32, 14, 2, 8, 2, 2, 14, 40, 4, 2, 4, 8, 24, 20, 2, 2]
private theorem checkBlk_ok_135 : checkBlk 2162 jBlk_135 = true := by decide +kernel
private def jBlk_136 : List ℕ := [2, 10, 12, 12, 16, 4, 24, 10, 14, 2, 22, 2, 6, 8, 6, 22]
private theorem checkBlk_ok_136 : checkBlk 2178 jBlk_136 = true := by decide +kernel
private def jBlk_137 : List ℕ := [12, 2, 4, 6, 2, 14, 14, 2, 4, 10, 10, 2, 6, 2, 6, 2]
private theorem checkBlk_ok_137 : checkBlk 2194 jBlk_137 = true := by decide +kernel
private def jBlk_138 : List ℕ := [2, 8, 6, 26, 6, 4, 2, 8, 20, 42, 28, 20, 4, 2, 4, 38]
private theorem checkBlk_ok_138 : checkBlk 2210 jBlk_138 = true := by decide +kernel
private def jBlk_139 : List ℕ := [6, 14, 2, 54, 2, 4, 28, 52, 2, 12, 2, 2, 6, 18, 2, 4]
private theorem checkBlk_ok_139 : checkBlk 2226 jBlk_139 = true := by decide +kernel
private def jBlk_140 : List ℕ := [2, 28, 2, 34, 6, 2, 2, 2, 32, 2, 2, 6, 6, 10, 14, 18]
private theorem checkBlk_ok_140 : checkBlk 2242 jBlk_140 = true := by decide +kernel
private def jBlk_141 : List ℕ := [38, 10, 6, 20, 2, 4, 2, 8, 10, 12, 2, 2, 34, 2, 14, 10]
private theorem checkBlk_ok_141 : checkBlk 2258 jBlk_141 = true := by decide +kernel
private def jBlk_142 : List ℕ := [12, 2, 2, 6, 28, 10, 22, 2, 16, 6, 12, 44, 6, 12, 18, 20]
private theorem checkBlk_ok_142 : checkBlk 2274 jBlk_142 = true := by decide +kernel
private def jBlk_143 : List ℕ := [8, 2, 24, 4, 26, 4, 6, 2, 32, 4, 2, 8, 36, 26, 2, 6]
private theorem checkBlk_ok_143 : checkBlk 2290 jBlk_143 = true := by decide +kernel
private def jBlk_144 : List ℕ := [4, 4, 6, 2, 8, 4, 8, 8, 2, 8, 4, 6, 26, 26, 2, 12]
private theorem checkBlk_ok_144 : checkBlk 2306 jBlk_144 = true := by decide +kernel
private def jBlk_145 : List ℕ := [20, 32, 8, 2, 4, 12, 24, 6, 8, 2, 16, 2, 4, 10, 4, 12]
private theorem checkBlk_ok_145 : checkBlk 2322 jBlk_145 = true := by decide +kernel
private def jBlk_146 : List ℕ := [4, 16, 6, 2, 10, 10, 34, 24, 16, 6, 24, 2, 4, 2, 16, 2]
private theorem checkBlk_ok_146 : checkBlk 2338 jBlk_146 = true := by decide +kernel
private def jBlk_147 : List ℕ := [2, 18, 4, 8, 2, 2, 2, 14, 12, 10, 10, 10, 2, 2, 2, 20]
private theorem checkBlk_ok_147 : checkBlk 2354 jBlk_147 = true := by decide +kernel
private def jBlk_148 : List ℕ := [24, 24, 8, 46, 12, 2, 8, 8, 18, 4, 8, 4, 6, 24, 18, 42]
private theorem checkBlk_ok_148 : checkBlk 2370 jBlk_148 = true := by decide +kernel
private def jBlk_149 : List ℕ := [10, 2, 20, 2, 2, 4, 14, 2, 2, 6, 6, 38, 16, 8, 10, 2]
private theorem checkBlk_ok_149 : checkBlk 2386 jBlk_149 = true := by decide +kernel
private def jBlk_150 : List ℕ := [2, 2, 4, 28, 4, 2, 2, 8, 32, 20, 2, 4, 34, 12, 4, 14]
private theorem checkBlk_ok_150 : checkBlk 2402 jBlk_150 = true := by decide +kernel
private def jBlk_151 : List ℕ := [2, 26, 2, 4, 2, 24, 10, 10, 16, 2, 4, 4, 2, 6, 4, 4]
private theorem checkBlk_ok_151 : checkBlk 2418 jBlk_151 = true := by decide +kernel
private def jBlk_152 : List ℕ := [14, 6, 12, 2, 40, 2, 10, 26, 4, 18, 2, 4, 4, 2, 6, 6]
private theorem checkBlk_ok_152 : checkBlk 2434 jBlk_152 = true := by decide +kernel
private def jBlk_153 : List ℕ := [4, 4, 2, 4, 10, 8, 4, 26, 52, 2, 2, 10, 2, 2, 8, 30]
private theorem checkBlk_ok_153 : checkBlk 2450 jBlk_153 = true := by decide +kernel
private def jBlk_154 : List ℕ := [56, 12, 2, 12, 2, 16, 4, 18, 12, 6, 16, 8, 2, 10, 2, 10]
private theorem checkBlk_ok_154 : checkBlk 2466 jBlk_154 = true := by decide +kernel
private def jBlk_155 : List ℕ := [6, 12, 66, 2, 4, 24, 30, 2, 6, 4, 14, 22, 10, 2, 10, 14]
private theorem checkBlk_ok_155 : checkBlk 2482 jBlk_155 = true := by decide +kernel
private def jBlk_156 : List ℕ := [2, 2, 16, 26, 4, 24, 6, 6, 2, 2, 16, 10, 10, 6, 6, 2]
private theorem checkBlk_ok_156 : checkBlk 2498 jBlk_156 = true := by decide +kernel
private def jBlk_157 : List ℕ := [4, 2, 36, 8, 4, 28, 14, 14, 12, 4, 14, 2, 10, 2, 4, 10]
private theorem checkBlk_ok_157 : checkBlk 2514 jBlk_157 = true := by decide +kernel
private def jBlk_158 : List ℕ := [4, 2, 26, 8, 18, 26, 2, 16, 4, 2, 22, 16, 2, 10, 2, 4]
private theorem checkBlk_ok_158 : checkBlk 2530 jBlk_158 = true := by decide +kernel
private def jBlk_159 : List ℕ := [2, 6, 12, 26, 8, 12, 12, 32, 14, 16, 8, 12, 2, 64, 6, 8]
private theorem checkBlk_ok_159 : checkBlk 2546 jBlk_159 = true := by decide +kernel
private def jBlk_160 : List ℕ := [8, 2, 4, 14, 12, 2, 6, 4, 8, 4, 2, 8, 2, 4, 6, 2]
private theorem checkBlk_ok_160 : checkBlk 2562 jBlk_160 = true := by decide +kernel
private def jBlk_161 : List ℕ := [4, 2, 10, 24, 30, 6, 20, 16, 2, 4, 14, 6, 4, 14, 16, 40]
private theorem checkBlk_ok_161 : checkBlk 2578 jBlk_161 = true := by decide +kernel
private def jBlk_162 : List ℕ := [4, 36, 46, 12, 6, 4, 2, 2, 10, 12, 42, 10, 6, 2, 8, 24]
private theorem checkBlk_ok_162 : checkBlk 2594 jBlk_162 = true := by decide +kernel
private def jBlk_163 : List ℕ := [66, 10, 2, 2, 6, 2, 14, 2, 10, 26, 2, 6, 4, 10, 24, 10]
private theorem checkBlk_ok_163 : checkBlk 2610 jBlk_163 = true := by decide +kernel
private def jBlk_164 : List ℕ := [22, 10, 28, 4, 2, 10, 8, 10, 12, 6, 12, 14, 16, 8, 14, 14]
private theorem checkBlk_ok_164 : checkBlk 2626 jBlk_164 = true := by decide +kernel
private def jBlk_165 : List ℕ := [24, 2, 14, 4, 2, 2, 6, 52, 10, 18, 18, 6, 6, 6, 4, 12]
private theorem checkBlk_ok_165 : checkBlk 2642 jBlk_165 = true := by decide +kernel
private def jBlk_166 : List ℕ := [48, 12, 14, 2, 16, 66, 72, 8, 10, 44, 34, 4, 6, 20, 16, 4]
private theorem checkBlk_ok_166 : checkBlk 2658 jBlk_166 = true := by decide +kernel
private def jBlk_167 : List ℕ := [4, 4, 34, 26, 6, 10, 2, 2, 20, 2, 12, 8, 8, 2, 28, 2]
private theorem checkBlk_ok_167 : checkBlk 2674 jBlk_167 = true := by decide +kernel
private def jBlk_168 : List ℕ := [28, 6, 4, 4, 4, 2, 22, 8, 18, 4, 14, 16, 20, 8, 36, 26]
private theorem checkBlk_ok_168 : checkBlk 2690 jBlk_168 = true := by decide +kernel
private def jBlk_169 : List ℕ := [20, 22, 6, 4, 4, 32, 4, 4, 2, 2, 6, 36, 2, 10, 24, 2]
private theorem checkBlk_ok_169 : checkBlk 2706 jBlk_169 = true := by decide +kernel
private def jBlk_170 : List ℕ := [6, 2, 50, 12, 12, 10, 36, 6, 68, 2, 8, 8, 2, 2, 4, 8]
private theorem checkBlk_ok_170 : checkBlk 2722 jBlk_170 = true := by decide +kernel
private def jBlk_171 : List ℕ := [8, 14, 2, 2, 4, 8, 18, 14, 2, 2, 32, 6, 2, 14, 6, 2]
private theorem checkBlk_ok_171 : checkBlk 2738 jBlk_171 = true := by decide +kernel
private def jBlk_172 : List ℕ := [14, 2, 10, 22, 60, 2, 6, 4, 12, 14, 24, 16, 26, 18, 2, 2]
private theorem checkBlk_ok_172 : checkBlk 2754 jBlk_172 = true := by decide +kernel
private def jBlk_173 : List ℕ := [24, 20, 20, 6, 28, 10, 6, 4, 50, 2, 48, 48, 26, 54, 24, 2]
private theorem checkBlk_ok_173 : checkBlk 2770 jBlk_173 = true := by decide +kernel
private def jBlk_174 : List ℕ := [26, 2, 4, 28, 44, 10, 4, 2, 14, 2, 2, 14, 10, 16, 12, 6]
private theorem checkBlk_ok_174 : checkBlk 2786 jBlk_174 = true := by decide +kernel
private def jBlk_175 : List ℕ := [14, 2, 14, 6, 8, 4, 6, 4, 2, 2, 22, 4, 24, 2, 2, 8]
private theorem checkBlk_ok_175 : checkBlk 2802 jBlk_175 = true := by decide +kernel
private def jBlk_176 : List ℕ := [8, 34, 18, 54, 16, 36, 18, 12, 18, 4, 6, 6, 6, 36, 16, 2]
private theorem checkBlk_ok_176 : checkBlk 2818 jBlk_176 = true := by decide +kernel
private def jBlk_177 : List ℕ := [2, 34, 10, 2, 18, 4, 8, 12, 2, 12, 12, 6, 2, 4, 10, 24]
private theorem checkBlk_ok_177 : checkBlk 2834 jBlk_177 = true := by decide +kernel
private def jBlk_178 : List ℕ := [6, 4, 10, 2, 16, 40, 12, 2, 36, 4, 2, 2, 14, 2, 4, 6]
private theorem checkBlk_ok_178 : checkBlk 2850 jBlk_178 = true := by decide +kernel
private def jBlk_179 : List ℕ := [10, 20, 22, 22, 2, 4, 28, 6, 8, 4, 6, 2, 12, 24, 46, 12]
private theorem checkBlk_ok_179 : checkBlk 2866 jBlk_179 = true := by decide +kernel
private def jBlk_180 : List ℕ := [4, 12, 2, 2, 6, 6, 2, 2, 2, 30, 6, 12, 2, 14, 2, 12]
private theorem checkBlk_ok_180 : checkBlk 2882 jBlk_180 = true := by decide +kernel
private def jBlk_181 : List ℕ := [28, 2, 10, 28, 20, 10, 20, 10, 4, 4, 8, 2, 8, 16, 12, 6]
private theorem checkBlk_ok_181 : checkBlk 2898 jBlk_181 = true := by decide +kernel
private def jBlk_182 : List ℕ := [2, 2, 2, 24, 14, 4, 20, 2, 18, 8, 2, 4, 2, 6, 10, 8]
private theorem checkBlk_ok_182 : checkBlk 2914 jBlk_182 = true := by decide +kernel
private def jBlk_183 : List ℕ := [2, 16, 2, 2, 38, 18, 24, 24, 2, 32, 10, 8, 10, 20, 24, 26]
private theorem checkBlk_ok_183 : checkBlk 2930 jBlk_183 = true := by decide +kernel
private def jBlk_184 : List ℕ := [14, 8, 2, 4, 2, 12, 2, 4, 18, 4, 20, 4, 2, 12, 28, 4]
private theorem checkBlk_ok_184 : checkBlk 2946 jBlk_184 = true := by decide +kernel
private def jBlk_185 : List ℕ := [24, 4, 46, 74, 32, 2, 32, 16, 12, 10, 14, 12, 14, 2, 4, 6]
private theorem checkBlk_ok_185 : checkBlk 2962 jBlk_185 = true := by decide +kernel
private def jBlk_186 : List ℕ := [22, 8, 8, 2, 8, 8, 6, 10, 24, 12, 36, 12, 20, 32, 10, 4]
private theorem checkBlk_ok_186 : checkBlk 2978 jBlk_186 = true := by decide +kernel
private def jBlk_187 : List ℕ := [26, 2, 54, 16, 2, 30, 4]
private theorem checkBlk_ok_187 : checkBlk 2994 jBlk_187 = true := by decide +kernel

end OEIS_A085105_H1

theorem OMA.solution : OMA.R_oeis_a085105_R1.H1 := by
  intro n hn1 hn2 hne3
  by_cases h_0_187 : n ≤ 1505
  · by_cases h_0_93 : n ≤ 753
    · by_cases h_0_46 : n ≤ 385
      · by_cases h_0_23 : n ≤ 193
        · by_cases h_0_11 : n ≤ 97
          · by_cases h_0_5 : n ≤ 49
            · by_cases h_0_2 : n ≤ 33
              · by_cases h_0_1 : n ≤ 17
                · have hlen : n - 2 < OEIS_A085105_H1.jBlk_0.length := by
                    change n - 2 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2 _ OEIS_A085105_H1.checkBlk_ok_0 (n - 2) hlen
                  rw [show 2 + (n - 2) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 18 < OEIS_A085105_H1.jBlk_1.length := by
                    change n - 18 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 18 _ OEIS_A085105_H1.checkBlk_ok_1 (n - 18) hlen
                  rw [show 18 + (n - 18) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 34 < OEIS_A085105_H1.jBlk_2.length := by
                  change n - 34 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 34 _ OEIS_A085105_H1.checkBlk_ok_2 (n - 34) hlen
                rw [show 34 + (n - 34) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
            · by_cases h_3_5 : n ≤ 81
              · by_cases h_3_4 : n ≤ 65
                · have hlen : n - 50 < OEIS_A085105_H1.jBlk_3.length := by
                    change n - 50 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 50 _ OEIS_A085105_H1.checkBlk_ok_3 (n - 50) hlen
                  rw [show 50 + (n - 50) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 66 < OEIS_A085105_H1.jBlk_4.length := by
                    change n - 66 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 66 _ OEIS_A085105_H1.checkBlk_ok_4 (n - 66) hlen
                  rw [show 66 + (n - 66) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 82 < OEIS_A085105_H1.jBlk_5.length := by
                  change n - 82 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 82 _ OEIS_A085105_H1.checkBlk_ok_5 (n - 82) hlen
                rw [show 82 + (n - 82) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
          · by_cases h_6_11 : n ≤ 145
            · by_cases h_6_8 : n ≤ 129
              · by_cases h_6_7 : n ≤ 113
                · have hlen : n - 98 < OEIS_A085105_H1.jBlk_6.length := by
                    change n - 98 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 98 _ OEIS_A085105_H1.checkBlk_ok_6 (n - 98) hlen
                  rw [show 98 + (n - 98) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 114 < OEIS_A085105_H1.jBlk_7.length := by
                    change n - 114 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 114 _ OEIS_A085105_H1.checkBlk_ok_7 (n - 114) hlen
                  rw [show 114 + (n - 114) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 130 < OEIS_A085105_H1.jBlk_8.length := by
                  change n - 130 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 130 _ OEIS_A085105_H1.checkBlk_ok_8 (n - 130) hlen
                rw [show 130 + (n - 130) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
            · by_cases h_9_11 : n ≤ 177
              · by_cases h_9_10 : n ≤ 161
                · have hlen : n - 146 < OEIS_A085105_H1.jBlk_9.length := by
                    change n - 146 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 146 _ OEIS_A085105_H1.checkBlk_ok_9 (n - 146) hlen
                  rw [show 146 + (n - 146) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 162 < OEIS_A085105_H1.jBlk_10.length := by
                    change n - 162 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 162 _ OEIS_A085105_H1.checkBlk_ok_10 (n - 162) hlen
                  rw [show 162 + (n - 162) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 178 < OEIS_A085105_H1.jBlk_11.length := by
                  change n - 178 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 178 _ OEIS_A085105_H1.checkBlk_ok_11 (n - 178) hlen
                rw [show 178 + (n - 178) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
        · by_cases h_12_23 : n ≤ 289
          · by_cases h_12_17 : n ≤ 241
            · by_cases h_12_14 : n ≤ 225
              · by_cases h_12_13 : n ≤ 209
                · have hlen : n - 194 < OEIS_A085105_H1.jBlk_12.length := by
                    change n - 194 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 194 _ OEIS_A085105_H1.checkBlk_ok_12 (n - 194) hlen
                  rw [show 194 + (n - 194) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 210 < OEIS_A085105_H1.jBlk_13.length := by
                    change n - 210 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 210 _ OEIS_A085105_H1.checkBlk_ok_13 (n - 210) hlen
                  rw [show 210 + (n - 210) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 226 < OEIS_A085105_H1.jBlk_14.length := by
                  change n - 226 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 226 _ OEIS_A085105_H1.checkBlk_ok_14 (n - 226) hlen
                rw [show 226 + (n - 226) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
            · by_cases h_15_17 : n ≤ 273
              · by_cases h_15_16 : n ≤ 257
                · have hlen : n - 242 < OEIS_A085105_H1.jBlk_15.length := by
                    change n - 242 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 242 _ OEIS_A085105_H1.checkBlk_ok_15 (n - 242) hlen
                  rw [show 242 + (n - 242) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 258 < OEIS_A085105_H1.jBlk_16.length := by
                    change n - 258 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 258 _ OEIS_A085105_H1.checkBlk_ok_16 (n - 258) hlen
                  rw [show 258 + (n - 258) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 274 < OEIS_A085105_H1.jBlk_17.length := by
                  change n - 274 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 274 _ OEIS_A085105_H1.checkBlk_ok_17 (n - 274) hlen
                rw [show 274 + (n - 274) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
          · by_cases h_18_23 : n ≤ 337
            · by_cases h_18_20 : n ≤ 321
              · by_cases h_18_19 : n ≤ 305
                · have hlen : n - 290 < OEIS_A085105_H1.jBlk_18.length := by
                    change n - 290 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 290 _ OEIS_A085105_H1.checkBlk_ok_18 (n - 290) hlen
                  rw [show 290 + (n - 290) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 306 < OEIS_A085105_H1.jBlk_19.length := by
                    change n - 306 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 306 _ OEIS_A085105_H1.checkBlk_ok_19 (n - 306) hlen
                  rw [show 306 + (n - 306) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 322 < OEIS_A085105_H1.jBlk_20.length := by
                  change n - 322 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 322 _ OEIS_A085105_H1.checkBlk_ok_20 (n - 322) hlen
                rw [show 322 + (n - 322) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
            · by_cases h_21_23 : n ≤ 369
              · by_cases h_21_22 : n ≤ 353
                · have hlen : n - 338 < OEIS_A085105_H1.jBlk_21.length := by
                    change n - 338 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 338 _ OEIS_A085105_H1.checkBlk_ok_21 (n - 338) hlen
                  rw [show 338 + (n - 338) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 354 < OEIS_A085105_H1.jBlk_22.length := by
                    change n - 354 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 354 _ OEIS_A085105_H1.checkBlk_ok_22 (n - 354) hlen
                  rw [show 354 + (n - 354) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 370 < OEIS_A085105_H1.jBlk_23.length := by
                  change n - 370 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 370 _ OEIS_A085105_H1.checkBlk_ok_23 (n - 370) hlen
                rw [show 370 + (n - 370) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
      · by_cases h_24_46 : n ≤ 577
        · by_cases h_24_35 : n ≤ 481
          · by_cases h_24_29 : n ≤ 433
            · by_cases h_24_26 : n ≤ 417
              · by_cases h_24_25 : n ≤ 401
                · have hlen : n - 386 < OEIS_A085105_H1.jBlk_24.length := by
                    change n - 386 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 386 _ OEIS_A085105_H1.checkBlk_ok_24 (n - 386) hlen
                  rw [show 386 + (n - 386) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 402 < OEIS_A085105_H1.jBlk_25.length := by
                    change n - 402 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 402 _ OEIS_A085105_H1.checkBlk_ok_25 (n - 402) hlen
                  rw [show 402 + (n - 402) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 418 < OEIS_A085105_H1.jBlk_26.length := by
                  change n - 418 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 418 _ OEIS_A085105_H1.checkBlk_ok_26 (n - 418) hlen
                rw [show 418 + (n - 418) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
            · by_cases h_27_29 : n ≤ 465
              · by_cases h_27_28 : n ≤ 449
                · have hlen : n - 434 < OEIS_A085105_H1.jBlk_27.length := by
                    change n - 434 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 434 _ OEIS_A085105_H1.checkBlk_ok_27 (n - 434) hlen
                  rw [show 434 + (n - 434) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 450 < OEIS_A085105_H1.jBlk_28.length := by
                    change n - 450 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 450 _ OEIS_A085105_H1.checkBlk_ok_28 (n - 450) hlen
                  rw [show 450 + (n - 450) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 466 < OEIS_A085105_H1.jBlk_29.length := by
                  change n - 466 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 466 _ OEIS_A085105_H1.checkBlk_ok_29 (n - 466) hlen
                rw [show 466 + (n - 466) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
          · by_cases h_30_35 : n ≤ 529
            · by_cases h_30_32 : n ≤ 513
              · by_cases h_30_31 : n ≤ 497
                · have hlen : n - 482 < OEIS_A085105_H1.jBlk_30.length := by
                    change n - 482 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 482 _ OEIS_A085105_H1.checkBlk_ok_30 (n - 482) hlen
                  rw [show 482 + (n - 482) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 498 < OEIS_A085105_H1.jBlk_31.length := by
                    change n - 498 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 498 _ OEIS_A085105_H1.checkBlk_ok_31 (n - 498) hlen
                  rw [show 498 + (n - 498) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 514 < OEIS_A085105_H1.jBlk_32.length := by
                  change n - 514 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 514 _ OEIS_A085105_H1.checkBlk_ok_32 (n - 514) hlen
                rw [show 514 + (n - 514) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
            · by_cases h_33_35 : n ≤ 561
              · by_cases h_33_34 : n ≤ 545
                · have hlen : n - 530 < OEIS_A085105_H1.jBlk_33.length := by
                    change n - 530 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 530 _ OEIS_A085105_H1.checkBlk_ok_33 (n - 530) hlen
                  rw [show 530 + (n - 530) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 546 < OEIS_A085105_H1.jBlk_34.length := by
                    change n - 546 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 546 _ OEIS_A085105_H1.checkBlk_ok_34 (n - 546) hlen
                  rw [show 546 + (n - 546) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 562 < OEIS_A085105_H1.jBlk_35.length := by
                  change n - 562 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 562 _ OEIS_A085105_H1.checkBlk_ok_35 (n - 562) hlen
                rw [show 562 + (n - 562) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
        · by_cases h_36_46 : n ≤ 673
          · by_cases h_36_41 : n ≤ 625
            · by_cases h_36_38 : n ≤ 609
              · by_cases h_36_37 : n ≤ 593
                · have hlen : n - 578 < OEIS_A085105_H1.jBlk_36.length := by
                    change n - 578 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 578 _ OEIS_A085105_H1.checkBlk_ok_36 (n - 578) hlen
                  rw [show 578 + (n - 578) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 594 < OEIS_A085105_H1.jBlk_37.length := by
                    change n - 594 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 594 _ OEIS_A085105_H1.checkBlk_ok_37 (n - 594) hlen
                  rw [show 594 + (n - 594) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 610 < OEIS_A085105_H1.jBlk_38.length := by
                  change n - 610 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 610 _ OEIS_A085105_H1.checkBlk_ok_38 (n - 610) hlen
                rw [show 610 + (n - 610) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
            · by_cases h_39_41 : n ≤ 657
              · by_cases h_39_40 : n ≤ 641
                · have hlen : n - 626 < OEIS_A085105_H1.jBlk_39.length := by
                    change n - 626 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 626 _ OEIS_A085105_H1.checkBlk_ok_39 (n - 626) hlen
                  rw [show 626 + (n - 626) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 642 < OEIS_A085105_H1.jBlk_40.length := by
                    change n - 642 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 642 _ OEIS_A085105_H1.checkBlk_ok_40 (n - 642) hlen
                  rw [show 642 + (n - 642) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 658 < OEIS_A085105_H1.jBlk_41.length := by
                  change n - 658 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 658 _ OEIS_A085105_H1.checkBlk_ok_41 (n - 658) hlen
                rw [show 658 + (n - 658) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
          · by_cases h_42_46 : n ≤ 721
            · by_cases h_42_44 : n ≤ 705
              · by_cases h_42_43 : n ≤ 689
                · have hlen : n - 674 < OEIS_A085105_H1.jBlk_42.length := by
                    change n - 674 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 674 _ OEIS_A085105_H1.checkBlk_ok_42 (n - 674) hlen
                  rw [show 674 + (n - 674) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 690 < OEIS_A085105_H1.jBlk_43.length := by
                    change n - 690 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 690 _ OEIS_A085105_H1.checkBlk_ok_43 (n - 690) hlen
                  rw [show 690 + (n - 690) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 706 < OEIS_A085105_H1.jBlk_44.length := by
                  change n - 706 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 706 _ OEIS_A085105_H1.checkBlk_ok_44 (n - 706) hlen
                rw [show 706 + (n - 706) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
            · by_cases h_45_46 : n ≤ 737
              · have hlen : n - 722 < OEIS_A085105_H1.jBlk_45.length := by
                  change n - 722 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 722 _ OEIS_A085105_H1.checkBlk_ok_45 (n - 722) hlen
                rw [show 722 + (n - 722) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 738 < OEIS_A085105_H1.jBlk_46.length := by
                  change n - 738 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 738 _ OEIS_A085105_H1.checkBlk_ok_46 (n - 738) hlen
                rw [show 738 + (n - 738) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
    · by_cases h_47_93 : n ≤ 1137
      · by_cases h_47_70 : n ≤ 945
        · by_cases h_47_58 : n ≤ 849
          · by_cases h_47_52 : n ≤ 801
            · by_cases h_47_49 : n ≤ 785
              · by_cases h_47_48 : n ≤ 769
                · have hlen : n - 754 < OEIS_A085105_H1.jBlk_47.length := by
                    change n - 754 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 754 _ OEIS_A085105_H1.checkBlk_ok_47 (n - 754) hlen
                  rw [show 754 + (n - 754) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 770 < OEIS_A085105_H1.jBlk_48.length := by
                    change n - 770 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 770 _ OEIS_A085105_H1.checkBlk_ok_48 (n - 770) hlen
                  rw [show 770 + (n - 770) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 786 < OEIS_A085105_H1.jBlk_49.length := by
                  change n - 786 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 786 _ OEIS_A085105_H1.checkBlk_ok_49 (n - 786) hlen
                rw [show 786 + (n - 786) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
            · by_cases h_50_52 : n ≤ 833
              · by_cases h_50_51 : n ≤ 817
                · have hlen : n - 802 < OEIS_A085105_H1.jBlk_50.length := by
                    change n - 802 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 802 _ OEIS_A085105_H1.checkBlk_ok_50 (n - 802) hlen
                  rw [show 802 + (n - 802) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 818 < OEIS_A085105_H1.jBlk_51.length := by
                    change n - 818 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 818 _ OEIS_A085105_H1.checkBlk_ok_51 (n - 818) hlen
                  rw [show 818 + (n - 818) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 834 < OEIS_A085105_H1.jBlk_52.length := by
                  change n - 834 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 834 _ OEIS_A085105_H1.checkBlk_ok_52 (n - 834) hlen
                rw [show 834 + (n - 834) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
          · by_cases h_53_58 : n ≤ 897
            · by_cases h_53_55 : n ≤ 881
              · by_cases h_53_54 : n ≤ 865
                · have hlen : n - 850 < OEIS_A085105_H1.jBlk_53.length := by
                    change n - 850 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 850 _ OEIS_A085105_H1.checkBlk_ok_53 (n - 850) hlen
                  rw [show 850 + (n - 850) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 866 < OEIS_A085105_H1.jBlk_54.length := by
                    change n - 866 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 866 _ OEIS_A085105_H1.checkBlk_ok_54 (n - 866) hlen
                  rw [show 866 + (n - 866) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 882 < OEIS_A085105_H1.jBlk_55.length := by
                  change n - 882 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 882 _ OEIS_A085105_H1.checkBlk_ok_55 (n - 882) hlen
                rw [show 882 + (n - 882) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
            · by_cases h_56_58 : n ≤ 929
              · by_cases h_56_57 : n ≤ 913
                · have hlen : n - 898 < OEIS_A085105_H1.jBlk_56.length := by
                    change n - 898 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 898 _ OEIS_A085105_H1.checkBlk_ok_56 (n - 898) hlen
                  rw [show 898 + (n - 898) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 914 < OEIS_A085105_H1.jBlk_57.length := by
                    change n - 914 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 914 _ OEIS_A085105_H1.checkBlk_ok_57 (n - 914) hlen
                  rw [show 914 + (n - 914) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 930 < OEIS_A085105_H1.jBlk_58.length := by
                  change n - 930 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 930 _ OEIS_A085105_H1.checkBlk_ok_58 (n - 930) hlen
                rw [show 930 + (n - 930) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
        · by_cases h_59_70 : n ≤ 1041
          · by_cases h_59_64 : n ≤ 993
            · by_cases h_59_61 : n ≤ 977
              · by_cases h_59_60 : n ≤ 961
                · have hlen : n - 946 < OEIS_A085105_H1.jBlk_59.length := by
                    change n - 946 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 946 _ OEIS_A085105_H1.checkBlk_ok_59 (n - 946) hlen
                  rw [show 946 + (n - 946) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 962 < OEIS_A085105_H1.jBlk_60.length := by
                    change n - 962 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 962 _ OEIS_A085105_H1.checkBlk_ok_60 (n - 962) hlen
                  rw [show 962 + (n - 962) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 978 < OEIS_A085105_H1.jBlk_61.length := by
                  change n - 978 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 978 _ OEIS_A085105_H1.checkBlk_ok_61 (n - 978) hlen
                rw [show 978 + (n - 978) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
            · by_cases h_62_64 : n ≤ 1025
              · by_cases h_62_63 : n ≤ 1009
                · have hlen : n - 994 < OEIS_A085105_H1.jBlk_62.length := by
                    change n - 994 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 994 _ OEIS_A085105_H1.checkBlk_ok_62 (n - 994) hlen
                  rw [show 994 + (n - 994) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 1010 < OEIS_A085105_H1.jBlk_63.length := by
                    change n - 1010 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1010 _ OEIS_A085105_H1.checkBlk_ok_63 (n - 1010) hlen
                  rw [show 1010 + (n - 1010) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 1026 < OEIS_A085105_H1.jBlk_64.length := by
                  change n - 1026 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 1026 _ OEIS_A085105_H1.checkBlk_ok_64 (n - 1026) hlen
                rw [show 1026 + (n - 1026) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
          · by_cases h_65_70 : n ≤ 1089
            · by_cases h_65_67 : n ≤ 1073
              · by_cases h_65_66 : n ≤ 1057
                · have hlen : n - 1042 < OEIS_A085105_H1.jBlk_65.length := by
                    change n - 1042 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1042 _ OEIS_A085105_H1.checkBlk_ok_65 (n - 1042) hlen
                  rw [show 1042 + (n - 1042) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 1058 < OEIS_A085105_H1.jBlk_66.length := by
                    change n - 1058 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1058 _ OEIS_A085105_H1.checkBlk_ok_66 (n - 1058) hlen
                  rw [show 1058 + (n - 1058) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 1074 < OEIS_A085105_H1.jBlk_67.length := by
                  change n - 1074 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 1074 _ OEIS_A085105_H1.checkBlk_ok_67 (n - 1074) hlen
                rw [show 1074 + (n - 1074) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
            · by_cases h_68_70 : n ≤ 1121
              · by_cases h_68_69 : n ≤ 1105
                · have hlen : n - 1090 < OEIS_A085105_H1.jBlk_68.length := by
                    change n - 1090 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1090 _ OEIS_A085105_H1.checkBlk_ok_68 (n - 1090) hlen
                  rw [show 1090 + (n - 1090) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 1106 < OEIS_A085105_H1.jBlk_69.length := by
                    change n - 1106 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1106 _ OEIS_A085105_H1.checkBlk_ok_69 (n - 1106) hlen
                  rw [show 1106 + (n - 1106) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 1122 < OEIS_A085105_H1.jBlk_70.length := by
                  change n - 1122 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 1122 _ OEIS_A085105_H1.checkBlk_ok_70 (n - 1122) hlen
                rw [show 1122 + (n - 1122) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
      · by_cases h_71_93 : n ≤ 1329
        · by_cases h_71_82 : n ≤ 1233
          · by_cases h_71_76 : n ≤ 1185
            · by_cases h_71_73 : n ≤ 1169
              · by_cases h_71_72 : n ≤ 1153
                · have hlen : n - 1138 < OEIS_A085105_H1.jBlk_71.length := by
                    change n - 1138 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1138 _ OEIS_A085105_H1.checkBlk_ok_71 (n - 1138) hlen
                  rw [show 1138 + (n - 1138) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 1154 < OEIS_A085105_H1.jBlk_72.length := by
                    change n - 1154 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1154 _ OEIS_A085105_H1.checkBlk_ok_72 (n - 1154) hlen
                  rw [show 1154 + (n - 1154) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 1170 < OEIS_A085105_H1.jBlk_73.length := by
                  change n - 1170 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 1170 _ OEIS_A085105_H1.checkBlk_ok_73 (n - 1170) hlen
                rw [show 1170 + (n - 1170) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
            · by_cases h_74_76 : n ≤ 1217
              · by_cases h_74_75 : n ≤ 1201
                · have hlen : n - 1186 < OEIS_A085105_H1.jBlk_74.length := by
                    change n - 1186 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1186 _ OEIS_A085105_H1.checkBlk_ok_74 (n - 1186) hlen
                  rw [show 1186 + (n - 1186) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 1202 < OEIS_A085105_H1.jBlk_75.length := by
                    change n - 1202 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1202 _ OEIS_A085105_H1.checkBlk_ok_75 (n - 1202) hlen
                  rw [show 1202 + (n - 1202) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 1218 < OEIS_A085105_H1.jBlk_76.length := by
                  change n - 1218 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 1218 _ OEIS_A085105_H1.checkBlk_ok_76 (n - 1218) hlen
                rw [show 1218 + (n - 1218) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
          · by_cases h_77_82 : n ≤ 1281
            · by_cases h_77_79 : n ≤ 1265
              · by_cases h_77_78 : n ≤ 1249
                · have hlen : n - 1234 < OEIS_A085105_H1.jBlk_77.length := by
                    change n - 1234 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1234 _ OEIS_A085105_H1.checkBlk_ok_77 (n - 1234) hlen
                  rw [show 1234 + (n - 1234) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 1250 < OEIS_A085105_H1.jBlk_78.length := by
                    change n - 1250 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1250 _ OEIS_A085105_H1.checkBlk_ok_78 (n - 1250) hlen
                  rw [show 1250 + (n - 1250) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 1266 < OEIS_A085105_H1.jBlk_79.length := by
                  change n - 1266 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 1266 _ OEIS_A085105_H1.checkBlk_ok_79 (n - 1266) hlen
                rw [show 1266 + (n - 1266) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
            · by_cases h_80_82 : n ≤ 1313
              · by_cases h_80_81 : n ≤ 1297
                · have hlen : n - 1282 < OEIS_A085105_H1.jBlk_80.length := by
                    change n - 1282 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1282 _ OEIS_A085105_H1.checkBlk_ok_80 (n - 1282) hlen
                  rw [show 1282 + (n - 1282) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 1298 < OEIS_A085105_H1.jBlk_81.length := by
                    change n - 1298 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1298 _ OEIS_A085105_H1.checkBlk_ok_81 (n - 1298) hlen
                  rw [show 1298 + (n - 1298) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 1314 < OEIS_A085105_H1.jBlk_82.length := by
                  change n - 1314 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 1314 _ OEIS_A085105_H1.checkBlk_ok_82 (n - 1314) hlen
                rw [show 1314 + (n - 1314) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
        · by_cases h_83_93 : n ≤ 1425
          · by_cases h_83_88 : n ≤ 1377
            · by_cases h_83_85 : n ≤ 1361
              · by_cases h_83_84 : n ≤ 1345
                · have hlen : n - 1330 < OEIS_A085105_H1.jBlk_83.length := by
                    change n - 1330 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1330 _ OEIS_A085105_H1.checkBlk_ok_83 (n - 1330) hlen
                  rw [show 1330 + (n - 1330) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 1346 < OEIS_A085105_H1.jBlk_84.length := by
                    change n - 1346 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1346 _ OEIS_A085105_H1.checkBlk_ok_84 (n - 1346) hlen
                  rw [show 1346 + (n - 1346) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 1362 < OEIS_A085105_H1.jBlk_85.length := by
                  change n - 1362 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 1362 _ OEIS_A085105_H1.checkBlk_ok_85 (n - 1362) hlen
                rw [show 1362 + (n - 1362) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
            · by_cases h_86_88 : n ≤ 1409
              · by_cases h_86_87 : n ≤ 1393
                · have hlen : n - 1378 < OEIS_A085105_H1.jBlk_86.length := by
                    change n - 1378 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1378 _ OEIS_A085105_H1.checkBlk_ok_86 (n - 1378) hlen
                  rw [show 1378 + (n - 1378) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 1394 < OEIS_A085105_H1.jBlk_87.length := by
                    change n - 1394 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1394 _ OEIS_A085105_H1.checkBlk_ok_87 (n - 1394) hlen
                  rw [show 1394 + (n - 1394) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 1410 < OEIS_A085105_H1.jBlk_88.length := by
                  change n - 1410 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 1410 _ OEIS_A085105_H1.checkBlk_ok_88 (n - 1410) hlen
                rw [show 1410 + (n - 1410) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
          · by_cases h_89_93 : n ≤ 1473
            · by_cases h_89_91 : n ≤ 1457
              · by_cases h_89_90 : n ≤ 1441
                · have hlen : n - 1426 < OEIS_A085105_H1.jBlk_89.length := by
                    change n - 1426 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1426 _ OEIS_A085105_H1.checkBlk_ok_89 (n - 1426) hlen
                  rw [show 1426 + (n - 1426) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 1442 < OEIS_A085105_H1.jBlk_90.length := by
                    change n - 1442 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1442 _ OEIS_A085105_H1.checkBlk_ok_90 (n - 1442) hlen
                  rw [show 1442 + (n - 1442) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 1458 < OEIS_A085105_H1.jBlk_91.length := by
                  change n - 1458 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 1458 _ OEIS_A085105_H1.checkBlk_ok_91 (n - 1458) hlen
                rw [show 1458 + (n - 1458) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
            · by_cases h_92_93 : n ≤ 1489
              · have hlen : n - 1474 < OEIS_A085105_H1.jBlk_92.length := by
                  change n - 1474 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 1474 _ OEIS_A085105_H1.checkBlk_ok_92 (n - 1474) hlen
                rw [show 1474 + (n - 1474) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 1490 < OEIS_A085105_H1.jBlk_93.length := by
                  change n - 1490 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 1490 _ OEIS_A085105_H1.checkBlk_ok_93 (n - 1490) hlen
                rw [show 1490 + (n - 1490) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
  · by_cases h_94_187 : n ≤ 2257
    · by_cases h_94_140 : n ≤ 1889
      · by_cases h_94_117 : n ≤ 1697
        · by_cases h_94_105 : n ≤ 1601
          · by_cases h_94_99 : n ≤ 1553
            · by_cases h_94_96 : n ≤ 1537
              · by_cases h_94_95 : n ≤ 1521
                · have hlen : n - 1506 < OEIS_A085105_H1.jBlk_94.length := by
                    change n - 1506 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1506 _ OEIS_A085105_H1.checkBlk_ok_94 (n - 1506) hlen
                  rw [show 1506 + (n - 1506) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 1522 < OEIS_A085105_H1.jBlk_95.length := by
                    change n - 1522 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1522 _ OEIS_A085105_H1.checkBlk_ok_95 (n - 1522) hlen
                  rw [show 1522 + (n - 1522) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 1538 < OEIS_A085105_H1.jBlk_96.length := by
                  change n - 1538 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 1538 _ OEIS_A085105_H1.checkBlk_ok_96 (n - 1538) hlen
                rw [show 1538 + (n - 1538) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
            · by_cases h_97_99 : n ≤ 1585
              · by_cases h_97_98 : n ≤ 1569
                · have hlen : n - 1554 < OEIS_A085105_H1.jBlk_97.length := by
                    change n - 1554 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1554 _ OEIS_A085105_H1.checkBlk_ok_97 (n - 1554) hlen
                  rw [show 1554 + (n - 1554) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 1570 < OEIS_A085105_H1.jBlk_98.length := by
                    change n - 1570 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1570 _ OEIS_A085105_H1.checkBlk_ok_98 (n - 1570) hlen
                  rw [show 1570 + (n - 1570) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 1586 < OEIS_A085105_H1.jBlk_99.length := by
                  change n - 1586 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 1586 _ OEIS_A085105_H1.checkBlk_ok_99 (n - 1586) hlen
                rw [show 1586 + (n - 1586) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
          · by_cases h_100_105 : n ≤ 1649
            · by_cases h_100_102 : n ≤ 1633
              · by_cases h_100_101 : n ≤ 1617
                · have hlen : n - 1602 < OEIS_A085105_H1.jBlk_100.length := by
                    change n - 1602 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1602 _ OEIS_A085105_H1.checkBlk_ok_100 (n - 1602) hlen
                  rw [show 1602 + (n - 1602) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 1618 < OEIS_A085105_H1.jBlk_101.length := by
                    change n - 1618 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1618 _ OEIS_A085105_H1.checkBlk_ok_101 (n - 1618) hlen
                  rw [show 1618 + (n - 1618) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 1634 < OEIS_A085105_H1.jBlk_102.length := by
                  change n - 1634 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 1634 _ OEIS_A085105_H1.checkBlk_ok_102 (n - 1634) hlen
                rw [show 1634 + (n - 1634) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
            · by_cases h_103_105 : n ≤ 1681
              · by_cases h_103_104 : n ≤ 1665
                · have hlen : n - 1650 < OEIS_A085105_H1.jBlk_103.length := by
                    change n - 1650 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1650 _ OEIS_A085105_H1.checkBlk_ok_103 (n - 1650) hlen
                  rw [show 1650 + (n - 1650) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 1666 < OEIS_A085105_H1.jBlk_104.length := by
                    change n - 1666 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1666 _ OEIS_A085105_H1.checkBlk_ok_104 (n - 1666) hlen
                  rw [show 1666 + (n - 1666) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 1682 < OEIS_A085105_H1.jBlk_105.length := by
                  change n - 1682 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 1682 _ OEIS_A085105_H1.checkBlk_ok_105 (n - 1682) hlen
                rw [show 1682 + (n - 1682) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
        · by_cases h_106_117 : n ≤ 1793
          · by_cases h_106_111 : n ≤ 1745
            · by_cases h_106_108 : n ≤ 1729
              · by_cases h_106_107 : n ≤ 1713
                · have hlen : n - 1698 < OEIS_A085105_H1.jBlk_106.length := by
                    change n - 1698 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1698 _ OEIS_A085105_H1.checkBlk_ok_106 (n - 1698) hlen
                  rw [show 1698 + (n - 1698) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 1714 < OEIS_A085105_H1.jBlk_107.length := by
                    change n - 1714 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1714 _ OEIS_A085105_H1.checkBlk_ok_107 (n - 1714) hlen
                  rw [show 1714 + (n - 1714) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 1730 < OEIS_A085105_H1.jBlk_108.length := by
                  change n - 1730 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 1730 _ OEIS_A085105_H1.checkBlk_ok_108 (n - 1730) hlen
                rw [show 1730 + (n - 1730) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
            · by_cases h_109_111 : n ≤ 1777
              · by_cases h_109_110 : n ≤ 1761
                · have hlen : n - 1746 < OEIS_A085105_H1.jBlk_109.length := by
                    change n - 1746 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1746 _ OEIS_A085105_H1.checkBlk_ok_109 (n - 1746) hlen
                  rw [show 1746 + (n - 1746) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 1762 < OEIS_A085105_H1.jBlk_110.length := by
                    change n - 1762 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1762 _ OEIS_A085105_H1.checkBlk_ok_110 (n - 1762) hlen
                  rw [show 1762 + (n - 1762) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 1778 < OEIS_A085105_H1.jBlk_111.length := by
                  change n - 1778 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 1778 _ OEIS_A085105_H1.checkBlk_ok_111 (n - 1778) hlen
                rw [show 1778 + (n - 1778) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
          · by_cases h_112_117 : n ≤ 1841
            · by_cases h_112_114 : n ≤ 1825
              · by_cases h_112_113 : n ≤ 1809
                · have hlen : n - 1794 < OEIS_A085105_H1.jBlk_112.length := by
                    change n - 1794 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1794 _ OEIS_A085105_H1.checkBlk_ok_112 (n - 1794) hlen
                  rw [show 1794 + (n - 1794) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 1810 < OEIS_A085105_H1.jBlk_113.length := by
                    change n - 1810 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1810 _ OEIS_A085105_H1.checkBlk_ok_113 (n - 1810) hlen
                  rw [show 1810 + (n - 1810) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 1826 < OEIS_A085105_H1.jBlk_114.length := by
                  change n - 1826 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 1826 _ OEIS_A085105_H1.checkBlk_ok_114 (n - 1826) hlen
                rw [show 1826 + (n - 1826) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
            · by_cases h_115_117 : n ≤ 1873
              · by_cases h_115_116 : n ≤ 1857
                · have hlen : n - 1842 < OEIS_A085105_H1.jBlk_115.length := by
                    change n - 1842 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1842 _ OEIS_A085105_H1.checkBlk_ok_115 (n - 1842) hlen
                  rw [show 1842 + (n - 1842) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 1858 < OEIS_A085105_H1.jBlk_116.length := by
                    change n - 1858 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1858 _ OEIS_A085105_H1.checkBlk_ok_116 (n - 1858) hlen
                  rw [show 1858 + (n - 1858) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 1874 < OEIS_A085105_H1.jBlk_117.length := by
                  change n - 1874 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 1874 _ OEIS_A085105_H1.checkBlk_ok_117 (n - 1874) hlen
                rw [show 1874 + (n - 1874) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
      · by_cases h_118_140 : n ≤ 2081
        · by_cases h_118_129 : n ≤ 1985
          · by_cases h_118_123 : n ≤ 1937
            · by_cases h_118_120 : n ≤ 1921
              · by_cases h_118_119 : n ≤ 1905
                · have hlen : n - 1890 < OEIS_A085105_H1.jBlk_118.length := by
                    change n - 1890 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1890 _ OEIS_A085105_H1.checkBlk_ok_118 (n - 1890) hlen
                  rw [show 1890 + (n - 1890) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 1906 < OEIS_A085105_H1.jBlk_119.length := by
                    change n - 1906 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1906 _ OEIS_A085105_H1.checkBlk_ok_119 (n - 1906) hlen
                  rw [show 1906 + (n - 1906) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 1922 < OEIS_A085105_H1.jBlk_120.length := by
                  change n - 1922 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 1922 _ OEIS_A085105_H1.checkBlk_ok_120 (n - 1922) hlen
                rw [show 1922 + (n - 1922) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
            · by_cases h_121_123 : n ≤ 1969
              · by_cases h_121_122 : n ≤ 1953
                · have hlen : n - 1938 < OEIS_A085105_H1.jBlk_121.length := by
                    change n - 1938 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1938 _ OEIS_A085105_H1.checkBlk_ok_121 (n - 1938) hlen
                  rw [show 1938 + (n - 1938) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 1954 < OEIS_A085105_H1.jBlk_122.length := by
                    change n - 1954 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1954 _ OEIS_A085105_H1.checkBlk_ok_122 (n - 1954) hlen
                  rw [show 1954 + (n - 1954) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 1970 < OEIS_A085105_H1.jBlk_123.length := by
                  change n - 1970 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 1970 _ OEIS_A085105_H1.checkBlk_ok_123 (n - 1970) hlen
                rw [show 1970 + (n - 1970) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
          · by_cases h_124_129 : n ≤ 2033
            · by_cases h_124_126 : n ≤ 2017
              · by_cases h_124_125 : n ≤ 2001
                · have hlen : n - 1986 < OEIS_A085105_H1.jBlk_124.length := by
                    change n - 1986 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 1986 _ OEIS_A085105_H1.checkBlk_ok_124 (n - 1986) hlen
                  rw [show 1986 + (n - 1986) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 2002 < OEIS_A085105_H1.jBlk_125.length := by
                    change n - 2002 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2002 _ OEIS_A085105_H1.checkBlk_ok_125 (n - 2002) hlen
                  rw [show 2002 + (n - 2002) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 2018 < OEIS_A085105_H1.jBlk_126.length := by
                  change n - 2018 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 2018 _ OEIS_A085105_H1.checkBlk_ok_126 (n - 2018) hlen
                rw [show 2018 + (n - 2018) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
            · by_cases h_127_129 : n ≤ 2065
              · by_cases h_127_128 : n ≤ 2049
                · have hlen : n - 2034 < OEIS_A085105_H1.jBlk_127.length := by
                    change n - 2034 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2034 _ OEIS_A085105_H1.checkBlk_ok_127 (n - 2034) hlen
                  rw [show 2034 + (n - 2034) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 2050 < OEIS_A085105_H1.jBlk_128.length := by
                    change n - 2050 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2050 _ OEIS_A085105_H1.checkBlk_ok_128 (n - 2050) hlen
                  rw [show 2050 + (n - 2050) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 2066 < OEIS_A085105_H1.jBlk_129.length := by
                  change n - 2066 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 2066 _ OEIS_A085105_H1.checkBlk_ok_129 (n - 2066) hlen
                rw [show 2066 + (n - 2066) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
        · by_cases h_130_140 : n ≤ 2177
          · by_cases h_130_135 : n ≤ 2129
            · by_cases h_130_132 : n ≤ 2113
              · by_cases h_130_131 : n ≤ 2097
                · have hlen : n - 2082 < OEIS_A085105_H1.jBlk_130.length := by
                    change n - 2082 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2082 _ OEIS_A085105_H1.checkBlk_ok_130 (n - 2082) hlen
                  rw [show 2082 + (n - 2082) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 2098 < OEIS_A085105_H1.jBlk_131.length := by
                    change n - 2098 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2098 _ OEIS_A085105_H1.checkBlk_ok_131 (n - 2098) hlen
                  rw [show 2098 + (n - 2098) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 2114 < OEIS_A085105_H1.jBlk_132.length := by
                  change n - 2114 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 2114 _ OEIS_A085105_H1.checkBlk_ok_132 (n - 2114) hlen
                rw [show 2114 + (n - 2114) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
            · by_cases h_133_135 : n ≤ 2161
              · by_cases h_133_134 : n ≤ 2145
                · have hlen : n - 2130 < OEIS_A085105_H1.jBlk_133.length := by
                    change n - 2130 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2130 _ OEIS_A085105_H1.checkBlk_ok_133 (n - 2130) hlen
                  rw [show 2130 + (n - 2130) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 2146 < OEIS_A085105_H1.jBlk_134.length := by
                    change n - 2146 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2146 _ OEIS_A085105_H1.checkBlk_ok_134 (n - 2146) hlen
                  rw [show 2146 + (n - 2146) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 2162 < OEIS_A085105_H1.jBlk_135.length := by
                  change n - 2162 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 2162 _ OEIS_A085105_H1.checkBlk_ok_135 (n - 2162) hlen
                rw [show 2162 + (n - 2162) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
          · by_cases h_136_140 : n ≤ 2225
            · by_cases h_136_138 : n ≤ 2209
              · by_cases h_136_137 : n ≤ 2193
                · have hlen : n - 2178 < OEIS_A085105_H1.jBlk_136.length := by
                    change n - 2178 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2178 _ OEIS_A085105_H1.checkBlk_ok_136 (n - 2178) hlen
                  rw [show 2178 + (n - 2178) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 2194 < OEIS_A085105_H1.jBlk_137.length := by
                    change n - 2194 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2194 _ OEIS_A085105_H1.checkBlk_ok_137 (n - 2194) hlen
                  rw [show 2194 + (n - 2194) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 2210 < OEIS_A085105_H1.jBlk_138.length := by
                  change n - 2210 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 2210 _ OEIS_A085105_H1.checkBlk_ok_138 (n - 2210) hlen
                rw [show 2210 + (n - 2210) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
            · by_cases h_139_140 : n ≤ 2241
              · have hlen : n - 2226 < OEIS_A085105_H1.jBlk_139.length := by
                  change n - 2226 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 2226 _ OEIS_A085105_H1.checkBlk_ok_139 (n - 2226) hlen
                rw [show 2226 + (n - 2226) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 2242 < OEIS_A085105_H1.jBlk_140.length := by
                  change n - 2242 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 2242 _ OEIS_A085105_H1.checkBlk_ok_140 (n - 2242) hlen
                rw [show 2242 + (n - 2242) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
    · by_cases h_141_187 : n ≤ 2641
      · by_cases h_141_164 : n ≤ 2449
        · by_cases h_141_152 : n ≤ 2353
          · by_cases h_141_146 : n ≤ 2305
            · by_cases h_141_143 : n ≤ 2289
              · by_cases h_141_142 : n ≤ 2273
                · have hlen : n - 2258 < OEIS_A085105_H1.jBlk_141.length := by
                    change n - 2258 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2258 _ OEIS_A085105_H1.checkBlk_ok_141 (n - 2258) hlen
                  rw [show 2258 + (n - 2258) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 2274 < OEIS_A085105_H1.jBlk_142.length := by
                    change n - 2274 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2274 _ OEIS_A085105_H1.checkBlk_ok_142 (n - 2274) hlen
                  rw [show 2274 + (n - 2274) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 2290 < OEIS_A085105_H1.jBlk_143.length := by
                  change n - 2290 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 2290 _ OEIS_A085105_H1.checkBlk_ok_143 (n - 2290) hlen
                rw [show 2290 + (n - 2290) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
            · by_cases h_144_146 : n ≤ 2337
              · by_cases h_144_145 : n ≤ 2321
                · have hlen : n - 2306 < OEIS_A085105_H1.jBlk_144.length := by
                    change n - 2306 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2306 _ OEIS_A085105_H1.checkBlk_ok_144 (n - 2306) hlen
                  rw [show 2306 + (n - 2306) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 2322 < OEIS_A085105_H1.jBlk_145.length := by
                    change n - 2322 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2322 _ OEIS_A085105_H1.checkBlk_ok_145 (n - 2322) hlen
                  rw [show 2322 + (n - 2322) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 2338 < OEIS_A085105_H1.jBlk_146.length := by
                  change n - 2338 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 2338 _ OEIS_A085105_H1.checkBlk_ok_146 (n - 2338) hlen
                rw [show 2338 + (n - 2338) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
          · by_cases h_147_152 : n ≤ 2401
            · by_cases h_147_149 : n ≤ 2385
              · by_cases h_147_148 : n ≤ 2369
                · have hlen : n - 2354 < OEIS_A085105_H1.jBlk_147.length := by
                    change n - 2354 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2354 _ OEIS_A085105_H1.checkBlk_ok_147 (n - 2354) hlen
                  rw [show 2354 + (n - 2354) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 2370 < OEIS_A085105_H1.jBlk_148.length := by
                    change n - 2370 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2370 _ OEIS_A085105_H1.checkBlk_ok_148 (n - 2370) hlen
                  rw [show 2370 + (n - 2370) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 2386 < OEIS_A085105_H1.jBlk_149.length := by
                  change n - 2386 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 2386 _ OEIS_A085105_H1.checkBlk_ok_149 (n - 2386) hlen
                rw [show 2386 + (n - 2386) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
            · by_cases h_150_152 : n ≤ 2433
              · by_cases h_150_151 : n ≤ 2417
                · have hlen : n - 2402 < OEIS_A085105_H1.jBlk_150.length := by
                    change n - 2402 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2402 _ OEIS_A085105_H1.checkBlk_ok_150 (n - 2402) hlen
                  rw [show 2402 + (n - 2402) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 2418 < OEIS_A085105_H1.jBlk_151.length := by
                    change n - 2418 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2418 _ OEIS_A085105_H1.checkBlk_ok_151 (n - 2418) hlen
                  rw [show 2418 + (n - 2418) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 2434 < OEIS_A085105_H1.jBlk_152.length := by
                  change n - 2434 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 2434 _ OEIS_A085105_H1.checkBlk_ok_152 (n - 2434) hlen
                rw [show 2434 + (n - 2434) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
        · by_cases h_153_164 : n ≤ 2545
          · by_cases h_153_158 : n ≤ 2497
            · by_cases h_153_155 : n ≤ 2481
              · by_cases h_153_154 : n ≤ 2465
                · have hlen : n - 2450 < OEIS_A085105_H1.jBlk_153.length := by
                    change n - 2450 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2450 _ OEIS_A085105_H1.checkBlk_ok_153 (n - 2450) hlen
                  rw [show 2450 + (n - 2450) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 2466 < OEIS_A085105_H1.jBlk_154.length := by
                    change n - 2466 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2466 _ OEIS_A085105_H1.checkBlk_ok_154 (n - 2466) hlen
                  rw [show 2466 + (n - 2466) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 2482 < OEIS_A085105_H1.jBlk_155.length := by
                  change n - 2482 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 2482 _ OEIS_A085105_H1.checkBlk_ok_155 (n - 2482) hlen
                rw [show 2482 + (n - 2482) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
            · by_cases h_156_158 : n ≤ 2529
              · by_cases h_156_157 : n ≤ 2513
                · have hlen : n - 2498 < OEIS_A085105_H1.jBlk_156.length := by
                    change n - 2498 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2498 _ OEIS_A085105_H1.checkBlk_ok_156 (n - 2498) hlen
                  rw [show 2498 + (n - 2498) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 2514 < OEIS_A085105_H1.jBlk_157.length := by
                    change n - 2514 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2514 _ OEIS_A085105_H1.checkBlk_ok_157 (n - 2514) hlen
                  rw [show 2514 + (n - 2514) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 2530 < OEIS_A085105_H1.jBlk_158.length := by
                  change n - 2530 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 2530 _ OEIS_A085105_H1.checkBlk_ok_158 (n - 2530) hlen
                rw [show 2530 + (n - 2530) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
          · by_cases h_159_164 : n ≤ 2593
            · by_cases h_159_161 : n ≤ 2577
              · by_cases h_159_160 : n ≤ 2561
                · have hlen : n - 2546 < OEIS_A085105_H1.jBlk_159.length := by
                    change n - 2546 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2546 _ OEIS_A085105_H1.checkBlk_ok_159 (n - 2546) hlen
                  rw [show 2546 + (n - 2546) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 2562 < OEIS_A085105_H1.jBlk_160.length := by
                    change n - 2562 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2562 _ OEIS_A085105_H1.checkBlk_ok_160 (n - 2562) hlen
                  rw [show 2562 + (n - 2562) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 2578 < OEIS_A085105_H1.jBlk_161.length := by
                  change n - 2578 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 2578 _ OEIS_A085105_H1.checkBlk_ok_161 (n - 2578) hlen
                rw [show 2578 + (n - 2578) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
            · by_cases h_162_164 : n ≤ 2625
              · by_cases h_162_163 : n ≤ 2609
                · have hlen : n - 2594 < OEIS_A085105_H1.jBlk_162.length := by
                    change n - 2594 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2594 _ OEIS_A085105_H1.checkBlk_ok_162 (n - 2594) hlen
                  rw [show 2594 + (n - 2594) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 2610 < OEIS_A085105_H1.jBlk_163.length := by
                    change n - 2610 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2610 _ OEIS_A085105_H1.checkBlk_ok_163 (n - 2610) hlen
                  rw [show 2610 + (n - 2610) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 2626 < OEIS_A085105_H1.jBlk_164.length := by
                  change n - 2626 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 2626 _ OEIS_A085105_H1.checkBlk_ok_164 (n - 2626) hlen
                rw [show 2626 + (n - 2626) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
      · by_cases h_165_187 : n ≤ 2833
        · by_cases h_165_176 : n ≤ 2737
          · by_cases h_165_170 : n ≤ 2689
            · by_cases h_165_167 : n ≤ 2673
              · by_cases h_165_166 : n ≤ 2657
                · have hlen : n - 2642 < OEIS_A085105_H1.jBlk_165.length := by
                    change n - 2642 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2642 _ OEIS_A085105_H1.checkBlk_ok_165 (n - 2642) hlen
                  rw [show 2642 + (n - 2642) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 2658 < OEIS_A085105_H1.jBlk_166.length := by
                    change n - 2658 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2658 _ OEIS_A085105_H1.checkBlk_ok_166 (n - 2658) hlen
                  rw [show 2658 + (n - 2658) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 2674 < OEIS_A085105_H1.jBlk_167.length := by
                  change n - 2674 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 2674 _ OEIS_A085105_H1.checkBlk_ok_167 (n - 2674) hlen
                rw [show 2674 + (n - 2674) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
            · by_cases h_168_170 : n ≤ 2721
              · by_cases h_168_169 : n ≤ 2705
                · have hlen : n - 2690 < OEIS_A085105_H1.jBlk_168.length := by
                    change n - 2690 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2690 _ OEIS_A085105_H1.checkBlk_ok_168 (n - 2690) hlen
                  rw [show 2690 + (n - 2690) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 2706 < OEIS_A085105_H1.jBlk_169.length := by
                    change n - 2706 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2706 _ OEIS_A085105_H1.checkBlk_ok_169 (n - 2706) hlen
                  rw [show 2706 + (n - 2706) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 2722 < OEIS_A085105_H1.jBlk_170.length := by
                  change n - 2722 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 2722 _ OEIS_A085105_H1.checkBlk_ok_170 (n - 2722) hlen
                rw [show 2722 + (n - 2722) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
          · by_cases h_171_176 : n ≤ 2785
            · by_cases h_171_173 : n ≤ 2769
              · by_cases h_171_172 : n ≤ 2753
                · have hlen : n - 2738 < OEIS_A085105_H1.jBlk_171.length := by
                    change n - 2738 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2738 _ OEIS_A085105_H1.checkBlk_ok_171 (n - 2738) hlen
                  rw [show 2738 + (n - 2738) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 2754 < OEIS_A085105_H1.jBlk_172.length := by
                    change n - 2754 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2754 _ OEIS_A085105_H1.checkBlk_ok_172 (n - 2754) hlen
                  rw [show 2754 + (n - 2754) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 2770 < OEIS_A085105_H1.jBlk_173.length := by
                  change n - 2770 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 2770 _ OEIS_A085105_H1.checkBlk_ok_173 (n - 2770) hlen
                rw [show 2770 + (n - 2770) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
            · by_cases h_174_176 : n ≤ 2817
              · by_cases h_174_175 : n ≤ 2801
                · have hlen : n - 2786 < OEIS_A085105_H1.jBlk_174.length := by
                    change n - 2786 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2786 _ OEIS_A085105_H1.checkBlk_ok_174 (n - 2786) hlen
                  rw [show 2786 + (n - 2786) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 2802 < OEIS_A085105_H1.jBlk_175.length := by
                    change n - 2802 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2802 _ OEIS_A085105_H1.checkBlk_ok_175 (n - 2802) hlen
                  rw [show 2802 + (n - 2802) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 2818 < OEIS_A085105_H1.jBlk_176.length := by
                  change n - 2818 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 2818 _ OEIS_A085105_H1.checkBlk_ok_176 (n - 2818) hlen
                rw [show 2818 + (n - 2818) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
        · by_cases h_177_187 : n ≤ 2929
          · by_cases h_177_182 : n ≤ 2881
            · by_cases h_177_179 : n ≤ 2865
              · by_cases h_177_178 : n ≤ 2849
                · have hlen : n - 2834 < OEIS_A085105_H1.jBlk_177.length := by
                    change n - 2834 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2834 _ OEIS_A085105_H1.checkBlk_ok_177 (n - 2834) hlen
                  rw [show 2834 + (n - 2834) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 2850 < OEIS_A085105_H1.jBlk_178.length := by
                    change n - 2850 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2850 _ OEIS_A085105_H1.checkBlk_ok_178 (n - 2850) hlen
                  rw [show 2850 + (n - 2850) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 2866 < OEIS_A085105_H1.jBlk_179.length := by
                  change n - 2866 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 2866 _ OEIS_A085105_H1.checkBlk_ok_179 (n - 2866) hlen
                rw [show 2866 + (n - 2866) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
            · by_cases h_180_182 : n ≤ 2913
              · by_cases h_180_181 : n ≤ 2897
                · have hlen : n - 2882 < OEIS_A085105_H1.jBlk_180.length := by
                    change n - 2882 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2882 _ OEIS_A085105_H1.checkBlk_ok_180 (n - 2882) hlen
                  rw [show 2882 + (n - 2882) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 2898 < OEIS_A085105_H1.jBlk_181.length := by
                    change n - 2898 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2898 _ OEIS_A085105_H1.checkBlk_ok_181 (n - 2898) hlen
                  rw [show 2898 + (n - 2898) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 2914 < OEIS_A085105_H1.jBlk_182.length := by
                  change n - 2914 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 2914 _ OEIS_A085105_H1.checkBlk_ok_182 (n - 2914) hlen
                rw [show 2914 + (n - 2914) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
          · by_cases h_183_187 : n ≤ 2977
            · by_cases h_183_185 : n ≤ 2961
              · by_cases h_183_184 : n ≤ 2945
                · have hlen : n - 2930 < OEIS_A085105_H1.jBlk_183.length := by
                    change n - 2930 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2930 _ OEIS_A085105_H1.checkBlk_ok_183 (n - 2930) hlen
                  rw [show 2930 + (n - 2930) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
                · have hlen : n - 2946 < OEIS_A085105_H1.jBlk_184.length := by
                    change n - 2946 < 16; omega
                  have hchk := OEIS_A085105_H1.checkBlk_sound 2946 _ OEIS_A085105_H1.checkBlk_ok_184 (n - 2946) hlen
                  rw [show 2946 + (n - 2946) = n by omega] at hchk
                  exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 2962 < OEIS_A085105_H1.jBlk_185.length := by
                  change n - 2962 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 2962 _ OEIS_A085105_H1.checkBlk_ok_185 (n - 2962) hlen
                rw [show 2962 + (n - 2962) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
            · by_cases h_186_187 : n ≤ 2993
              · have hlen : n - 2978 < OEIS_A085105_H1.jBlk_186.length := by
                  change n - 2978 < 16; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 2978 _ OEIS_A085105_H1.checkBlk_ok_186 (n - 2978) hlen
                rw [show 2978 + (n - 2978) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
              · have hlen : n - 2994 < OEIS_A085105_H1.jBlk_187.length := by
                  change n - 2994 < 7; omega
                have hchk := OEIS_A085105_H1.checkBlk_sound 2994 _ OEIS_A085105_H1.checkBlk_ok_187 (n - 2994) hlen
                rw [show 2994 + (n - 2994) = n by omega] at hchk
                exact OEIS_A085105_H1.checkWit_sound hn1 hn2 hne3 hchk
