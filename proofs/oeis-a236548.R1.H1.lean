import OMAReductions.R_oeis_a236548_R1

-- Step oeis-a236548.R1.H1
-- Credit: @shingokmg
-- Method: a kernel-checked table of the first 1117 primes pins down Nat.nth Nat.Prime; for each
-- n one witness k with φ(k^2) + prime(n - k^2) prime, checked in a single kernel pass with a
-- sliding window over the table.

namespace OMA.P_oeis_a236548_R1_H1

open OMA.S_oeis_a236548

def pB (k : ℕ) : Bool :=
  decide (2 ≤ k) &&
    (List.range 16).all (fun d => decide (d < 2) || decide (k < d * d) || decide (k % d ≠ 0))

lemma pB_complete (k : ℕ) (hk : k.Prime) : pB k = true := by
  simp only [pB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true]
  refine ⟨hk.two_le, fun d _ => ?_⟩
  by_cases h1 : d < 2
  · simp [h1]
  by_cases h2 : k < d * d
  · simp [h2]
  have h3 : k % d ≠ 0 := by
    intro h3
    rcases hk.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h3) with h | h
    · omega
    · subst h; nlinarith [hk.two_le]
  simp [h3]

def T : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241]

lemma T_eq : (List.range 250).filter pB = T := by decide +kernel

lemma T_sorted : T.Pairwise (· < ·) := by decide +kernel

lemma T_two : ∀ p ∈ T, 2 ≤ p := by decide +kernel

lemma T_complete (p : ℕ) (hp : p.Prime) (h : p < 250) : p ∈ T := by
  rw [← T_eq, List.mem_filter, List.mem_range]
  exact ⟨h, pB_complete p hp⟩

def chk (m : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => if m < p * p then true else (m % p != 0 && chk m ps)

lemma chk_sound (m : ℕ) : ∀ L : List ℕ, L.Pairwise (· < ·) → chk m L = true →
    ∀ p ∈ L, p * p ≤ m → m % p ≠ 0 := by
  intro L
  induction L with
  | nil => intro _ _ p hp; simp at hp
  | cons a as ih =>
    intro hc hk p hp hpm
    have hpw := List.pairwise_cons.mp hc
    unfold chk at hk
    split_ifs at hk with h1
    · rcases List.mem_cons.mp hp with rfl | hq
      · omega
      · have := hpw.1 p hq
        have : a * a ≤ p * p := Nat.mul_le_mul this.le this.le
        omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hk
      rcases List.mem_cons.mp hp with rfl | hq
      · exact hk.1
      · exact ih hpw.2 hk.2 p hq hpm

lemma chk_complete (m : ℕ) (hm : m.Prime) : ∀ L : List ℕ, (∀ p ∈ L, 2 ≤ p) → chk m L = true := by
  intro L
  induction L with
  | nil => intro _; rfl
  | cons a as ih =>
    intro h2
    unfold chk
    split_ifs with h1
    · rfl
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      refine ⟨fun hmod => ?_, ih (fun p hp => h2 p (List.mem_cons_of_mem _ hp))⟩
      have ha := h2 a (List.mem_cons_self ..)
      rcases hm.eq_one_or_self_of_dvd a (Nat.dvd_of_mod_eq_zero hmod) with h | h
      · omega
      · subst h; nlinarith

def isP (m : ℕ) : Bool := decide (2 ≤ m) && decide (m < 62500) && chk m T

lemma isP_iff (m : ℕ) (hb : m < 62500) : isP m = true ↔ m.Prime := by
  constructor
  · intro h
    simp only [isP, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h2, _⟩, hc⟩ := h
    by_contra hnp
    have hmf := Nat.minFac_prime (show m ≠ 1 by omega)
    have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
    have hlt : m.minFac < 250 := by nlinarith
    have := chk_sound m T T_sorted hc _ (T_complete _ hmf hlt) (by nlinarith)
    exact this (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))
  · intro hp
    simp only [isP, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hp.two_le, hb⟩, chk_complete m hp T T_two⟩

def cnt (f : ℕ → Bool) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => cnt f a l + (if f (a + l) = true then 1 else 0)

lemma count_shift (p : ℕ → Prop) [DecidablePred p] (f : ℕ → Bool) (a : ℕ) :
    ∀ len, (∀ t < len, (p (a + t) ↔ f (a + t) = true)) →
      Nat.count p (a + len) = Nat.count p a + cnt f a len := by
  intro len
  induction len with
  | zero => intro _; simp [cnt]
  | succ len ih =>
    intro h
    rw [show a + (len + 1) = (a + len) + 1 by omega, Nat.count_succ,
      ih (fun t ht => h t (by omega))]
    simp only [cnt]
    have hl := h len (by omega)
    by_cases hf : f (a + len) = true
    · rw [if_pos (hl.mpr hf), if_pos hf]; omega
    · rw [if_neg (fun hp => hf (hl.mp hp)), if_neg hf]; omega


lemma isP_sound (m : ℕ) (h : isP m = true) : m.Prime := by
  have hb : m < 62500 := by
    simp only [isP, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2
  exact (isP_iff m hb).mp h

set_option maxRecDepth 100000 in
def L : List ℕ := [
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
  3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727,
  3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907,
  3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057,
  4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231,
  4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409,
  4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583,
  4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751,
  4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937,
  4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087,
  5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279,
  5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443,
  5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639,
  5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791,
  5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939,
  5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133,
  6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301,
  6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473,
  6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673,
  6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833,
  6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997,
  7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207,
  7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411,
  7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561,
  7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723,
  7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919,
  7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111,
  8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291,
  8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501,
  8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677,
  8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831,
  8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999]

def chainOK : List ℕ → Bool
  | [] => true
  | [_] => true
  | v :: v' :: rest => decide (v < v') && decide (v' < 62500) && cnt isP (v + 1) (v' - v - 1) == 0 &&
      chainOK (v' :: rest)

lemma chain_sound : ∀ (M : List ℕ) (j v : ℕ), chainOK (v :: M) = true → isP v = true →
    (∀ x ∈ M, isP x = true) → Nat.count Nat.Prime v = j →
    ∀ i, i < M.length + 1 → Nat.count Nat.Prime ((v :: M).getD i 0) = j + i := by
  intro M
  induction M with
  | nil =>
    intro j v _ _ _ h1 i hi
    have : i = 0 := by simp at hi; omega
    subst this; simpa using h1
  | cons w rest ih =>
    intro j v h hv hall h1 i hi
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨hlt, hb⟩, hc⟩, hr⟩ := h
    have hc' := count_shift Nat.Prime isP (v + 1) (w - v - 1)
      (fun t ht => (isP_iff _ (by omega)).symm)
    rw [hc, show v + 1 + (w - v - 1) = w by omega, Nat.count_succ, if_pos (isP_sound v hv),
      h1] at hc'
    rcases i with _ | i
    · simpa using h1
    · have := ih (j + 1) w hr (hall w (List.mem_cons_self ..))
        (fun x hx => hall x (List.mem_cons_of_mem _ hx)) (by omega) i
        (by simp only [List.length_cons] at hi; omega)
      simp only [List.getD_cons_succ]
      rw [this]; omega

lemma L_chain : chainOK L = true := by decide +kernel

lemma L_allP : L.all isP = true := by decide +kernel

lemma L_cons : L = 2 :: L.tail := rfl

lemma L_len : L.length = 1117 := by decide +kernel

lemma count_two : Nat.count Nat.Prime 2 = 0 := by
  simp [Nat.count_succ, Nat.not_prime_zero, Nat.not_prime_one]

lemma nth_eq (i : ℕ) (hi : i < 1117) : Nat.nth Nat.Prime i = L.getD i 0 := by
  have hall : ∀ x ∈ L, isP x = true := fun x hx => List.all_eq_true.mp L_allP x hx
  have hc : Nat.count Nat.Prime (L.getD i 0) = i := by
    have h := chain_sound L.tail 0 2 (by rw [← L_cons]; exact L_chain) (by decide +kernel)
      (fun x hx => hall x (by rw [L_cons]; exact List.mem_cons_of_mem _ hx)) count_two i
      (by have := L_len; rw [L_cons] at this; simp only [List.length_cons] at this; omega)
    rw [← L_cons] at h; simpa using h
  have hp : (L.getD i 0).Prime := by
    apply isP_sound
    apply hall
    rw [List.getD_eq_getElem _ _ (by rw [L_len]; exact hi)]
    exact List.getElem_mem _
  rw [← hc, Nat.nth_count hp, hc]

set_option maxRecDepth 100000 in
set_option maxRecDepth 100000 in
def W : List ℕ := [
  7, 2, 4, 5, 3, 5, 7, 2, 3, 4, 3, 3, 2, 3, 7, 3, 2, 6, 3, 2, 3, 7, 5, 2, 3, 7, 3, 3, 6, 6, 7, 3, 5, 5, 4, 7, 7, 3, 3, 4,
  5, 3, 6, 2, 11, 2, 6, 2, 12, 6, 3, 2, 5, 6, 7, 2, 3, 4, 7, 3, 3, 7, 7, 7, 5, 11, 6, 8, 3, 3, 5, 4, 3, 3, 2, 3, 2, 7, 3, 2,
  13, 2, 3, 8, 7, 2, 7, 3, 4, 3, 3, 8, 3, 2, 5, 3, 3, 5, 9, 6, 5, 4, 3, 3, 2, 8, 6, 3, 3, 2, 3, 4, 2, 7, 3, 2, 3, 6, 2, 3,
  3, 13, 6, 4, 3, 5, 3, 3, 2, 5, 4, 13, 3, 2, 6, 3, 5, 2, 5, 2, 11, 6, 3, 3, 3, 4, 3, 5, 9, 4, 13, 3, 5, 3, 5, 7, 2, 8, 10, 2,
  3, 3, 8, 3, 5, 2, 9, 4, 2, 3, 4, 2, 3, 13, 6, 6, 5, 5, 7, 3, 2, 3, 6, 3, 3, 4, 6, 6, 6, 2, 10, 2, 3, 3, 3, 3, 4, 2, 11, 2,
  3, 4, 6, 6, 5, 2, 3, 5, 3, 3, 2, 15, 13, 3, 4, 6, 2, 5, 2, 3, 6, 2, 3, 2, 14, 6, 2, 9, 4, 3, 3, 7, 10, 15, 7, 2, 5, 3, 6, 2,
  3, 6, 5, 9, 3, 4, 2, 3, 3, 2, 6, 13, 6, 3, 8, 3, 2, 3, 6, 3, 3, 4, 3, 7, 3, 7, 3, 3, 4, 9, 3, 10, 6, 3, 5, 7, 2, 6, 9, 4,
  2, 6, 3, 5, 7, 4, 6, 2, 4, 12, 7, 7, 3, 2, 4, 3, 3, 3, 2, 10, 3, 2, 3, 14, 3, 6, 6, 7, 2, 8, 4, 2, 8, 8, 3, 3, 5, 5, 6, 5,
  3, 7, 3, 6, 7, 6, 9, 3, 3, 6, 9, 2, 4, 2, 3, 3, 4, 12, 7, 6, 6, 6, 4, 5, 14, 9, 3, 2, 9, 3, 10, 2, 7, 8, 5, 3, 7, 12, 3, 9,
  5, 2, 9, 2, 7, 6, 2, 3, 9, 4, 6, 4, 2, 3, 3, 21, 2, 10, 2, 10, 2, 7, 5, 4, 6, 9, 10, 2, 7, 2, 6, 3, 3, 3, 14, 2, 6, 4, 2, 4,
  3, 2, 3, 4, 2, 6, 5, 6, 6, 4, 4, 12, 3, 12, 3, 2, 3, 3, 6, 5, 3, 9, 4, 3, 6, 14, 6, 2, 3, 3, 5, 3, 4, 2, 4, 6, 3, 2, 4, 7,
  12, 3, 13, 5, 7, 2, 6, 9, 2, 3, 3, 6, 3, 4, 2, 6, 4, 19, 2, 3, 9, 2, 3, 7, 3, 5, 2, 3, 5, 3, 2, 7, 3, 4, 7, 2, 6, 3, 4, 3,
  2, 6, 2, 22, 2, 5, 5, 2, 6, 2, 9, 3, 11, 5, 5, 2, 3, 6, 4, 11, 5, 7, 6, 3, 2, 5, 3, 5, 7, 4, 22, 2, 6, 3, 3, 6, 2, 9, 8, 2,
  3, 3, 7, 7, 7, 5, 3, 6, 2, 3, 3, 2, 9, 3, 5, 3, 10, 3, 3, 2, 3, 9, 4, 4, 5, 3, 2, 17, 7, 2, 3, 3, 6, 3, 9, 4, 6, 9, 9, 5,
  3, 2, 7, 3, 6, 7, 3, 2, 3, 5, 3, 6, 3, 7, 2, 3, 2, 10, 3, 6, 9, 7, 5, 11, 2, 4, 12, 3, 5, 7, 3, 3, 3, 6, 3, 12, 4, 8, 2, 5,
  9, 7, 3, 2, 4, 5, 4, 3, 9, 8, 3, 3, 7, 7, 4, 5, 8, 3, 2, 3, 8, 3, 2, 6, 12, 3, 2, 4, 3, 2, 3, 3, 2, 6, 3, 5, 5, 4, 3, 5,
  10, 3, 3, 2, 4, 6, 2, 15, 2, 3, 3, 3, 3, 6, 9, 4, 3, 6, 2, 13, 3, 7, 3, 6, 3, 4, 7, 7, 6, 3, 3, 2, 3, 8, 4, 2, 6, 2, 4, 3,
  6, 13, 4, 4, 3, 5, 4, 13, 14, 6, 3, 7, 5, 6, 7, 3, 6, 2, 12, 3, 3, 4, 2, 6, 13, 6, 7, 5, 2, 7, 7, 9, 4, 3, 5, 8, 3, 10, 2, 7,
  5, 3, 2, 5, 3, 4, 6, 15, 6, 3, 3, 2, 25, 3, 6, 3, 17, 3, 3, 3, 2, 6, 4, 3, 6, 9, 5, 5, 4, 2, 10, 5, 2, 3, 6, 4, 3, 6, 3, 7,
  11, 2, 8, 4, 4, 2, 7, 2, 3, 7, 5, 9, 4, 2, 6, 2, 13, 2, 8, 4, 7, 2, 5, 9, 6, 3, 3, 2, 15, 6, 3, 3, 7, 9, 2, 4, 2, 3, 4, 7,
  5, 12, 3, 7, 3, 3, 7, 3, 4, 6, 3, 7, 18, 4, 6, 5, 2, 6, 3, 13, 3, 5, 6, 12, 2, 12, 3, 4, 3, 7, 3, 6, 7, 3, 2, 3, 4, 2, 7, 2,
  7, 7, 5, 5, 7, 7, 6, 2, 3, 7, 18, 2, 7, 8, 10, 3, 8, 7, 4, 7, 2, 3, 2, 7, 3, 4, 7, 2, 5, 4, 3, 3, 5, 9, 10, 12, 5, 11, 3, 7,
  5, 6, 3, 6, 8, 7, 7, 2, 4, 6, 6, 3, 6, 6, 20, 5, 3, 3, 2, 7]

def Good (n : ℕ) : Prop :=
  ∃ k, 0 < k ∧ k ^ 2 < n ∧ n - k ^ 2 - 1 < 1117 ∧
    isP (Nat.totient (k ^ 2) + L.getD (n - k ^ 2 - 1) 0) = true

def run : List ℕ → ℕ → List ℕ → Bool
  | [], _, _ => true
  | k :: ws, n, Ld => decide (0 < k) && decide (k ^ 2 < n) && decide (n - k ^ 2 - 1 < 1117) &&
      decide (n - 700 ≤ n - k ^ 2 - 1) &&
      isP (Nat.totient (k ^ 2) + Ld.getD ((n - k ^ 2 - 1) - (n - 700)) 0) &&
      run ws (n + 1) (Ld.drop ((n + 1 - 700) - (n - 700)))

lemma getD_drop (m j : ℕ) : (L.drop m).getD j 0 = L.getD (m + j) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

set_option maxRecDepth 100000 in
lemma run_sound : ∀ (ws : List ℕ) (n : ℕ) (Ld : List ℕ), Ld = L.drop (n - 700) →
    run ws n Ld = true → ∀ t, t < ws.length → Good (n + t) := by
  intro ws
  induction ws with
  | nil => intro n Ld _ _ t ht; simp at ht
  | cons k ws ih =>
    intro n Ld hLd h t ht
    simp only [run, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    rcases t with _ | t
    · rw [hLd, getD_drop, show n - 700 + (n - k ^ 2 - 1 - (n - 700)) = n - k ^ 2 - 1 by omega]
        at h5
      exact ⟨k, h1, h2, h3, h5⟩
    · have hLd' : Ld.drop ((n + 1 - 700) - (n - 700)) = L.drop (n + 1 - 700) := by
        rw [hLd, List.drop_drop, show n - 700 + (n + 1 - 700 - (n - 700)) = n + 1 - 700 by omega]
      have := ih (n + 1) _ hLd' h6 t (by simp only [List.length_cons] at ht; omega)
      rwa [show n + 1 + t = n + (t + 1) by omega] at this

lemma W_len : W.length = 900 := by decide +kernel

lemma table : run W 101 (L.drop (101 - 700)) = true := by decide +kernel

lemma pos_of_good (n : ℕ) (h : Good n) : 0 < a n := by
  obtain ⟨k, h1, h2, h3, h5⟩ := h
  unfold a
  apply (Set.ncard_pos ((Set.finite_Iio n).subset fun j hj => ?_)).mpr
  · refine ⟨k, h1, h2, ?_⟩
    rw [nth_eq _ h3]
    exact isP_sound _ h5
  · obtain ⟨hj0, hj1, _⟩ := hj
    show j < n
    nlinarith

end OMA.P_oeis_a236548_R1_H1

open OMA.P_oeis_a236548_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a236548_R1.H1 := by
  intro n h1 h2
  have h := run_sound W 101 _ rfl table (n - 101) (by rw [W_len]; omega)
  rw [show 101 + (n - 101) = n by omega] at h
  exact pos_of_good n h
