import OMAReductions.R_oeis_a272175_R1
import Mathlib

-- Step oeis-a272175.R1.H1: for 0 < n <= 200 some k > 0 has (k^2 + 1) mod (sum of its distinct primes) = prime(n).

namespace OMA.A272175H1

open OMA.S_oeis_a272175

/-!
Plan. Each `n ≤ 200` gets a witness `k` whose `k ^ 2 + 1` has only prime factors below 10000. The table `W`
lists `k` with the factorization of `k ^ 2 + 1`; `val_pf` turns a checked factorization into the set of prime
factors, so the sum of the distinct primes is a plain list sum. The primes `prime(1), ..., prime(200)` are the
list `2 :: ptab`, certified by walking from each prime to the next (`chain_spec`). Primality is trial division
(`pb`, proved correct below `100 * 100`). The kernel checks the 200 table rows and the prime walk.
-/

/-- Trial division up to 99; decides primality below `100 * 100`. -/
def pb (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range 100).all fun m => decide (m < 2) || decide (p < m * m) || decide (p % m ≠ 0)

theorem pb_iff (p : ℕ) (hp : p < 10000) : pb p = true ↔ p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  unfold pb
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hms hd => ?_⟩
    have hmm : m * m ≤ p := Nat.le_sqrt.mp hms
    have hm100 : m < 100 := by nlinarith
    rcases h m hm100 with (h | h) | h
    · omega
    · omega
    · exact h (Nat.mod_eq_zero_of_dvd hd)
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m _ => ?_⟩
    by_cases h1 : m < 2
    · exact Or.inl (Or.inl h1)
    · by_cases h3 : p < m * m
      · exact Or.inl (Or.inr h3)
      · exact Or.inr fun hmod =>
          h m (by omega) (Nat.le_sqrt.mpr (by omega)) (Nat.dvd_of_mod_eq_zero hmod)

/-- Search upward from `m` for a number passing `pb`. -/
def nxs : ℕ → ℕ → ℕ
  | 0, m => m
  | f + 1, m => if pb m = true then m else nxs f (m + 1)

theorem nxs_spec : ∀ f m, (nxs f m).Prime → nxs f m < 10000 →
    m ≤ nxs f m ∧ ∀ j, m ≤ j → j < nxs f m → ¬ j.Prime := by
  intro f
  induction f with
  | zero => intro m _ _; unfold nxs; exact ⟨le_rfl, fun j h1 h2 => by omega⟩
  | succ f ih =>
    intro m hpr hlt
    unfold nxs at hpr hlt ⊢
    by_cases hb : pb m = true
    · rw [if_pos hb]; exact ⟨le_rfl, fun j h1 h2 => by omega⟩
    · rw [if_neg hb] at hpr hlt ⊢
      obtain ⟨h1, h2⟩ := ih (m + 1) hpr hlt
      refine ⟨by omega, fun j hj1 hj2 => ?_⟩
      by_cases hjm : j = m
      · rw [hjm]; exact fun hpm => hb ((pb_iff m (by omega)).mpr hpm)
      · exact h2 j (by omega) hj2

theorem nth_succ_count {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p + 1 ≤ q)
    (hno : ∀ j, p + 1 ≤ j → j < q → ¬ j.Prime) :
    Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) = q := by
  have h1 : Nat.count Nat.Prime (p + 1) = Nat.count Nat.Prime p + 1 := by
    rw [Nat.count_succ, if_pos hp]
  have h2 : ∀ d, p + 1 + d ≤ q → Nat.count Nat.Prime (p + 1 + d) = Nat.count Nat.Prime (p + 1) := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro h
      rw [← Nat.add_assoc, Nat.count_succ, if_neg (hno _ (by omega) (by omega)), Nat.add_zero,
        ih (by omega)]
  have h3 := h2 (q - (p + 1)) (by omega)
  rw [Nat.add_sub_cancel' hpq] at h3
  rw [← h1, ← h3, Nat.nth_count hq]

/-- Each entry of the list is the next prime after the one before it (starting after `p`). -/
def chainOK : ℕ → List ℕ → Bool
  | _, [] => true
  | p, q :: t => decide (nxs 40 (p + 1) = q) && pb q && decide (q < 10000) && chainOK q t

theorem chain_spec : ∀ (t : List ℕ) (p i : ℕ), p.Prime → Nat.count Nat.Prime p = i →
    chainOK p t = true → ∀ j, j < t.length → Nat.nth Nat.Prime (i + 1 + j) = t.getD j 0 := by
  intro t
  induction t with
  | nil => intro p i _ _ _ j hj; simp at hj
  | cons q t ih =>
    intro p i hp hc hok j hj
    rw [chainOK] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
    have hq : q.Prime := (pb_iff q h3).mp h2
    have hsp := nxs_spec 40 (p + 1) (by rw [h1]; exact hq) (by rw [h1]; exact h3)
    rw [h1] at hsp
    have hn : Nat.nth Nat.Prime (i + 1) = q := by
      rw [← hc]; exact nth_succ_count hp hq hsp.1 hsp.2
    cases j with
    | zero => simpa using hn
    | succ j =>
      have hcq : Nat.count Nat.Prime q = i + 1 := by
        rw [← hn]; exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime _
      have hj' : j < t.length := by simpa using hj
      have key := ih q (i + 1) hq hcq h4 j hj'
      have e : i + 1 + (j + 1) = i + 1 + 1 + j := by omega
      rw [e, key]
      simp

/-- The number with the listed factorization (exponents stored minus one). -/
def val : List (ℕ × ℕ) → ℕ
  | [] => 1
  | x :: t => x.1 ^ (x.2 + 1) * val t

theorem val_pf : ∀ L : List (ℕ × ℕ), (∀ x ∈ L, x.1.Prime) →
    val L ≠ 0 ∧ (val L).primeFactors = (L.map Prod.fst).toFinset := by
  intro L
  induction L with
  | nil => intro _; simp [val]
  | cons x t ih =>
    intro h
    obtain ⟨i1, i2⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx : x.1.Prime := h x List.mem_cons_self
    have hpow : x.1 ^ (x.2 + 1) ≠ 0 := pow_ne_zero _ hx.ne_zero
    rw [val]
    refine ⟨Nat.mul_ne_zero hpow i1, ?_⟩
    rw [Nat.primeFactors_mul hpow i1, Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hx, i2,
      List.map_cons, List.toFinset_cons, Finset.insert_eq]

/-- `prime(2), ..., prime(200)`. -/
def ptab : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223]

/-- Row `n - 1`: the witness `k` for `n` and the factorization of `k ^ 2 + 1` (exponents minus one). -/
def W : List (ℕ × List (ℕ × ℕ)) := [
  (13, [(2, 0), (5, 0), (17, 0)]),
  (3, [(2, 0), (5, 0)]),
  (68, [(5, 2), (37, 0)]),
  (182, [(5, 3), (53, 0)]),
  (5, [(2, 0), (13, 0)]),
  (32, [(5, 1), (41, 0)]),
  (191, [(2, 0), (17, 0), (29, 0), (37, 0)]),
  (333, [(2, 0), (5, 0), (13, 0), (853, 0)]),
  (73, [(2, 0), (5, 0), (13, 0), (41, 0)]),
  (70, [(13, 1), (29, 0)]),
  (1068, [(5, 5), (73, 0)]),
  (132, [(5, 1), (17, 0), (41, 0)]),
  (507, [(2, 0), (5, 1), (53, 0), (97, 0)]),
  (173, [(2, 0), (5, 0), (41, 0), (73, 0)]),
  (774, [(197, 0), (3041, 0)]),
  (50, [(41, 0), (61, 0)]),
  (11, [(2, 0), (61, 0)]),
  (30, [(17, 0), (53, 0)]),
  (1553, [(2, 0), (5, 0), (433, 0), (557, 0)]),
  (3990, [(29, 0), (37, 1), (401, 0)]),
  (338, [(5, 0), (73, 0), (313, 0)]),
  (2307, [(2, 0), (5, 2), (61, 0), (349, 0)]),
  (246, [(73, 0), (829, 0)]),
  (2917, [(2, 0), (5, 0), (13, 0), (29, 0), (37, 0), (61, 0)]),
  (1228, [(5, 0), (17, 0), (113, 0), (157, 0)]),
  (80, [(37, 0), (173, 0)]),
  (14369, [(2, 0), (17, 0), (1601, 0), (3793, 0)]),
  (76, [(53, 0), (109, 0)]),
  (114, [(41, 0), (317, 0)]),
  (1590, [(41, 0), (197, 0), (313, 0)]),
  (2529, [(2, 0), (17, 0), (313, 0), (601, 0)]),
  (100, [(73, 0), (137, 0)]),
  (28, [(5, 0), (157, 0)]),
  (4952, [(5, 0), (37, 0), (41, 0), (53, 0), (61, 0)]),
  (82, [(5, 1), (269, 0)]),
  (659, [(2, 0), (17, 0), (53, 0), (241, 0)]),
  (948, [(5, 0), (17, 0), (97, 0), (109, 0)]),
  (93206, [(857, 0), (2521, 0), (4021, 0)]),
  (2190, [(569, 0), (8429, 0)]),
  (8938, [(5, 0), (17, 0), (349, 0), (2693, 0)]),
  (19, [(2, 0), (181, 0)]),
  (489, [(2, 0), (13, 0), (17, 0), (541, 0)]),
  (18474, [(53, 0), (2273, 0), (2833, 0)]),
  (1968, [(5, 1), (13, 0), (17, 0), (701, 0)]),
  (2941, [(2, 0), (29, 0), (197, 0), (757, 0)]),
  (21124, [(29, 0), (41, 0), (53, 0), (73, 0), (97, 0)]),
  (3549, [(2, 0), (17, 0), (61, 0), (6073, 0)]),
  (1725, [(2, 0), (73, 0), (89, 0), (229, 0)]),
  (64, [(17, 0), (241, 0)]),
  (1382, [(5, 1), (241, 0), (317, 0)]),
  (2540, [(13, 0), (29, 0), (109, 0), (157, 0)]),
  (52571, [(2, 0), (37, 0), (41, 0), (61, 0), (109, 0), (137, 0)]),
  (476, [(13, 0), (29, 0), (601, 0)]),
  (380, [(197, 0), (733, 0)]),
  (614, [(277, 0), (1361, 0)]),
  (18442, [(5, 0), (13, 0), (73, 0), (229, 0), (313, 0)]),
  (4280, [(17, 0), (29, 0), (73, 0), (509, 0)]),
  (1723, [(2, 0), (5, 0), (29, 1), (353, 0)]),
  (1449, [(2, 0), (17, 0), (37, 0), (1669, 0)]),
  (4060, [(89, 1), (2081, 0)]),
  (12238, [(5, 0), (13, 1), (421, 1)]),
  (1084, [(13, 1), (17, 0), (409, 0)]),
  (1254, [(17, 0), (233, 0), (397, 0)]),
  (25, [(2, 0), (313, 0)]),
  (1992, [(5, 0), (37, 0), (89, 0), (241, 0)]),
  (2410, [(13, 0), (17, 0), (41, 0), (641, 0)]),
  (5118, [(5, 1), (53, 1), (373, 0)]),
  (5992, [(5, 0), (97, 0), (181, 0), (409, 0)]),
  (194, [(61, 0), (617, 0)]),
  (1542, [(5, 0), (13, 0), (157, 0), (233, 0)]),
  (8020, [(17, 0), (1097, 0), (3449, 0)]),
  (3066, [(41, 0), (113, 0), (2029, 0)]),
  (5111, [(2, 0), (53, 0), (281, 0), (877, 0)]),
  (6135, [(2, 0), (173, 0), (181, 0), (601, 0)]),
  (687, [(2, 0), (5, 0), (109, 0), (433, 0)]),
  (756, [(521, 0), (1097, 0)]),
  (106, [(17, 0), (661, 0)]),
  (1902, [(5, 0), (29, 0), (61, 0), (409, 0)]),
  (856, [(89, 0), (8233, 0)]),
  (2892, [(5, 0), (37, 0), (53, 0), (853, 0)]),
  (29, [(2, 0), (421, 0)]),
  (5270, [(13, 0), (53, 0), (173, 0), (233, 0)]),
  (1234, [(421, 0), (3617, 0)]),
  (2448, [(5, 0), (29, 0), (37, 0), (1117, 0)]),
  (23252, [(5, 0), (13, 1), (17, 0), (61, 0), (617, 0)]),
  (38303, [(2, 0), (5, 0), (13, 0), (41, 0), (409, 0), (673, 0)]),
  (10418, [(5, 1), (13, 0), (53, 0), (6301, 0)]),
  (9307, [(2, 0), (5, 2), (317, 0), (1093, 0)]),
  (4393, [(2, 0), (5, 1), (109, 0), (3541, 0)]),
  (2779, [(2, 0), (41, 0), (53, 0), (1777, 0)]),
  (1258, [(5, 0), (113, 0), (2801, 0)]),
  (44986, [(17, 0), (37, 0), (41, 0), (97, 0), (809, 0)]),
  (2451, [(2, 0), (41, 0), (61, 0), (1201, 0)]),
  (583, [(2, 0), (5, 0), (41, 0), (829, 0)]),
  (4769, [(2, 0), (61, 0), (277, 0), (673, 0)]),
  (12145, [(2, 0), (41, 1), (73, 0), (601, 0)]),
  (11298, [(5, 0), (29, 0), (317, 0), (2777, 0)]),
  (52, [(5, 0), (541, 0)]),
  (2253, [(2, 0), (5, 0), (97, 0), (5233, 0)]),
  (1268, [(5, 1), (73, 0), (881, 0)]),
  (516, [(449, 0), (593, 0)]),
  (4338, [(5, 0), (29, 0), (233, 0), (557, 0)]),
  (5609, [(2, 0), (29, 0), (313, 0), (1733, 0)]),
  (1226, [(509, 0), (2953, 0)]),
  (32512, [(5, 0), (53, 0), (73, 0), (101, 0), (541, 0)]),
  (2143, [(2, 0), (5, 1), (53, 0), (1733, 0)]),
  (414, [(101, 0), (1697, 0)]),
  (3769, [(2, 0), (73, 0), (149, 0), (653, 0)]),
  (5630, [(37, 0), (181, 0), (4733, 0)]),
  (45360, [(17, 0), (73, 0), (313, 0), (5297, 0)]),
  (17684, [(17, 0), (4289, 1)]),
  (5478, [(5, 0), (13, 1), (17, 0), (2089, 0)]),
  (3872, [(5, 0), (17, 0), (233, 0), (757, 0)]),
  (174922, [(5, 0), (101, 0), (197, 0), (457, 0), (673, 0)]),
  (647, [(2, 0), (5, 0), (41, 0), (1021, 0)]),
  (3839, [(2, 0), (53, 0), (257, 0), (541, 0)]),
  (269051, [(2, 0), (41, 0), (53, 0), (73, 0), (401, 0), (569, 0)]),
  (2449, [(2, 0), (13, 0), (389, 0), (593, 0)]),
  (58, [(5, 0), (673, 0)]),
  (12376, [(173, 0), (593, 0), (1493, 0)]),
  (6950, [(13, 0), (37, 0), (137, 0), (733, 0)]),
  (354, [(113, 0), (1109, 0)]),
  (897, [(2, 0), (5, 0), (17, 0), (4733, 0)]),
  (18139, [(2, 0), (241, 0), (409, 0), (1669, 0)]),
  (4757, [(2, 0), (5, 1), (101, 0), (4481, 0)]),
  (670, [(593, 0), (757, 0)]),
  (6404, [(13, 0), (1493, 0), (2113, 0)]),
  (5042, [(5, 0), (701, 0), (7253, 0)]),
  (4229, [(2, 0), (17, 0), (229, 0), (2297, 0)]),
  (8612, [(5, 0), (61, 0), (241, 0), (1009, 0)]),
  (23170, [(349, 0), (409, 0), (3761, 0)]),
  (50692, [(5, 0), (13, 0), (101, 0), (509, 0), (769, 0)]),
  (121872, [(5, 0), (37, 0), (173, 0), (389, 0), (1193, 0)]),
  (14991, [(2, 0), (37, 0), (1709, 0), (1777, 0)]),
  (3400, [(2797, 0), (4133, 0)]),
  (2861, [(2, 0), (41, 0), (173, 0), (577, 0)]),
  (472, [(5, 0), (17, 0), (2621, 0)]),
  (8804, [(29, 0), (277, 0), (9649, 0)]),
  (5594, [(73, 0), (401, 0), (1069, 0)]),
  (97643, [(2, 0), (5, 1), (421, 0), (673, 1)]),
  (504, [(389, 0), (653, 0)]),
  (17744, [(17, 0), (41, 0), (197, 0), (2293, 0)]),
  (82923, [(2, 0), (5, 0), (29, 0), (37, 0), (197, 0), (3253, 0)]),
  (15140, [(13, 2), (101, 0), (1033, 0)]),
  (4942, [(5, 0), (29, 0), (389, 0), (433, 0)]),
  (4088, [(5, 0), (677, 0), (4937, 0)]),
  (14938, [(5, 0), (73, 0), (101, 0), (6053, 0)]),
  (220, [(29, 0), (1669, 0)]),
  (345683, [(2, 0), (5, 0), (229, 0), (233, 0), (281, 0), (797, 0)]),
  (17347, [(2, 0), (5, 0), (13, 0), (37, 0), (73, 0), (857, 0)]),
  (1152, [(5, 0), (13, 0), (17, 0), (1201, 0)]),
  (140, [(17, 0), (1153, 0)]),
  (2319, [(2, 0), (13, 0), (397, 0), (521, 0)]),
  (32461, [(2, 0), (401, 0), (1013, 0), (1297, 0)]),
  (11709, [(2, 0), (17, 0), (1297, 0), (3109, 0)]),
  (1846, [(733, 0), (4649, 0)]),
  (4751, [(2, 0), (89, 0), (173, 0), (733, 0)]),
  (884, [(193, 0), (4049, 0)]),
  (366, [(97, 0), (1381, 0)]),
  (290, [(37, 0), (2273, 0)]),
  (37381, [(2, 0), (397, 0), (541, 0), (3253, 0)]),
  (172218, [(5, 1), (421, 0), (613, 0), (4597, 0)]),
  (31233, [(2, 0), (5, 0), (17, 0), (41, 0), (173, 0), (809, 0)]),
  (60978, [(5, 0), (13, 0), (181, 0), (317, 0), (997, 0)]),
  (372, [(5, 0), (13, 0), (2129, 0)]),
  (640, [(149, 0), (2749, 0)]),
  (6616, [(73, 0), (109, 0), (5501, 0)]),
  (5408, [(5, 0), (37, 0), (149, 0), (1061, 0)]),
  (168, [(5, 1), (1129, 0)]),
  (31406, [(53, 0), (97, 0), (173, 0), (1109, 0)]),
  (836, [(701, 0), (997, 0)]),
  (7895, [(2, 0), (113, 0), (389, 0), (709, 0)]),
  (1834, [(1249, 0), (2693, 0)]),
  (6856, [(13, 0), (29, 0), (41, 0), (3041, 0)]),
  (546, [(241, 0), (1237, 0)]),
  (15692, [(5, 0), (97, 0), (113, 0), (4493, 0)]),
  (27294, [(193, 0), (1613, 0), (2393, 0)]),
  (8557, [(2, 0), (5, 2), (173, 0), (1693, 0)]),
  (126435, [(2, 0), (37, 0), (41, 0), (53, 0), (89, 0), (1117, 0)]),
  (390, [(89, 0), (1709, 0)]),
  (10725, [(2, 0), (61, 0), (569, 0), (1657, 0)]),
  (21800, [(73, 0), (829, 0), (7853, 0)]),
  (37130, [(53, 0), (73, 0), (349, 0), (1021, 0)]),
  (22118, [(5, 1), (13, 0), (257, 0), (5857, 0)]),
  (790, [(281, 0), (2221, 0)]),
  (32432, [(5, 2), (17, 0), (137, 0), (3613, 0)]),
  (4969, [(2, 0), (97, 0), (137, 0), (929, 0)]),
  (15771, [(2, 0), (53, 0), (1373, 0), (1709, 0)]),
  (10648, [(5, 0), (97, 0), (157, 0), (1489, 0)]),
  (1480, [(457, 0), (4793, 0)]),
  (17307, [(2, 0), (5, 2), (809, 0), (1481, 0)]),
  (3584, [(29, 0), (233, 0), (1901, 0)]),
  (3541, [(2, 0), (13, 0), (277, 0), (1741, 0)]),
  (550, [(113, 0), (2677, 0)]),
  (5581, [(2, 0), (37, 0), (337, 0), (1249, 0)]),
  (2725, [(2, 0), (13, 0), (89, 0), (3209, 0)]),
  (6042, [(5, 0), (821, 0), (8893, 0)]),
  (3258, [(5, 0), (13, 0), (73, 0), (2237, 0)]),
  (8844, [(17, 0), (2137, 0), (2153, 0)]),
  (16546, [(293, 0), (449, 0), (2081, 0)])]

theorem tab_spec (hch : chainOK 2 ptab = true) (j : ℕ) (hj : j < 200) :
    Nat.nth Nat.Prime j = (2 :: ptab).getD j 0 := by
  cases j with
  | zero => simp [Nat.nth_prime_zero_eq_two]
  | succ j =>
    have hc0 : Nat.count Nat.Prime 2 = 0 := by decide
    have hlen : ptab.length = 199 := by decide +kernel
    have key := chain_spec ptab 2 0 Nat.prime_two hc0 hch j (by omega)
    have e : j + 1 = 0 + 1 + j := by omega
    rw [List.getD_cons_succ, e, key]

/-- Row check: `k` is positive, the factorization is right, its primes are prime and distinct, and the residue
is the wanted prime. -/
def ent (n k : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  decide (0 < k) && decide (k ^ 2 + 1 = val L) && (L.all fun x => pb x.1 && decide (x.1 < 10000)) &&
    decide ((L.map Prod.fst).Nodup) && decide (val L % (L.map Prod.fst).sum = (2 :: ptab).getD (n - 1) 0)

theorem ent_spec (n k : ℕ) (L : List (ℕ × ℕ)) (hn1 : 1 ≤ n) (hn2 : n ≤ 200)
    (hch : chainOK 2 ptab = true) (h : ent n k L = true) :
    ∃ k : ℕ, 0 < k ∧ (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = pr n := by
  unfold ent at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hpr : ∀ x ∈ L, x.1.Prime := fun x hx => (pb_iff _ (h3 x hx).2).mp (h3 x hx).1
  obtain ⟨-, hpf⟩ := val_pf L hpr
  refine ⟨k, h1, ?_⟩
  rw [h2, hpf, List.sum_toFinset _ h4, List.map_id', h5]
  unfold pr
  rw [tab_spec hch (n - 1) (by omega)]

def okAt (i : ℕ) : Bool := ent (i + 1) (W.getD i (0, [])).1 (W.getD i (0, [])).2

def allok (lo len : ℕ) : Bool := (List.range len).all fun i => okAt (lo + i)

theorem blk (lo len : ℕ) (h : allok lo len = true) (i : ℕ) (h1 : lo ≤ i) (h2 : i < lo + len) :
    okAt i = true := by
  have h3 := List.all_eq_true.mp h (i - lo) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_cancel' h1] at h3

def cp : PLift (chainOK 2 ptab = true) := ⟨by decide +kernel⟩
def c0 : PLift (allok 0 50 = true) := ⟨by decide +kernel⟩
def c1 : PLift (allok 50 50 = true) := ⟨by decide +kernel⟩
def c2 : PLift (allok 100 50 = true) := ⟨by decide +kernel⟩
def c3 : PLift (allok 150 50 = true) := ⟨by decide +kernel⟩

theorem fin : ∀ n : ℕ, 0 < n → n ≤ 200 →
    ∃ k : ℕ, 0 < k ∧ (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = pr n := by
  intro n h1 h2
  have hok : okAt (n - 1) = true := by
    have hcase : n - 1 < 50 ∨ (50 ≤ n - 1 ∧ n - 1 < 100) ∨ (100 ≤ n - 1 ∧ n - 1 < 150) ∨
        (150 ≤ n - 1 ∧ n - 1 < 200) := by omega
    rcases hcase with h | h | h | h
    · exact blk 0 50 c0.down _ (by omega) (by omega)
    · exact blk 50 50 c1.down _ (by omega) (by omega)
    · exact blk 100 50 c2.down _ (by omega) (by omega)
    · exact blk 150 50 c3.down _ (by omega) (by omega)
  unfold okAt at hok
  rw [Nat.sub_add_cancel h1] at hok
  exact ent_spec n _ _ h1 h2 cp.down hok

end OMA.A272175H1

theorem OMA.solution : OMA.R_oeis_a272175_R1.H1 := OMA.A272175H1.fin
