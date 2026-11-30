import OMAReductions.R_OeisA92243_conjecture2_R1

-- Step OeisA92243.conjecture2.R1.H1: the prime-gap score through index one million.
-- Credit: @cesaregardito

/-! We certify the least score while enumerating all primes below 15485868. Each
16384-integer block stores proper multiples of small primes in a bitmask. The scan
can skip up to eight composites at a time. The running minimum extends the state
invariant of the merged proof of A092243 conjecture 1 (PR #1002). -/

namespace OMA.GapFloor

private def powers (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | r+1 => let a := powers d r; a ||| (a <<< (d * 2^r))

private theorem powers_bit {d : ℕ} (hd : 0 < d) (r i : ℕ) :
    (powers d r).testBit i = true ↔ i < d*2^r ∧ d ∣ i := by
  induction r generalizing i with
  | zero =>
    have h1 : (1 : ℕ).testBit i = decide (0 = i) := Nat.testBit_two_pow (n := 0)
    simp only [powers, h1, decide_eq_true_eq, pow_zero, mul_one]
    constructor
    · rintro rfl
      exact ⟨hd, dvd_zero _⟩
    · rintro ⟨hi, hdi⟩
      by_contra h
      have := Nat.le_of_dvd (by omega : 0 < i) hdi
      omega
  | succ r ih =>
    rw [powers, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, ih, ih, pow_succ, ← Nat.mul_assoc]
    by_cases hi : d*2^r ≤ i
    · rw [Nat.dvd_sub_iff_left hi (dvd_mul_right d (2^r))]
      omega
    · omega

private def rowMask (b : ℕ) (dr : ℕ × ℕ) : ℕ :=
  let bits := powers dr.1 dr.2 >>> (b % dr.1)
  if b ≤ dr.1 then bits ^^^ (2 ^ (dr.1-b)) else bits

private theorem rowMask_bit {b d r i : ℕ} (hd : 0 < d) (hi : i < 16384)
    (hw : 16384+d ≤ d*2^r) :
    (rowMask b (d,r)).testBit i = true ↔ d ∣ b+i ∧ d ≠ b+i := by
  have hb := Nat.mod_lt b hd
  have he : (powers d r >>> (b % d)).testBit i = true ↔ d ∣ b+i := by
    rw [Nat.testBit_shiftRight, powers_bit hd, and_iff_right (by omega)]
    simp only [Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod]
  unfold rowMask
  dsimp only
  split
  next hh =>
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases hdi : d-b = i
    · have hdb : d = b+i := by omega
      have hbit := he.mpr (hdb ▸ dvd_refl _)
      rw [hbit, hdi]
      simp [hdb]
    · simp only [hdi, decide_false, Bool.xor_false]
      rw [he, and_iff_left (by omega)]
  next hh => exact he.trans (and_iff_left (by omega)).symm

private def marks (rows : List (ℕ × ℕ)) (b : ℕ) :=
  rows.foldl (fun acc dr ↦ acc ||| rowMask b dr) 0

private theorem fold_bit (rs : List (ℕ × ℕ)) (b i acc : ℕ) :
    (rs.foldl (fun (z : ℕ) dr ↦ z ||| rowMask b dr) acc).testBit i = true ↔
      acc.testBit i = true ∨ ∃ dr ∈ rs, (rowMask b dr).testBit i = true := by
  induction rs generalizing acc with
  | nil => simp
  | cons a rs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨dr, hr, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a, Or.inl rfl, h⟩
      · exact Or.inr ⟨dr, Or.inr hr, h⟩
    · rintro (h | ⟨dr, rfl | hr, h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨dr, hr, h⟩

private theorem marks_spec {rs : List (ℕ × ℕ)} {b i : ℕ}
    (hrows : ∀ dr ∈ rs, 2 ≤ dr.1 ∧ 16384+dr.1 ≤ dr.1*2^dr.2)
    (hcover : ∀ p : ℕ, p.Prime → p < 4001 → ∃ r, (p,r) ∈ rs)
    (hb : 6 ≤ b) (hi : i < 16384) (hhi : b+i < 16000000) :
    (marks rs b).testBit i = true ↔ ¬ (b+i).Prime := by
  simp only [marks, fold_bit, Nat.zero_testBit, Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨⟨d,r⟩, hr, h⟩ hp
    obtain ⟨hd,hw⟩ := hrows (d,r) hr
    obtain ⟨hm,hn⟩ := (rowMask_bit (by exact Nat.zero_lt_of_lt hd) hi hw).mp h
    exact (hp.eq_one_or_self_of_dvd d hm).elim (by dsimp at hd; omega) hn
  · intro hc
    let p := (b+i).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hs : p^2 ≤ b+i := Nat.minFac_sq_le_self (by omega) hc
    have hsmall : p < 4001 := by
      by_contra! h
      have := Nat.pow_le_pow_left h 2
      omega
    obtain ⟨r,hr⟩ := hcover p hp hsmall
    refine ⟨(p,r), hr, (rowMask_bit hp.pos hi (hrows (p,r) hr).2).mpr ⟨Nat.minFac_dvd _, ?_⟩⟩
    exact ((Nat.not_prime_iff_minFac_lt (by omega)).mp hc).ne

private def sieveRows : List (ℕ × ℕ) := [
  (2,14), (3,13), (5,12), (7,12), (11,11), (13,11), (17,10), (19,10), (23,10), (29,10),
  (31,10), (37,9), (41,9), (43,9), (47,9), (53,9), (59,9), (61,9), (67,8), (71,8),
  (73,8), (79,8), (83,8), (89,8), (97,8), (101,8), (103,8), (107,8), (109,8), (113,8),
  (127,8), (131,7), (137,7), (139,7), (149,7), (151,7), (157,7), (163,7), (167,7), (173,7),
  (179,7), (181,7), (191,7), (193,7), (197,7), (199,7), (211,7), (223,7), (227,7), (229,7),
  (233,7), (239,7), (241,7), (251,7), (257,7), (263,6), (269,6), (271,6), (277,6), (281,6),
  (283,6), (293,6), (307,6), (311,6), (313,6), (317,6), (331,6), (337,6), (347,6), (349,6),
  (353,6), (359,6), (367,6), (373,6), (379,6), (383,6), (389,6), (397,6), (401,6), (409,6),
  (419,6), (421,6), (431,6), (433,6), (439,6), (443,6), (449,6), (457,6), (461,6), (463,6),
  (467,6), (479,6), (487,6), (491,6), (499,6), (503,6), (509,6), (521,6), (523,6), (541,5),
  (547,5), (557,5), (563,5), (569,5), (571,5), (577,5), (587,5), (593,5), (599,5), (601,5),
  (607,5), (613,5), (617,5), (619,5), (631,5), (641,5), (643,5), (647,5), (653,5), (659,5),
  (661,5), (673,5), (677,5), (683,5), (691,5), (701,5), (709,5), (719,5), (727,5), (733,5),
  (739,5), (743,5), (751,5), (757,5), (761,5), (769,5), (773,5), (787,5), (797,5), (809,5),
  (811,5), (821,5), (823,5), (827,5), (829,5), (839,5), (853,5), (857,5), (859,5), (863,5),
  (877,5), (881,5), (883,5), (887,5), (907,5), (911,5), (919,5), (929,5), (937,5), (941,5),
  (947,5), (953,5), (967,5), (971,5), (977,5), (983,5), (991,5), (997,5), (1009,5), (1013,5),
  (1019,5), (1021,5), (1031,5), (1033,5), (1039,5), (1049,5), (1051,5), (1061,5), (1063,5), (1069,5),
  (1087,5), (1091,5), (1093,4), (1097,4), (1103,4), (1109,4), (1117,4), (1123,4), (1129,4), (1151,4),
  (1153,4), (1163,4), (1171,4), (1181,4), (1187,4), (1193,4), (1201,4), (1213,4), (1217,4), (1223,4),
  (1229,4), (1231,4), (1237,4), (1249,4), (1259,4), (1277,4), (1279,4), (1283,4), (1289,4), (1291,4),
  (1297,4), (1301,4), (1303,4), (1307,4), (1319,4), (1321,4), (1327,4), (1361,4), (1367,4), (1373,4),
  (1381,4), (1399,4), (1409,4), (1423,4), (1427,4), (1429,4), (1433,4), (1439,4), (1447,4), (1451,4),
  (1453,4), (1459,4), (1471,4), (1481,4), (1483,4), (1487,4), (1489,4), (1493,4), (1499,4), (1511,4),
  (1523,4), (1531,4), (1543,4), (1549,4), (1553,4), (1559,4), (1567,4), (1571,4), (1579,4), (1583,4),
  (1597,4), (1601,4), (1607,4), (1609,4), (1613,4), (1619,4), (1621,4), (1627,4), (1637,4), (1657,4),
  (1663,4), (1667,4), (1669,4), (1693,4), (1697,4), (1699,4), (1709,4), (1721,4), (1723,4), (1733,4),
  (1741,4), (1747,4), (1753,4), (1759,4), (1777,4), (1783,4), (1787,4), (1789,4), (1801,4), (1811,4),
  (1823,4), (1831,4), (1847,4), (1861,4), (1867,4), (1871,4), (1873,4), (1877,4), (1879,4), (1889,4),
  (1901,4), (1907,4), (1913,4), (1931,4), (1933,4), (1949,4), (1951,4), (1973,4), (1979,4), (1987,4),
  (1993,4), (1997,4), (1999,4), (2003,4), (2011,4), (2017,4), (2027,4), (2029,4), (2039,4), (2053,4),
  (2063,4), (2069,4), (2081,4), (2083,4), (2087,4), (2089,4), (2099,4), (2111,4), (2113,4), (2129,4),
  (2131,4), (2137,4), (2141,4), (2143,4), (2153,4), (2161,4), (2179,4), (2203,4), (2207,4), (2213,4),
  (2221,4), (2237,4), (2239,4), (2243,4), (2251,4), (2267,4), (2269,4), (2273,4), (2281,4), (2287,4),
  (2293,4), (2297,4), (2309,4), (2311,4), (2333,4), (2339,4), (2341,3), (2347,3), (2351,3), (2357,3),
  (2371,3), (2377,3), (2381,3), (2383,3), (2389,3), (2393,3), (2399,3), (2411,3), (2417,3), (2423,3),
  (2437,3), (2441,3), (2447,3), (2459,3), (2467,3), (2473,3), (2477,3), (2503,3), (2521,3), (2531,3),
  (2539,3), (2543,3), (2549,3), (2551,3), (2557,3), (2579,3), (2591,3), (2593,3), (2609,3), (2617,3),
  (2621,3), (2633,3), (2647,3), (2657,3), (2659,3), (2663,3), (2671,3), (2677,3), (2683,3), (2687,3),
  (2689,3), (2693,3), (2699,3), (2707,3), (2711,3), (2713,3), (2719,3), (2729,3), (2731,3), (2741,3),
  (2749,3), (2753,3), (2767,3), (2777,3), (2789,3), (2791,3), (2797,3), (2801,3), (2803,3), (2819,3),
  (2833,3), (2837,3), (2843,3), (2851,3), (2857,3), (2861,3), (2879,3), (2887,3), (2897,3), (2903,3),
  (2909,3), (2917,3), (2927,3), (2939,3), (2953,3), (2957,3), (2963,3), (2969,3), (2971,3), (2999,3),
  (3001,3), (3011,3), (3019,3), (3023,3), (3037,3), (3041,3), (3049,3), (3061,3), (3067,3), (3079,3),
  (3083,3), (3089,3), (3109,3), (3119,3), (3121,3), (3137,3), (3163,3), (3167,3), (3169,3), (3181,3),
  (3187,3), (3191,3), (3203,3), (3209,3), (3217,3), (3221,3), (3229,3), (3251,3), (3253,3), (3257,3),
  (3259,3), (3271,3), (3299,3), (3301,3), (3307,3), (3313,3), (3319,3), (3323,3), (3329,3), (3331,3),
  (3343,3), (3347,3), (3359,3), (3361,3), (3371,3), (3373,3), (3389,3), (3391,3), (3407,3), (3413,3),
  (3433,3), (3449,3), (3457,3), (3461,3), (3463,3), (3467,3), (3469,3), (3491,3), (3499,3), (3511,3),
  (3517,3), (3527,3), (3529,3), (3533,3), (3539,3), (3541,3), (3547,3), (3557,3), (3559,3), (3571,3),
  (3581,3), (3583,3), (3593,3), (3607,3), (3613,3), (3617,3), (3623,3), (3631,3), (3637,3), (3643,3),
  (3659,3), (3671,3), (3673,3), (3677,3), (3691,3), (3697,3), (3701,3), (3709,3), (3719,3), (3727,3),
  (3733,3), (3739,3), (3761,3), (3767,3), (3769,3), (3779,3), (3793,3), (3797,3), (3803,3), (3821,3),
  (3823,3), (3833,3), (3847,3), (3851,3), (3853,3), (3863,3), (3877,3), (3881,3), (3889,3), (3907,3),
  (3911,3), (3917,3), (3919,3), (3923,3), (3929,3), (3931,3), (3943,3), (3947,3), (3967,3), (3989,3)]

set_option maxRecDepth 8192 in
private theorem rows_ok : ∀ dr ∈ sieveRows, 2 ≤ dr.1 ∧ 16384+dr.1 ≤ dr.1*2^dr.2 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem divides_small : ((List.range 3999).all fun i ↦
    sieveRows.any (fun dr ↦ (i+2) % dr.1 == 0)) = true := by decide +kernel

private theorem cover_small (p : ℕ) (hp : p.Prime) (hlt : p < 4001) :
    ∃ r, (p,r) ∈ sieveRows := by
  have h2 := hp.two_le
  have h := List.all_eq_true.mp divides_small (p-2) (List.mem_range.mpr (by omega))
  obtain ⟨⟨q,r⟩,hr,hd⟩ := List.any_eq_true.mp h
  have hq : 2 ≤ q := (rows_ok _ hr).1
  have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero (by
    simpa only [Nat.sub_add_cancel h2, beq_iff_eq] using hd)
  obtain rfl := (hp.eq_one_or_self_of_dvd q hdvd).resolve_left (by omega)
  exact ⟨r,hr⟩

private def byteJump (x : Nat) := (x ^^^ (x+1)).log2

private def jump (bits : Nat) : Nat := byteJump (bits % 256)

set_option maxRecDepth 2048 in
private theorem byteJump_table : ∀ k : Fin 256,
    byteJump k.val ≤ 8 ∧
    (∀ i : Fin 8, i.val < byteJump k.val → k.val.testBit i.val = true) ∧
    (byteJump k.val < 8 → k.val.testBit (byteJump k.val) = false) := by
  decide +kernel

private theorem jump_le (bits : Nat) : jump bits ≤ 8 :=
  (byteJump_table ⟨bits % 256, Nat.mod_lt _ (by decide)⟩).1

private theorem testBit_byte (bits i : Nat) (hi : i < 8) :
    (bits % 256).testBit i = bits.testBit i := by
  exact (Nat.testBit_mod_two_pow bits 8 i).trans (by simp only [hi, decide_true, Bool.true_and])

private theorem jump_before (bits i : Nat) (h : i < jump bits) : bits.testBit i = true := by
  have hi := Nat.lt_of_lt_of_le h (jump_le bits)
  rw [← testBit_byte bits i hi]
  exact (byteJump_table ⟨bits % 256, Nat.mod_lt _ (by decide)⟩).2.1 ⟨i,hi⟩ h

private theorem jump_zero (bits : Nat) (h : jump bits < 8) :
    bits.testBit (jump bits) = false := by
  rw [← testBit_byte bits (jump bits) h]
  exact (byteJump_table ⟨bits % 256, Nat.mod_lt _ (by decide)⟩).2.2 h

private def scan (stop : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Int → Int → Nat × Nat × Nat × Int × Int
  | 0, _, _, i, p, g, a, m => (i,p,g,a,m)
  | k+1, bits, n, i, p, g, a, m =>
    let j := jump bits
    let q := n+j
    if stop ≤ q then (i,p,g,a,m) else
      if j=8 then scan stop k (bits >>> 8) q i p g a m else
      let h := q-p
      let v := if h < g then a-1 else if h=g then a else a+1
      scan stop k (bits >>> (j+1)) (q+1) (i+1) q h v (min m v)

private structure Valid (n : ℕ) (s : ℕ × ℕ × ℕ × ℤ × ℤ) : Prop where
  indexGE : 2 ≤ s.1
  count : Nat.count Nat.Prime n = s.1 + 1
  last : Nat.nth Nat.Prime s.1 = s.2.1
  gap : OeisA92243.primeGap s.1 = s.2.2.1
  score : OeisA92243.a s.1 = s.2.2.2.1
  bound : ∀ k, k ≤ s.1 → s.2.2.2.2 ≤ OeisA92243.a k

private theorem initialValid : Valid 6 (2,5,2,1,0) := by
  refine ⟨by decide, by decide +kernel, Nat.nth_prime_two_eq_five, ?_, OeisA92243.a_2, ?_⟩
  · simp [OeisA92243.primeGap, Nat.nth_prime_two_eq_five, Nat.nth_prime_one_eq_three]
  · intro n hn
    change n ≤ 2 at hn
    change 0 ≤ OeisA92243.a n
    have cases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases cases with rfl | rfl | rfl <;>
      simp [OeisA92243.a_0, OeisA92243.a_1, OeisA92243.a_2]

private theorem countSkip (b len : ℕ) (hc : ∀ j, j < len → ¬(b+j).Prime) :
    Nat.count Nat.Prime (b+len) = Nat.count Nat.Prime b := by
  induction len with
  | zero => rfl
  | succ l ih =>
    rw [show b + (l+1) = (b+l)+1 by omega, Nat.count_succ,
      if_neg (hc l (by omega)), Nat.add_zero]
    exact ih fun j hj => hc j (by omega)

private theorem validSkip {b len : ℕ} {s : ℕ × ℕ × ℕ × ℤ × ℤ} (h : Valid b s)
    (hc : ∀ j, j < len → ¬(b+j).Prime) : Valid (b+len) s :=
  ⟨h.indexGE, (countSkip b len hc).trans h.count, h.last, h.gap, h.score, h.bound⟩

private theorem scoreSucc {i : ℕ} (hi : 2 ≤ i) :
    OeisA92243.a (i+1) = OeisA92243.a i +
      ((OeisA92243.primeGap (i+1) : ℤ) - (OeisA92243.primeGap i : ℤ)).sign := by
  unfold OeisA92243.a
  rw [if_neg (by omega), if_neg (by omega), Finset.sum_Icc_succ_top (by omega)]
  simp

private theorem validPrime {b i p g : ℕ} {a m : ℤ} (h : Valid b (i,p,g,a,m)) (hp : b.Prime) :
    let d := b-p
    let v := if d < g then a-1 else if d=g then a else a+1
    Valid (b+1) (i+1,b,d,v,min m v) := by
  dsimp only
  have hn : Nat.nth Nat.Prime (i+1) = b := by
    have hc : Nat.count Nat.Prime b = i+1 := h.count
    rw [← hc]
    exact Nat.nth_count hp
  have hg : OeisA92243.primeGap (i+1) = b-p := by
    simp only [OeisA92243.primeGap, hn, Nat.add_sub_cancel, h.last]
  let v := if b-p < g then a-1 else if b-p=g then a else a+1
  have hs : OeisA92243.a (i+1) = v := by
    rw [scoreSucc h.indexGE, hg, h.gap, h.score]
    dsimp only [v, Prod.fst, Prod.snd]
    split_ifs with hlt heq
    · rw [Int.sign_eq_neg_one_of_neg (by omega)]
      omega
    · subst g
      simp
    · rw [Int.sign_eq_one_of_pos (by omega)]
  refine ⟨by have := h.indexGE; change 2 ≤ i at this; change 2 ≤ i+1; omega, ?_, hn, hg, hs, ?_⟩
  · rw [Nat.count_succ, if_pos hp, h.count]
  · intro k hk
    change k ≤ i + 1 at hk
    change min m v ≤ OeisA92243.a k
    by_cases hki : k ≤ i
    · exact (min_le_left m v).trans (h.bound k hki)
    · have : k = i+1 := by omega
      rw [this, hs]
      exact min_le_right m v

private theorem validScan {stop fuel bits b i p g : ℕ} {a m : ℤ}
    (h : Valid b (i,p,g,a,m)) (hle : b ≤ stop) (hf : stop-b ≤ fuel)
    (hb : ∀ j, j < stop-b → (bits.testBit j = true ↔ ¬(b+j).Prime)) :
    Valid stop (scan stop fuel bits b i p g a m) := by
  induction fuel generalizing bits b i p g a m with
  | zero =>
    have : b = stop := by omega
    subst b
    exact h
  | succ f ih =>
    let j := jump bits
    let q := b+j
    have hj : j ≤ 8 := jump_le bits
    have hc (r : ℕ) (hr : r < j) (hrb : r < stop-b) : ¬(b+r).Prime :=
      (hb r hrb).mp (jump_before bits r hr)
    rw [scan]
    change Valid stop (if stop ≤ q then _ else if j = 8 then _ else _)
    split_ifs with hstop hjump
    · have hs := validSkip (len := stop-b) h fun r hr => hc r (by dsimp [q] at hstop; omega) hr
      rwa [show b+(stop-b) = stop by omega] at hs
    · have hq : q < stop := by omega
      have hs : Valid q (i,p,g,a,m) := validSkip h fun r hr => hc r hr (by dsimp [q] at hq; omega)
      apply ih hs hq.le (by dsimp [q]; omega)
      intro r hr
      rw [Nat.testBit_shiftRight]
      have he : q+r = b+(8+r) := by dsimp [q]; omega
      rw [he]
      exact hb _ (by dsimp [q] at hr; omega)
    · have hq : q < stop := by omega
      have hs : Valid q (i,p,g,a,m) := validSkip h fun r hr => hc r hr (by dsimp [q] at hq; omega)
      have hp : q.Prime := by
        by_contra hnp
        have htrue := (hb j (by dsimp [q] at hq; omega)).mpr hnp
        have hfalse := jump_zero bits (by change j < 8; omega)
        rw [show jump bits = j by rfl, htrue] at hfalse
        contradiction
      apply ih (validPrime hs hp) (by omega) (by dsimp [q]; omega)
      intro r hr
      rw [Nat.testBit_shiftRight]
      have he : (q+1)+r = b+((j+1)+r) := by dsimp [q]; omega
      rw [he]
      exact hb _ (by dsimp [q] at hr; omega)

private theorem validBlock {start stop bits i p g : ℕ} {a m : ℤ} {result : ℕ × ℕ × ℕ × ℤ × ℤ}
    (hs : Valid start (i,p,g,a,m)) (hle : start ≤ stop)
    (hbits : ∀ j, j < stop-start → (bits.testBit j = true ↔ ¬(start+j).Prime))
    (hscan : scan stop (stop-start) bits start i p g a m = result) : Valid stop result :=
  hscan ▸ validScan hs hle le_rfl hbits

private theorem advanceBlock {start width i p g : ℕ} {a m : ℤ} {result : ℕ × ℕ × ℕ × ℤ × ℤ}
    (hs : Valid start (i,p,g,a,m)) (hb : 6 ≤ start) (hw : width ≤ 16384)
    (hend : start+width ≤ 16000000)
    (hscan : scan (start+width) width ((marks sieveRows start) % 2^width) start i p g a m = result) :
    Valid (start+width) result := by
  apply validBlock (bits := (marks sieveRows start) % 2^width) hs (by omega)
  · intro j hj
    have hwidth : j < width := by omega
    rw [Nat.testBit_mod_two_pow, decide_eq_true hwidth, Bool.true_and]
    apply marks_spec rows_ok cover_small hb (by omega) (by omega)
  · simpa only [Nat.add_sub_cancel_left] using hscan

set_option maxRecDepth 100000 in
section
set_option maxHeartbeats 10000000 in
section

private theorem numericGroup0 :
    scan 16390 16384 ((marks sieveRows 6) % 2^16384) 6 2 5 2 1 0 = (1899,16381,12,35,0) ∧
    scan 32774 16384 ((marks sieveRows 16390) % 2^16384) 16390 1899 16381 12 35 0 = (3512,32771,22,37,0) ∧
    scan 49158 16384 ((marks sieveRows 32774) % 2^16384) 32774 3512 32771 22 37 0 = (5051,49157,18,32,0) ∧
    scan 65542 16384 ((marks sieveRows 49158) % 2^16384) 49158 5051 49157 18 32 0 = (6543,65539,2,38,0) ∧
    scan 81926 16384 ((marks sieveRows 65542) % 2^16384) 65542 6543 65539 2 38 0 = (8008,81919,18,53,0) ∧
    scan 98310 16384 ((marks sieveRows 81926) % 2^16384) 81926 8008 81919 18 53 0 = (9438,98299,2,66,0) ∧
    scan 114694 16384 ((marks sieveRows 98310) % 2^16384) 98310 9438 98299 2 66 0 = (10847,114691,2,51,0) ∧
    scan 131078 16384 ((marks sieveRows 114694) % 2^16384) 114694 10847 114691 2 51 0 = (12250,131071,8,68,0) ∧
    scan 147462 16384 ((marks sieveRows 131078) % 2^16384) 131078 12250 131071 8 68 0 = (13631,147457,6,69,0) ∧
    scan 163846 16384 ((marks sieveRows 147462) % 2^16384) 147462 13631 147457 6 69 0 = (14999,163841,22,83,0) ∧
    scan 180230 16384 ((marks sieveRows 163846) % 2^16384) 163846 14999 163841 22 83 0 = (16356,180221,10,54,0) ∧
    scan 196614 16384 ((marks sieveRows 180230) % 2^16384) 180230 16356 180221 10 54 0 = (17704,196613,16,61,0) ∧
    scan 212998 16384 ((marks sieveRows 196614) % 2^16384) 196614 17704 196613 16 61 0 = (19044,212987,6,47,0) ∧
    scan 229382 16384 ((marks sieveRows 212998) % 2^16384) 212998 19044 212987 6 47 0 = (20378,229373,22,49,0) ∧
    scan 245766 16384 ((marks sieveRows 229382) % 2^16384) 229382 20378 229373 22 49 0 = (21694,245759,6,39,0) ∧
    scan 262150 16384 ((marks sieveRows 245766) % 2^16384) 245766 21694 245759 6 39 0 = (23000,262147,8,54,0) ∧
    scan 278534 16384 ((marks sieveRows 262150) % 2^16384) 262150 23000 262147 8 54 0 = (24317,278503,2,13,0) ∧
    scan 294918 16384 ((marks sieveRows 278534) % 2^16384) 278534 24317 278503 2 13 0 = (25606,294911,18,37,0) ∧
    scan 311302 16384 ((marks sieveRows 294918) % 2^16384) 294918 25606 294911 18 37 0 = (26899,311299,6,39,0) ∧
    scan 327686 16384 ((marks sieveRows 311302) % 2^16384) 311302 26899 311299 6 39 0 = (28222,327673,6,42,0) ∧
    scan 344070 16384 ((marks sieveRows 327686) % 2^16384) 327686 28222 327673 6 42 0 = (29503,344053,14,33,0) ∧
    scan 360454 16384 ((marks sieveRows 344070) % 2^16384) 344070 29503 344053 14 33 0 = (30788,360439,18,27,0) ∧
    scan 376838 16384 ((marks sieveRows 360454) % 2^16384) 360454 30788 360439 18 27 0 = (32055,376837,14,57,0) ∧
    scan 393222 16384 ((marks sieveRows 376838) % 2^16384) 376838 32055 376837 14 57 0 = (33334,393209,6,26,0) ∧
    scan 409606 16384 ((marks sieveRows 393222) % 2^16384) 393222 33334 393209 6 26 0 = (34578,409597,8,28,0) ∧
    scan 425990 16384 ((marks sieveRows 409606) % 2^16384) 409606 34578 409597 8 28 0 = (35852,425989,2,25,0) ∧
    scan 442374 16384 ((marks sieveRows 425990) % 2^16384) 425990 35852 425989 2 25 0 = (37125,442367,4,29,0) ∧
    scan 458758 16384 ((marks sieveRows 442374) % 2^16384) 442374 37125 442367 4 29 0 = (38367,458747,18,33,0) ∧
    scan 475142 16384 ((marks sieveRows 458758) % 2^16384) 458758 38367 458747 18 33 0 = (39627,475141,32,18,0) ∧
    scan 491526 16384 ((marks sieveRows 475142) % 2^16384) 475142 39627 475141 32 18 0 = (40882,491503,2,17,0) ∧
    scan 507910 16384 ((marks sieveRows 491526) % 2^16384) 491526 40882 491503 2 17 0 = (42132,507907,6,-1,-15) ∧
    scan 524294 16384 ((marks sieveRows 507910) % 2^16384) 507910 42132 507907 6 (-1) (-15) = (43389,524287,18,5,-15) ∧
    scan 540678 16384 ((marks sieveRows 524294) % 2^16384) 524294 43389 524287 18 5 (-15) = (44622,540677,48,21,-15) ∧
    scan 557062 16384 ((marks sieveRows 540678) % 2^16384) 540678 44622 540677 48 21 (-15) = (45859,557059,2,33,-15) ∧
    scan 573446 16384 ((marks sieveRows 557062) % 2^16384) 557062 45859 557059 2 33 (-15) = (47087,573437,28,29,-15) ∧
    scan 589830 16384 ((marks sieveRows 573446) % 2^16384) 573446 47087 573437 28 29 (-15) = (48340,589829,18,58,-15) ∧
    scan 606214 16384 ((marks sieveRows 589830) % 2^16384) 589830 48340 589829 18 58 (-15) = (49568,606181,8,51,-15) ∧
    scan 622598 16384 ((marks sieveRows 606214) % 2^16384) 606214 49568 606181 8 51 (-15) = (50804,622577,6,71,-15) ∧
    scan 638982 16384 ((marks sieveRows 622598) % 2^16384) 622598 50804 622577 6 71 (-15) = (51999,638977,6,40,-15) ∧
    scan 655366 16384 ((marks sieveRows 638982) % 2^16384) 638982 51999 638977 6 40 (-15) = (53227,655357,6,38,-15) ∧ True := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

private theorem floorBlock40 : Valid 655366 (53227,655357,6,38,-15) := by
  rcases numericGroup0 with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37, c38, c39, c40, _⟩
  have floorBlock1 : Valid 16390 (1899,16381,12,35,0) :=
    advanceBlock (width := 16384) initialValid (by decide) (by decide) (by decide) c1
  have floorBlock2 : Valid 32774 (3512,32771,22,37,0) :=
    advanceBlock (width := 16384) floorBlock1 (by decide) (by decide) (by decide) c2
  have floorBlock3 : Valid 49158 (5051,49157,18,32,0) :=
    advanceBlock (width := 16384) floorBlock2 (by decide) (by decide) (by decide) c3
  have floorBlock4 : Valid 65542 (6543,65539,2,38,0) :=
    advanceBlock (width := 16384) floorBlock3 (by decide) (by decide) (by decide) c4
  have floorBlock5 : Valid 81926 (8008,81919,18,53,0) :=
    advanceBlock (width := 16384) floorBlock4 (by decide) (by decide) (by decide) c5
  have floorBlock6 : Valid 98310 (9438,98299,2,66,0) :=
    advanceBlock (width := 16384) floorBlock5 (by decide) (by decide) (by decide) c6
  have floorBlock7 : Valid 114694 (10847,114691,2,51,0) :=
    advanceBlock (width := 16384) floorBlock6 (by decide) (by decide) (by decide) c7
  have floorBlock8 : Valid 131078 (12250,131071,8,68,0) :=
    advanceBlock (width := 16384) floorBlock7 (by decide) (by decide) (by decide) c8
  have floorBlock9 : Valid 147462 (13631,147457,6,69,0) :=
    advanceBlock (width := 16384) floorBlock8 (by decide) (by decide) (by decide) c9
  have floorBlock10 : Valid 163846 (14999,163841,22,83,0) :=
    advanceBlock (width := 16384) floorBlock9 (by decide) (by decide) (by decide) c10
  have floorBlock11 : Valid 180230 (16356,180221,10,54,0) :=
    advanceBlock (width := 16384) floorBlock10 (by decide) (by decide) (by decide) c11
  have floorBlock12 : Valid 196614 (17704,196613,16,61,0) :=
    advanceBlock (width := 16384) floorBlock11 (by decide) (by decide) (by decide) c12
  have floorBlock13 : Valid 212998 (19044,212987,6,47,0) :=
    advanceBlock (width := 16384) floorBlock12 (by decide) (by decide) (by decide) c13
  have floorBlock14 : Valid 229382 (20378,229373,22,49,0) :=
    advanceBlock (width := 16384) floorBlock13 (by decide) (by decide) (by decide) c14
  have floorBlock15 : Valid 245766 (21694,245759,6,39,0) :=
    advanceBlock (width := 16384) floorBlock14 (by decide) (by decide) (by decide) c15
  have floorBlock16 : Valid 262150 (23000,262147,8,54,0) :=
    advanceBlock (width := 16384) floorBlock15 (by decide) (by decide) (by decide) c16
  have floorBlock17 : Valid 278534 (24317,278503,2,13,0) :=
    advanceBlock (width := 16384) floorBlock16 (by decide) (by decide) (by decide) c17
  have floorBlock18 : Valid 294918 (25606,294911,18,37,0) :=
    advanceBlock (width := 16384) floorBlock17 (by decide) (by decide) (by decide) c18
  have floorBlock19 : Valid 311302 (26899,311299,6,39,0) :=
    advanceBlock (width := 16384) floorBlock18 (by decide) (by decide) (by decide) c19
  have floorBlock20 : Valid 327686 (28222,327673,6,42,0) :=
    advanceBlock (width := 16384) floorBlock19 (by decide) (by decide) (by decide) c20
  have floorBlock21 : Valid 344070 (29503,344053,14,33,0) :=
    advanceBlock (width := 16384) floorBlock20 (by decide) (by decide) (by decide) c21
  have floorBlock22 : Valid 360454 (30788,360439,18,27,0) :=
    advanceBlock (width := 16384) floorBlock21 (by decide) (by decide) (by decide) c22
  have floorBlock23 : Valid 376838 (32055,376837,14,57,0) :=
    advanceBlock (width := 16384) floorBlock22 (by decide) (by decide) (by decide) c23
  have floorBlock24 : Valid 393222 (33334,393209,6,26,0) :=
    advanceBlock (width := 16384) floorBlock23 (by decide) (by decide) (by decide) c24
  have floorBlock25 : Valid 409606 (34578,409597,8,28,0) :=
    advanceBlock (width := 16384) floorBlock24 (by decide) (by decide) (by decide) c25
  have floorBlock26 : Valid 425990 (35852,425989,2,25,0) :=
    advanceBlock (width := 16384) floorBlock25 (by decide) (by decide) (by decide) c26
  have floorBlock27 : Valid 442374 (37125,442367,4,29,0) :=
    advanceBlock (width := 16384) floorBlock26 (by decide) (by decide) (by decide) c27
  have floorBlock28 : Valid 458758 (38367,458747,18,33,0) :=
    advanceBlock (width := 16384) floorBlock27 (by decide) (by decide) (by decide) c28
  have floorBlock29 : Valid 475142 (39627,475141,32,18,0) :=
    advanceBlock (width := 16384) floorBlock28 (by decide) (by decide) (by decide) c29
  have floorBlock30 : Valid 491526 (40882,491503,2,17,0) :=
    advanceBlock (width := 16384) floorBlock29 (by decide) (by decide) (by decide) c30
  have floorBlock31 : Valid 507910 (42132,507907,6,-1,-15) :=
    advanceBlock (width := 16384) floorBlock30 (by decide) (by decide) (by decide) c31
  have floorBlock32 : Valid 524294 (43389,524287,18,5,-15) :=
    advanceBlock (width := 16384) floorBlock31 (by decide) (by decide) (by decide) c32
  have floorBlock33 : Valid 540678 (44622,540677,48,21,-15) :=
    advanceBlock (width := 16384) floorBlock32 (by decide) (by decide) (by decide) c33
  have floorBlock34 : Valid 557062 (45859,557059,2,33,-15) :=
    advanceBlock (width := 16384) floorBlock33 (by decide) (by decide) (by decide) c34
  have floorBlock35 : Valid 573446 (47087,573437,28,29,-15) :=
    advanceBlock (width := 16384) floorBlock34 (by decide) (by decide) (by decide) c35
  have floorBlock36 : Valid 589830 (48340,589829,18,58,-15) :=
    advanceBlock (width := 16384) floorBlock35 (by decide) (by decide) (by decide) c36
  have floorBlock37 : Valid 606214 (49568,606181,8,51,-15) :=
    advanceBlock (width := 16384) floorBlock36 (by decide) (by decide) (by decide) c37
  have floorBlock38 : Valid 622598 (50804,622577,6,71,-15) :=
    advanceBlock (width := 16384) floorBlock37 (by decide) (by decide) (by decide) c38
  have floorBlock39 : Valid 638982 (51999,638977,6,40,-15) :=
    advanceBlock (width := 16384) floorBlock38 (by decide) (by decide) (by decide) c39
  have floorBlock40 : Valid 655366 (53227,655357,6,38,-15) :=
    advanceBlock (width := 16384) floorBlock39 (by decide) (by decide) (by decide) c40
  exact floorBlock40

private theorem numericGroup1 :
    scan 671750 16384 ((marks sieveRows 655366) % 2^16384) 655366 53227 655357 6 38 (-15) = (54438,671743,14,49,-15) ∧
    scan 688134 16384 ((marks sieveRows 671750) % 2^16384) 671750 54438 671743 14 49 (-15) = (55672,688133,22,41,-15) ∧
    scan 704518 16384 ((marks sieveRows 688134) % 2^16384) 688134 55672 688133 22 41 (-15) = (56883,704507,30,58,-15) ∧
    scan 720902 16384 ((marks sieveRows 704518) % 2^16384) 704518 56883 704507 30 58 (-15) = (58097,720901,2,66,-15) ∧
    scan 737286 16384 ((marks sieveRows 720902) % 2^16384) 720902 58097 720901 2 66 (-15) = (59323,737281,2,53,-15) ∧
    scan 753670 16384 ((marks sieveRows 737286) % 2^16384) 737286 59323 737281 2 53 (-15) = (60508,753659,12,12,-15) ∧
    scan 770054 16384 ((marks sieveRows 753670) % 2^16384) 753670 60508 753659 12 12 (-15) = (61737,770053,6,20,-15) ∧
    scan 786438 16384 ((marks sieveRows 770054) % 2^16384) 770054 61737 770053 6 20 (-15) = (62946,786433,2,42,-15) ∧
    scan 802822 16384 ((marks sieveRows 786438) % 2^16384) 786438 62946 786433 2 42 (-15) = (64161,802811,12,60,-15) ∧
    scan 819206 16384 ((marks sieveRows 802822) % 2^16384) 802822 64161 802811 12 60 (-15) = (65347,819187,14,53,-15) ∧
    scan 835590 16384 ((marks sieveRows 819206) % 2^16384) 819206 65347 819187 14 53 (-15) = (66569,835559,6,44,-15) ∧
    scan 851974 16384 ((marks sieveRows 835590) % 2^16384) 835590 66569 835559 6 44 (-15) = (67763,851971,14,46,-15) ∧
    scan 868358 16384 ((marks sieveRows 851974) % 2^16384) 851974 67763 851971 14 46 (-15) = (68969,868349,12,66,-15) ∧
    scan 884742 16384 ((marks sieveRows 868358) % 2^16384) 868358 68969 868349 12 66 (-15) = (70168,884717,18,71,-15) ∧
    scan 901126 16384 ((marks sieveRows 884742) % 2^16384) 884742 70168 884717 18 71 (-15) = (71356,901111,14,82,-15) ∧
    scan 917510 16384 ((marks sieveRows 901126) % 2^16384) 901126 71356 901111 14 82 (-15) = (72546,917503,32,86,-15) ∧
    scan 933894 16384 ((marks sieveRows 917510) % 2^16384) 917510 72546 917503 32 86 (-15) = (73747,933893,10,64,-15) ∧
    scan 950278 16384 ((marks sieveRows 933894) % 2^16384) 933894 73747 933893 10 64 (-15) = (74927,950269,18,66,-15) ∧
    scan 966662 16384 ((marks sieveRows 950278) % 2^16384) 950278 74927 950269 18 66 (-15) = (76115,966661,2,47,-15) ∧
    scan 983046 16384 ((marks sieveRows 966662) % 2^16384) 966662 76115 966661 2 47 (-15) = (77278,982981,8,73,-15) ∧
    scan 999430 16384 ((marks sieveRows 983046) % 2^16384) 983046 77278 982981 8 73 (-15) = (78459,999389,12,55,-15) ∧
    scan 1015814 16384 ((marks sieveRows 999430) % 2^16384) 999430 78459 999389 12 55 (-15) = (79667,1015813,44,69,-15) ∧
    scan 1032198 16384 ((marks sieveRows 1015814) % 2^16384) 1015814 79667 1015813 44 69 (-15) = (80844,1032193,2,87,-15) ∧
    scan 1048582 16384 ((marks sieveRows 1032198) % 2^16384) 1032198 80844 1032193 2 87 (-15) = (82024,1048573,2,92,-15) ∧
    scan 1064966 16384 ((marks sieveRows 1048582) % 2^16384) 1048582 82024 1048573 2 92 (-15) = (83183,1064957,4,81,-15) ∧
    scan 1081350 16384 ((marks sieveRows 1064966) % 2^16384) 1064966 83183 1064957 4 81 (-15) = (84378,1081337,6,118,-15) ∧
    scan 1097734 16384 ((marks sieveRows 1081350) % 2^16384) 1081350 84378 1081337 6 118 (-15) = (85557,1097729,12,122,-15) ∧
    scan 1114118 16384 ((marks sieveRows 1097734) % 2^16384) 1097734 85557 1097729 12 122 (-15) = (86756,1114117,6,165,-15) ∧
    scan 1130502 16384 ((marks sieveRows 1114118) % 2^16384) 1114118 86756 1114117 6 165 (-15) = (87918,1130501,4,144,-15) ∧
    scan 1146886 16384 ((marks sieveRows 1130502) % 2^16384) 1130502 87918 1130501 4 144 (-15) = (89082,1146881,4,145,-15) ∧
    scan 1163270 16384 ((marks sieveRows 1146886) % 2^16384) 1146886 89082 1146881 4 145 (-15) = (90287,1163263,6,134,-15) ∧
    scan 1179654 16384 ((marks sieveRows 1163270) % 2^16384) 1163270 90287 1163263 6 134 (-15) = (91465,1179649,8,152,-15) ∧
    scan 1196038 16384 ((marks sieveRows 1179654) % 2^16384) 1179654 91465 1179649 8 152 (-15) = (92654,1196033,4,118,-15) ∧
    scan 1212422 16384 ((marks sieveRows 1196038) % 2^16384) 1196038 92654 1196033 4 118 (-15) = (93793,1212401,4,101,-15) ∧
    scan 1228806 16384 ((marks sieveRows 1212422) % 2^16384) 1212422 93793 1212401 4 101 (-15) = (94963,1228789,6,103,-15) ∧
    scan 1245190 16384 ((marks sieveRows 1228806) % 2^16384) 1228806 94963 1228789 6 103 (-15) = (96113,1245187,18,126,-15) ∧
    scan 1261574 16384 ((marks sieveRows 1245190) % 2^16384) 1245190 96113 1245187 18 126 (-15) = (97291,1261571,4,152,-15) ∧
    scan 1277958 16384 ((marks sieveRows 1261574) % 2^16384) 1261574 97291 1261571 4 152 (-15) = (98460,1277957,46,126,-15) ∧
    scan 1294342 16384 ((marks sieveRows 1277958) % 2^16384) 1277958 98460 1277957 46 126 (-15) = (99627,1294339,30,137,-15) ∧
    scan 1310726 16384 ((marks sieveRows 1294342) % 2^16384) 1294342 99627 1294339 30 137 (-15) = (100786,1310723,4,134,-15) ∧ True := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

private theorem floorBlock80 : Valid 1310726 (100786,1310723,4,134,-15) := by
  rcases numericGroup1 with ⟨c41, c42, c43, c44, c45, c46, c47, c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59, c60, c61, c62, c63, c64, c65, c66, c67, c68, c69, c70, c71, c72, c73, c74, c75, c76, c77, c78, c79, c80, _⟩
  have floorBlock41 : Valid 671750 (54438,671743,14,49,-15) :=
    advanceBlock (width := 16384) floorBlock40 (by decide) (by decide) (by decide) c41
  have floorBlock42 : Valid 688134 (55672,688133,22,41,-15) :=
    advanceBlock (width := 16384) floorBlock41 (by decide) (by decide) (by decide) c42
  have floorBlock43 : Valid 704518 (56883,704507,30,58,-15) :=
    advanceBlock (width := 16384) floorBlock42 (by decide) (by decide) (by decide) c43
  have floorBlock44 : Valid 720902 (58097,720901,2,66,-15) :=
    advanceBlock (width := 16384) floorBlock43 (by decide) (by decide) (by decide) c44
  have floorBlock45 : Valid 737286 (59323,737281,2,53,-15) :=
    advanceBlock (width := 16384) floorBlock44 (by decide) (by decide) (by decide) c45
  have floorBlock46 : Valid 753670 (60508,753659,12,12,-15) :=
    advanceBlock (width := 16384) floorBlock45 (by decide) (by decide) (by decide) c46
  have floorBlock47 : Valid 770054 (61737,770053,6,20,-15) :=
    advanceBlock (width := 16384) floorBlock46 (by decide) (by decide) (by decide) c47
  have floorBlock48 : Valid 786438 (62946,786433,2,42,-15) :=
    advanceBlock (width := 16384) floorBlock47 (by decide) (by decide) (by decide) c48
  have floorBlock49 : Valid 802822 (64161,802811,12,60,-15) :=
    advanceBlock (width := 16384) floorBlock48 (by decide) (by decide) (by decide) c49
  have floorBlock50 : Valid 819206 (65347,819187,14,53,-15) :=
    advanceBlock (width := 16384) floorBlock49 (by decide) (by decide) (by decide) c50
  have floorBlock51 : Valid 835590 (66569,835559,6,44,-15) :=
    advanceBlock (width := 16384) floorBlock50 (by decide) (by decide) (by decide) c51
  have floorBlock52 : Valid 851974 (67763,851971,14,46,-15) :=
    advanceBlock (width := 16384) floorBlock51 (by decide) (by decide) (by decide) c52
  have floorBlock53 : Valid 868358 (68969,868349,12,66,-15) :=
    advanceBlock (width := 16384) floorBlock52 (by decide) (by decide) (by decide) c53
  have floorBlock54 : Valid 884742 (70168,884717,18,71,-15) :=
    advanceBlock (width := 16384) floorBlock53 (by decide) (by decide) (by decide) c54
  have floorBlock55 : Valid 901126 (71356,901111,14,82,-15) :=
    advanceBlock (width := 16384) floorBlock54 (by decide) (by decide) (by decide) c55
  have floorBlock56 : Valid 917510 (72546,917503,32,86,-15) :=
    advanceBlock (width := 16384) floorBlock55 (by decide) (by decide) (by decide) c56
  have floorBlock57 : Valid 933894 (73747,933893,10,64,-15) :=
    advanceBlock (width := 16384) floorBlock56 (by decide) (by decide) (by decide) c57
  have floorBlock58 : Valid 950278 (74927,950269,18,66,-15) :=
    advanceBlock (width := 16384) floorBlock57 (by decide) (by decide) (by decide) c58
  have floorBlock59 : Valid 966662 (76115,966661,2,47,-15) :=
    advanceBlock (width := 16384) floorBlock58 (by decide) (by decide) (by decide) c59
  have floorBlock60 : Valid 983046 (77278,982981,8,73,-15) :=
    advanceBlock (width := 16384) floorBlock59 (by decide) (by decide) (by decide) c60
  have floorBlock61 : Valid 999430 (78459,999389,12,55,-15) :=
    advanceBlock (width := 16384) floorBlock60 (by decide) (by decide) (by decide) c61
  have floorBlock62 : Valid 1015814 (79667,1015813,44,69,-15) :=
    advanceBlock (width := 16384) floorBlock61 (by decide) (by decide) (by decide) c62
  have floorBlock63 : Valid 1032198 (80844,1032193,2,87,-15) :=
    advanceBlock (width := 16384) floorBlock62 (by decide) (by decide) (by decide) c63
  have floorBlock64 : Valid 1048582 (82024,1048573,2,92,-15) :=
    advanceBlock (width := 16384) floorBlock63 (by decide) (by decide) (by decide) c64
  have floorBlock65 : Valid 1064966 (83183,1064957,4,81,-15) :=
    advanceBlock (width := 16384) floorBlock64 (by decide) (by decide) (by decide) c65
  have floorBlock66 : Valid 1081350 (84378,1081337,6,118,-15) :=
    advanceBlock (width := 16384) floorBlock65 (by decide) (by decide) (by decide) c66
  have floorBlock67 : Valid 1097734 (85557,1097729,12,122,-15) :=
    advanceBlock (width := 16384) floorBlock66 (by decide) (by decide) (by decide) c67
  have floorBlock68 : Valid 1114118 (86756,1114117,6,165,-15) :=
    advanceBlock (width := 16384) floorBlock67 (by decide) (by decide) (by decide) c68
  have floorBlock69 : Valid 1130502 (87918,1130501,4,144,-15) :=
    advanceBlock (width := 16384) floorBlock68 (by decide) (by decide) (by decide) c69
  have floorBlock70 : Valid 1146886 (89082,1146881,4,145,-15) :=
    advanceBlock (width := 16384) floorBlock69 (by decide) (by decide) (by decide) c70
  have floorBlock71 : Valid 1163270 (90287,1163263,6,134,-15) :=
    advanceBlock (width := 16384) floorBlock70 (by decide) (by decide) (by decide) c71
  have floorBlock72 : Valid 1179654 (91465,1179649,8,152,-15) :=
    advanceBlock (width := 16384) floorBlock71 (by decide) (by decide) (by decide) c72
  have floorBlock73 : Valid 1196038 (92654,1196033,4,118,-15) :=
    advanceBlock (width := 16384) floorBlock72 (by decide) (by decide) (by decide) c73
  have floorBlock74 : Valid 1212422 (93793,1212401,4,101,-15) :=
    advanceBlock (width := 16384) floorBlock73 (by decide) (by decide) (by decide) c74
  have floorBlock75 : Valid 1228806 (94963,1228789,6,103,-15) :=
    advanceBlock (width := 16384) floorBlock74 (by decide) (by decide) (by decide) c75
  have floorBlock76 : Valid 1245190 (96113,1245187,18,126,-15) :=
    advanceBlock (width := 16384) floorBlock75 (by decide) (by decide) (by decide) c76
  have floorBlock77 : Valid 1261574 (97291,1261571,4,152,-15) :=
    advanceBlock (width := 16384) floorBlock76 (by decide) (by decide) (by decide) c77
  have floorBlock78 : Valid 1277958 (98460,1277957,46,126,-15) :=
    advanceBlock (width := 16384) floorBlock77 (by decide) (by decide) (by decide) c78
  have floorBlock79 : Valid 1294342 (99627,1294339,30,137,-15) :=
    advanceBlock (width := 16384) floorBlock78 (by decide) (by decide) (by decide) c79
  have floorBlock80 : Valid 1310726 (100786,1310723,4,134,-15) :=
    advanceBlock (width := 16384) floorBlock79 (by decide) (by decide) (by decide) c80
  exact floorBlock80

private theorem numericGroup2 :
    scan 1327110 16384 ((marks sieveRows 1310726) % 2^16384) 1310726 100786 1310723 4 134 (-15) = (101952,1327099,8,146,-15) ∧
    scan 1343494 16384 ((marks sieveRows 1327110) % 2^16384) 1327110 101952 1327099 8 146 (-15) = (103109,1343491,12,99,-15) ∧
    scan 1359878 16384 ((marks sieveRows 1343494) % 2^16384) 1343494 103109 1343491 12 99 (-15) = (104247,1359871,12,130,-15) ∧
    scan 1376262 16384 ((marks sieveRows 1359878) % 2^16384) 1359878 104247 1359871 12 130 (-15) = (105407,1376257,20,115,-15) ∧
    scan 1392646 16384 ((marks sieveRows 1376262) % 2^16384) 1376262 105407 1376257 20 115 (-15) = (106564,1392631,12,117,-15) ∧
    scan 1409030 16384 ((marks sieveRows 1392646) % 2^16384) 1392646 106564 1392631 12 117 (-15) = (107738,1409027,10,128,-15) ∧
    scan 1425414 16384 ((marks sieveRows 1409030) % 2^16384) 1409030 107738 1409027 10 128 (-15) = (108869,1425371,4,121,-15) ∧
    scan 1441798 16384 ((marks sieveRows 1425414) % 2^16384) 1425414 108869 1425371 4 121 (-15) = (110055,1441771,14,127,-15) ∧
    scan 1458182 16384 ((marks sieveRows 1441798) % 2^16384) 1441798 110055 1441771 14 127 (-15) = (111213,1458179,10,123,-15) ∧
    scan 1474566 16384 ((marks sieveRows 1458182) % 2^16384) 1458182 111213 1458179 10 123 (-15) = (112362,1474559,10,118,-15) ∧
    scan 1490950 16384 ((marks sieveRows 1474566) % 2^16384) 1474566 112362 1474559 10 118 (-15) = (113527,1490941,8,107,-15) ∧
    scan 1507334 16384 ((marks sieveRows 1490950) % 2^16384) 1490950 113527 1490941 8 107 (-15) = (114699,1507321,20,96,-15) ∧
    scan 1523718 16384 ((marks sieveRows 1507334) % 2^16384) 1507334 114699 1507321 20 96 (-15) = (115841,1523707,6,82,-15) ∧
    scan 1540102 16384 ((marks sieveRows 1523718) % 2^16384) 1523718 115841 1523707 6 82 (-15) = (116972,1540087,8,76,-15) ∧
    scan 1556486 16384 ((marks sieveRows 1540102) % 2^16384) 1540102 116972 1540087 8 76 (-15) = (118119,1556473,20,65,-15) ∧
    scan 1572870 16384 ((marks sieveRows 1556486) % 2^16384) 1556486 118119 1556473 20 65 (-15) = (119268,1572869,16,58,-15) ∧
    scan 1589254 16384 ((marks sieveRows 1572870) % 2^16384) 1572870 119268 1572869 16 58 (-15) = (120391,1589251,2,35,-15) ∧
    scan 1605638 16384 ((marks sieveRows 1589254) % 2^16384) 1589254 120391 1589251 2 35 (-15) = (121549,1605631,2,-7,-15) ∧
    scan 1622022 16384 ((marks sieveRows 1605638) % 2^16384) 1605638 121549 1605631 2 (-7) (-15) = (122681,1622009,16,-18,-36) ∧
    scan 1638406 16384 ((marks sieveRows 1622022) % 2^16384) 1622022 122681 1622009 16 (-18) (-36) = (123840,1638353,4,-20,-36) ∧
    scan 1654790 16384 ((marks sieveRows 1638406) % 2^16384) 1638406 123840 1638353 4 (-20) (-36) = (124973,1654789,2,-14,-36) ∧
    scan 1671174 16384 ((marks sieveRows 1654790) % 2^16384) 1654790 124973 1654789 2 (-14) (-36) = (126128,1671161,22,-14,-36) ∧
    scan 1687558 16384 ((marks sieveRows 1671174) % 2^16384) 1671174 126128 1671161 22 (-14) (-36) = (127264,1687549,18,-1,-36) ∧
    scan 1703942 16384 ((marks sieveRows 1687558) % 2^16384) 1687558 127264 1687549 18 (-1) (-36) = (128413,1703941,38,2,-36) ∧
    scan 1720326 16384 ((marks sieveRows 1703942) % 2^16384) 1703942 128413 1703941 38 2 (-36) = (129549,1720321,14,-31,-36) ∧
    scan 1736710 16384 ((marks sieveRows 1720326) % 2^16384) 1720326 129549 1720321 14 (-31) (-36) = (130665,1736701,12,-32,-43) ∧
    scan 1753094 16384 ((marks sieveRows 1736710) % 2^16384) 1736710 130665 1736701 12 (-32) (-43) = (131836,1753093,24,-33,-44) ∧
    scan 1769478 16384 ((marks sieveRows 1753094) % 2^16384) 1753094 131836 1753093 24 (-33) (-44) = (132937,1769473,32,-61,-63) ∧
    scan 1785862 16384 ((marks sieveRows 1769478) % 2^16384) 1769478 132937 1769473 32 (-61) (-63) = (134085,1785857,4,-47,-70) ∧
    scan 1802246 16384 ((marks sieveRows 1785862) % 2^16384) 1785862 134085 1785857 4 (-47) (-70) = (135226,1802239,8,-67,-70) ∧
    scan 1818630 16384 ((marks sieveRows 1802246) % 2^16384) 1802246 135226 1802239 8 (-67) (-70) = (136360,1818617,6,-71,-77) ∧
    scan 1835014 16384 ((marks sieveRows 1818630) % 2^16384) 1818630 136360 1818617 6 (-71) (-77) = (137523,1835003,4,-62,-77) ∧
    scan 1851398 16384 ((marks sieveRows 1835014) % 2^16384) 1835014 137523 1835003 4 (-62) (-77) = (138629,1851391,18,-72,-89) ∧
    scan 1867782 16384 ((marks sieveRows 1851398) % 2^16384) 1851398 138629 1851391 18 (-72) (-89) = (139801,1867771,2,-93,-96) ∧
    scan 1884166 16384 ((marks sieveRows 1867782) % 2^16384) 1867782 139801 1867771 2 (-93) (-96) = (140929,1884133,12,-91,-99) ∧
    scan 1900550 16384 ((marks sieveRows 1884166) % 2^16384) 1884166 140929 1884133 12 (-91) (-99) = (142070,1900543,2,-57,-99) ∧
    scan 1916934 16384 ((marks sieveRows 1900550) % 2^16384) 1900550 142070 1900543 2 (-57) (-99) = (143209,1916921,4,-59,-99) ∧
    scan 1933318 16384 ((marks sieveRows 1916934) % 2^16384) 1916934 143209 1916921 4 (-59) (-99) = (144347,1933301,12,-64,-99) ∧
    scan 1949702 16384 ((marks sieveRows 1933318) % 2^16384) 1933318 144347 1933301 12 (-64) (-99) = (145480,1949657,18,-104,-110) ∧
    scan 1966086 16384 ((marks sieveRows 1949702) % 2^16384) 1949702 145480 1949657 18 (-104) (-110) = (146604,1966079,30,-92,-110) ∧ True := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

private theorem floorBlock120 : Valid 1966086 (146604,1966079,30,-92,-110) := by
  rcases numericGroup2 with ⟨c81, c82, c83, c84, c85, c86, c87, c88, c89, c90, c91, c92, c93, c94, c95, c96, c97, c98, c99, c100, c101, c102, c103, c104, c105, c106, c107, c108, c109, c110, c111, c112, c113, c114, c115, c116, c117, c118, c119, c120, _⟩
  have floorBlock81 : Valid 1327110 (101952,1327099,8,146,-15) :=
    advanceBlock (width := 16384) floorBlock80 (by decide) (by decide) (by decide) c81
  have floorBlock82 : Valid 1343494 (103109,1343491,12,99,-15) :=
    advanceBlock (width := 16384) floorBlock81 (by decide) (by decide) (by decide) c82
  have floorBlock83 : Valid 1359878 (104247,1359871,12,130,-15) :=
    advanceBlock (width := 16384) floorBlock82 (by decide) (by decide) (by decide) c83
  have floorBlock84 : Valid 1376262 (105407,1376257,20,115,-15) :=
    advanceBlock (width := 16384) floorBlock83 (by decide) (by decide) (by decide) c84
  have floorBlock85 : Valid 1392646 (106564,1392631,12,117,-15) :=
    advanceBlock (width := 16384) floorBlock84 (by decide) (by decide) (by decide) c85
  have floorBlock86 : Valid 1409030 (107738,1409027,10,128,-15) :=
    advanceBlock (width := 16384) floorBlock85 (by decide) (by decide) (by decide) c86
  have floorBlock87 : Valid 1425414 (108869,1425371,4,121,-15) :=
    advanceBlock (width := 16384) floorBlock86 (by decide) (by decide) (by decide) c87
  have floorBlock88 : Valid 1441798 (110055,1441771,14,127,-15) :=
    advanceBlock (width := 16384) floorBlock87 (by decide) (by decide) (by decide) c88
  have floorBlock89 : Valid 1458182 (111213,1458179,10,123,-15) :=
    advanceBlock (width := 16384) floorBlock88 (by decide) (by decide) (by decide) c89
  have floorBlock90 : Valid 1474566 (112362,1474559,10,118,-15) :=
    advanceBlock (width := 16384) floorBlock89 (by decide) (by decide) (by decide) c90
  have floorBlock91 : Valid 1490950 (113527,1490941,8,107,-15) :=
    advanceBlock (width := 16384) floorBlock90 (by decide) (by decide) (by decide) c91
  have floorBlock92 : Valid 1507334 (114699,1507321,20,96,-15) :=
    advanceBlock (width := 16384) floorBlock91 (by decide) (by decide) (by decide) c92
  have floorBlock93 : Valid 1523718 (115841,1523707,6,82,-15) :=
    advanceBlock (width := 16384) floorBlock92 (by decide) (by decide) (by decide) c93
  have floorBlock94 : Valid 1540102 (116972,1540087,8,76,-15) :=
    advanceBlock (width := 16384) floorBlock93 (by decide) (by decide) (by decide) c94
  have floorBlock95 : Valid 1556486 (118119,1556473,20,65,-15) :=
    advanceBlock (width := 16384) floorBlock94 (by decide) (by decide) (by decide) c95
  have floorBlock96 : Valid 1572870 (119268,1572869,16,58,-15) :=
    advanceBlock (width := 16384) floorBlock95 (by decide) (by decide) (by decide) c96
  have floorBlock97 : Valid 1589254 (120391,1589251,2,35,-15) :=
    advanceBlock (width := 16384) floorBlock96 (by decide) (by decide) (by decide) c97
  have floorBlock98 : Valid 1605638 (121549,1605631,2,-7,-15) :=
    advanceBlock (width := 16384) floorBlock97 (by decide) (by decide) (by decide) c98
  have floorBlock99 : Valid 1622022 (122681,1622009,16,-18,-36) :=
    advanceBlock (width := 16384) floorBlock98 (by decide) (by decide) (by decide) c99
  have floorBlock100 : Valid 1638406 (123840,1638353,4,-20,-36) :=
    advanceBlock (width := 16384) floorBlock99 (by decide) (by decide) (by decide) c100
  have floorBlock101 : Valid 1654790 (124973,1654789,2,-14,-36) :=
    advanceBlock (width := 16384) floorBlock100 (by decide) (by decide) (by decide) c101
  have floorBlock102 : Valid 1671174 (126128,1671161,22,-14,-36) :=
    advanceBlock (width := 16384) floorBlock101 (by decide) (by decide) (by decide) c102
  have floorBlock103 : Valid 1687558 (127264,1687549,18,-1,-36) :=
    advanceBlock (width := 16384) floorBlock102 (by decide) (by decide) (by decide) c103
  have floorBlock104 : Valid 1703942 (128413,1703941,38,2,-36) :=
    advanceBlock (width := 16384) floorBlock103 (by decide) (by decide) (by decide) c104
  have floorBlock105 : Valid 1720326 (129549,1720321,14,-31,-36) :=
    advanceBlock (width := 16384) floorBlock104 (by decide) (by decide) (by decide) c105
  have floorBlock106 : Valid 1736710 (130665,1736701,12,-32,-43) :=
    advanceBlock (width := 16384) floorBlock105 (by decide) (by decide) (by decide) c106
  have floorBlock107 : Valid 1753094 (131836,1753093,24,-33,-44) :=
    advanceBlock (width := 16384) floorBlock106 (by decide) (by decide) (by decide) c107
  have floorBlock108 : Valid 1769478 (132937,1769473,32,-61,-63) :=
    advanceBlock (width := 16384) floorBlock107 (by decide) (by decide) (by decide) c108
  have floorBlock109 : Valid 1785862 (134085,1785857,4,-47,-70) :=
    advanceBlock (width := 16384) floorBlock108 (by decide) (by decide) (by decide) c109
  have floorBlock110 : Valid 1802246 (135226,1802239,8,-67,-70) :=
    advanceBlock (width := 16384) floorBlock109 (by decide) (by decide) (by decide) c110
  have floorBlock111 : Valid 1818630 (136360,1818617,6,-71,-77) :=
    advanceBlock (width := 16384) floorBlock110 (by decide) (by decide) (by decide) c111
  have floorBlock112 : Valid 1835014 (137523,1835003,4,-62,-77) :=
    advanceBlock (width := 16384) floorBlock111 (by decide) (by decide) (by decide) c112
  have floorBlock113 : Valid 1851398 (138629,1851391,18,-72,-89) :=
    advanceBlock (width := 16384) floorBlock112 (by decide) (by decide) (by decide) c113
  have floorBlock114 : Valid 1867782 (139801,1867771,2,-93,-96) :=
    advanceBlock (width := 16384) floorBlock113 (by decide) (by decide) (by decide) c114
  have floorBlock115 : Valid 1884166 (140929,1884133,12,-91,-99) :=
    advanceBlock (width := 16384) floorBlock114 (by decide) (by decide) (by decide) c115
  have floorBlock116 : Valid 1900550 (142070,1900543,2,-57,-99) :=
    advanceBlock (width := 16384) floorBlock115 (by decide) (by decide) (by decide) c116
  have floorBlock117 : Valid 1916934 (143209,1916921,4,-59,-99) :=
    advanceBlock (width := 16384) floorBlock116 (by decide) (by decide) (by decide) c117
  have floorBlock118 : Valid 1933318 (144347,1933301,12,-64,-99) :=
    advanceBlock (width := 16384) floorBlock117 (by decide) (by decide) (by decide) c118
  have floorBlock119 : Valid 1949702 (145480,1949657,18,-104,-110) :=
    advanceBlock (width := 16384) floorBlock118 (by decide) (by decide) (by decide) c119
  have floorBlock120 : Valid 1966086 (146604,1966079,30,-92,-110) :=
    advanceBlock (width := 16384) floorBlock119 (by decide) (by decide) (by decide) c120
  exact floorBlock120

private theorem numericGroup3 :
    scan 1982470 16384 ((marks sieveRows 1966086) % 2^16384) 1966086 146604 1966079 30 (-92) (-110) = (147705,1982467,20,-66,-110) ∧
    scan 1998854 16384 ((marks sieveRows 1982470) % 2^16384) 1982470 147705 1982467 20 (-66) (-110) = (148857,1998839,12,-80,-110) ∧
    scan 2015238 16384 ((marks sieveRows 1998854) % 2^16384) 1998854 148857 1998839 12 (-80) (-110) = (150004,2015213,10,-81,-110) ∧
    scan 2031622 16384 ((marks sieveRows 2015238) % 2^16384) 2015238 150004 2015213 10 (-81) (-110) = (151127,2031611,12,-78,-110) ∧
    scan 2048006 16384 ((marks sieveRows 2031622) % 2^16384) 2031622 151127 2031611 12 (-78) (-110) = (152252,2048003,10,-105,-110) ∧
    scan 2064390 16384 ((marks sieveRows 2048006) % 2^16384) 2048006 152252 2048003 10 (-105) (-110) = (153384,2064389,10,-113,-116) ∧
    scan 2080774 16384 ((marks sieveRows 2064390) % 2^16384) 2064390 153384 2064389 10 (-113) (-116) = (154498,2080763,4,-90,-117) ∧
    scan 2097158 16384 ((marks sieveRows 2080774) % 2^16384) 2080774 154498 2080763 4 (-90) (-117) = (155610,2097143,10,-121,-128) ∧
    scan 2113542 16384 ((marks sieveRows 2097158) % 2^16384) 2097158 155610 2097143 10 (-121) (-128) = (156741,2113523,10,-140,-155) ∧
    scan 2129926 16384 ((marks sieveRows 2113542) % 2^16384) 2113542 156741 2113523 10 (-140) (-155) = (157879,2129903,12,-132,-155) ∧
    scan 2146310 16384 ((marks sieveRows 2129926) % 2^16384) 2129926 157879 2129903 12 (-132) (-155) = (159005,2146307,4,-111,-155) ∧
    scan 2162694 16384 ((marks sieveRows 2146310) % 2^16384) 2146310 159005 2146307 4 (-111) (-155) = (160143,2162681,18,-143,-155) ∧
    scan 2179078 16384 ((marks sieveRows 2162694) % 2^16384) 2162694 160143 2162681 18 (-143) (-155) = (161260,2179063,14,-141,-164) ∧
    scan 2195462 16384 ((marks sieveRows 2179078) % 2^16384) 2179078 161260 2179063 14 (-141) (-164) = (162373,2195461,18,-117,-164) ∧
    scan 2211846 16384 ((marks sieveRows 2195462) % 2^16384) 2195462 162373 2195461 18 (-117) (-164) = (163487,2211821,4,-102,-164) ∧
    scan 2228230 16384 ((marks sieveRows 2211846) % 2^16384) 2211846 163487 2211821 4 (-102) (-164) = (164597,2228221,12,-121,-164) ∧
    scan 2244614 16384 ((marks sieveRows 2228230) % 2^16384) 2228230 164597 2228221 12 (-121) (-164) = (165704,2244611,22,-141,-164) ∧
    scan 2260998 16384 ((marks sieveRows 2244614) % 2^16384) 2244614 165704 2244611 22 (-141) (-164) = (166848,2260967,6,-155,-164) ∧
    scan 2277382 16384 ((marks sieveRows 2260998) % 2^16384) 2260998 166848 2260967 6 (-155) (-164) = (167986,2277377,10,-171,-183) ∧
    scan 2293766 16384 ((marks sieveRows 2277382) % 2^16384) 2277382 167986 2277377 10 (-171) (-183) = (169083,2293757,6,-169,-183) ∧
    scan 2310150 16384 ((marks sieveRows 2293766) % 2^16384) 2293766 169083 2293757 6 (-169) (-183) = (170207,2310137,30,-164,-183) ∧
    scan 2326534 16384 ((marks sieveRows 2310150) % 2^16384) 2310150 170207 2310137 30 (-164) (-183) = (171291,2326517,10,-133,-183) ∧
    scan 2342918 16384 ((marks sieveRows 2326534) % 2^16384) 2326534 171291 2326517 10 (-133) (-183) = (172409,2342869,30,-113,-183) ∧
    scan 2359302 16384 ((marks sieveRows 2342918) % 2^16384) 2342918 172409 2342869 30 (-113) (-183) = (173513,2359267,6,-143,-183) ∧
    scan 2375686 16384 ((marks sieveRows 2359302) % 2^16384) 2359302 173513 2359267 6 (-143) (-183) = (174620,2375671,30,-145,-183) ∧
    scan 2392070 16384 ((marks sieveRows 2375686) % 2^16384) 2375686 174620 2375671 30 (-145) (-183) = (175761,2392067,10,-134,-183) ∧
    scan 2408454 16384 ((marks sieveRows 2392070) % 2^16384) 2392070 175761 2392067 10 (-134) (-183) = (176860,2408437,6,-137,-183) ∧
    scan 2424838 16384 ((marks sieveRows 2408454) % 2^16384) 2408454 176860 2408437 6 (-137) (-183) = (177974,2424833,6,-129,-183) ∧
    scan 2441222 16384 ((marks sieveRows 2424838) % 2^16384) 2424838 177974 2424833 6 (-129) (-183) = (179082,2441221,12,-150,-183) ∧
    scan 2457606 16384 ((marks sieveRows 2441222) % 2^16384) 2441222 179082 2441221 12 (-150) (-183) = (180196,2457569,6,-137,-183) ∧
    scan 2473990 16384 ((marks sieveRows 2457606) % 2^16384) 2457606 180196 2457569 6 (-137) (-183) = (181310,2473979,12,-157,-183) ∧
    scan 2490374 16384 ((marks sieveRows 2473990) % 2^16384) 2473990 181310 2473979 12 (-157) (-183) = (182419,2490337,8,-191,-193) ∧
    scan 2506758 16384 ((marks sieveRows 2490374) % 2^16384) 2490374 182419 2490337 8 (-191) (-193) = (183535,2506729,6,-232,-234) ∧
    scan 2523142 16384 ((marks sieveRows 2506758) % 2^16384) 2506758 183535 2506729 6 (-232) (-234) = (184634,2523139,6,-239,-251) ∧
    scan 2539526 16384 ((marks sieveRows 2523142) % 2^16384) 2523142 184634 2523139 6 (-239) (-251) = (185765,2539519,6,-242,-251) ∧
    scan 2555910 16384 ((marks sieveRows 2539526) % 2^16384) 2539526 185765 2539519 6 (-242) (-251) = (186865,2555897,4,-212,-251) ∧
    scan 2572294 16384 ((marks sieveRows 2555910) % 2^16384) 2555910 186865 2555897 4 (-212) (-251) = (187974,2572289,10,-242,-251) ∧
    scan 2588678 16384 ((marks sieveRows 2572294) % 2^16384) 2572294 187974 2572289 10 (-242) (-251) = (189110,2588671,2,-253,-267) ∧
    scan 2605062 16384 ((marks sieveRows 2588678) % 2^16384) 2588678 189110 2588671 2 (-253) (-267) = (190209,2605039,18,-243,-267) ∧
    scan 2621446 16384 ((marks sieveRows 2605062) % 2^16384) 2605062 190209 2605039 18 (-243) (-267) = (191307,2621431,44,-277,-283) ∧ True := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

private theorem floorBlock160 : Valid 2621446 (191307,2621431,44,-277,-283) := by
  rcases numericGroup3 with ⟨c121, c122, c123, c124, c125, c126, c127, c128, c129, c130, c131, c132, c133, c134, c135, c136, c137, c138, c139, c140, c141, c142, c143, c144, c145, c146, c147, c148, c149, c150, c151, c152, c153, c154, c155, c156, c157, c158, c159, c160, _⟩
  have floorBlock121 : Valid 1982470 (147705,1982467,20,-66,-110) :=
    advanceBlock (width := 16384) floorBlock120 (by decide) (by decide) (by decide) c121
  have floorBlock122 : Valid 1998854 (148857,1998839,12,-80,-110) :=
    advanceBlock (width := 16384) floorBlock121 (by decide) (by decide) (by decide) c122
  have floorBlock123 : Valid 2015238 (150004,2015213,10,-81,-110) :=
    advanceBlock (width := 16384) floorBlock122 (by decide) (by decide) (by decide) c123
  have floorBlock124 : Valid 2031622 (151127,2031611,12,-78,-110) :=
    advanceBlock (width := 16384) floorBlock123 (by decide) (by decide) (by decide) c124
  have floorBlock125 : Valid 2048006 (152252,2048003,10,-105,-110) :=
    advanceBlock (width := 16384) floorBlock124 (by decide) (by decide) (by decide) c125
  have floorBlock126 : Valid 2064390 (153384,2064389,10,-113,-116) :=
    advanceBlock (width := 16384) floorBlock125 (by decide) (by decide) (by decide) c126
  have floorBlock127 : Valid 2080774 (154498,2080763,4,-90,-117) :=
    advanceBlock (width := 16384) floorBlock126 (by decide) (by decide) (by decide) c127
  have floorBlock128 : Valid 2097158 (155610,2097143,10,-121,-128) :=
    advanceBlock (width := 16384) floorBlock127 (by decide) (by decide) (by decide) c128
  have floorBlock129 : Valid 2113542 (156741,2113523,10,-140,-155) :=
    advanceBlock (width := 16384) floorBlock128 (by decide) (by decide) (by decide) c129
  have floorBlock130 : Valid 2129926 (157879,2129903,12,-132,-155) :=
    advanceBlock (width := 16384) floorBlock129 (by decide) (by decide) (by decide) c130
  have floorBlock131 : Valid 2146310 (159005,2146307,4,-111,-155) :=
    advanceBlock (width := 16384) floorBlock130 (by decide) (by decide) (by decide) c131
  have floorBlock132 : Valid 2162694 (160143,2162681,18,-143,-155) :=
    advanceBlock (width := 16384) floorBlock131 (by decide) (by decide) (by decide) c132
  have floorBlock133 : Valid 2179078 (161260,2179063,14,-141,-164) :=
    advanceBlock (width := 16384) floorBlock132 (by decide) (by decide) (by decide) c133
  have floorBlock134 : Valid 2195462 (162373,2195461,18,-117,-164) :=
    advanceBlock (width := 16384) floorBlock133 (by decide) (by decide) (by decide) c134
  have floorBlock135 : Valid 2211846 (163487,2211821,4,-102,-164) :=
    advanceBlock (width := 16384) floorBlock134 (by decide) (by decide) (by decide) c135
  have floorBlock136 : Valid 2228230 (164597,2228221,12,-121,-164) :=
    advanceBlock (width := 16384) floorBlock135 (by decide) (by decide) (by decide) c136
  have floorBlock137 : Valid 2244614 (165704,2244611,22,-141,-164) :=
    advanceBlock (width := 16384) floorBlock136 (by decide) (by decide) (by decide) c137
  have floorBlock138 : Valid 2260998 (166848,2260967,6,-155,-164) :=
    advanceBlock (width := 16384) floorBlock137 (by decide) (by decide) (by decide) c138
  have floorBlock139 : Valid 2277382 (167986,2277377,10,-171,-183) :=
    advanceBlock (width := 16384) floorBlock138 (by decide) (by decide) (by decide) c139
  have floorBlock140 : Valid 2293766 (169083,2293757,6,-169,-183) :=
    advanceBlock (width := 16384) floorBlock139 (by decide) (by decide) (by decide) c140
  have floorBlock141 : Valid 2310150 (170207,2310137,30,-164,-183) :=
    advanceBlock (width := 16384) floorBlock140 (by decide) (by decide) (by decide) c141
  have floorBlock142 : Valid 2326534 (171291,2326517,10,-133,-183) :=
    advanceBlock (width := 16384) floorBlock141 (by decide) (by decide) (by decide) c142
  have floorBlock143 : Valid 2342918 (172409,2342869,30,-113,-183) :=
    advanceBlock (width := 16384) floorBlock142 (by decide) (by decide) (by decide) c143
  have floorBlock144 : Valid 2359302 (173513,2359267,6,-143,-183) :=
    advanceBlock (width := 16384) floorBlock143 (by decide) (by decide) (by decide) c144
  have floorBlock145 : Valid 2375686 (174620,2375671,30,-145,-183) :=
    advanceBlock (width := 16384) floorBlock144 (by decide) (by decide) (by decide) c145
  have floorBlock146 : Valid 2392070 (175761,2392067,10,-134,-183) :=
    advanceBlock (width := 16384) floorBlock145 (by decide) (by decide) (by decide) c146
  have floorBlock147 : Valid 2408454 (176860,2408437,6,-137,-183) :=
    advanceBlock (width := 16384) floorBlock146 (by decide) (by decide) (by decide) c147
  have floorBlock148 : Valid 2424838 (177974,2424833,6,-129,-183) :=
    advanceBlock (width := 16384) floorBlock147 (by decide) (by decide) (by decide) c148
  have floorBlock149 : Valid 2441222 (179082,2441221,12,-150,-183) :=
    advanceBlock (width := 16384) floorBlock148 (by decide) (by decide) (by decide) c149
  have floorBlock150 : Valid 2457606 (180196,2457569,6,-137,-183) :=
    advanceBlock (width := 16384) floorBlock149 (by decide) (by decide) (by decide) c150
  have floorBlock151 : Valid 2473990 (181310,2473979,12,-157,-183) :=
    advanceBlock (width := 16384) floorBlock150 (by decide) (by decide) (by decide) c151
  have floorBlock152 : Valid 2490374 (182419,2490337,8,-191,-193) :=
    advanceBlock (width := 16384) floorBlock151 (by decide) (by decide) (by decide) c152
  have floorBlock153 : Valid 2506758 (183535,2506729,6,-232,-234) :=
    advanceBlock (width := 16384) floorBlock152 (by decide) (by decide) (by decide) c153
  have floorBlock154 : Valid 2523142 (184634,2523139,6,-239,-251) :=
    advanceBlock (width := 16384) floorBlock153 (by decide) (by decide) (by decide) c154
  have floorBlock155 : Valid 2539526 (185765,2539519,6,-242,-251) :=
    advanceBlock (width := 16384) floorBlock154 (by decide) (by decide) (by decide) c155
  have floorBlock156 : Valid 2555910 (186865,2555897,4,-212,-251) :=
    advanceBlock (width := 16384) floorBlock155 (by decide) (by decide) (by decide) c156
  have floorBlock157 : Valid 2572294 (187974,2572289,10,-242,-251) :=
    advanceBlock (width := 16384) floorBlock156 (by decide) (by decide) (by decide) c157
  have floorBlock158 : Valid 2588678 (189110,2588671,2,-253,-267) :=
    advanceBlock (width := 16384) floorBlock157 (by decide) (by decide) (by decide) c158
  have floorBlock159 : Valid 2605062 (190209,2605039,18,-243,-267) :=
    advanceBlock (width := 16384) floorBlock158 (by decide) (by decide) (by decide) c159
  have floorBlock160 : Valid 2621446 (191307,2621431,44,-277,-283) :=
    advanceBlock (width := 16384) floorBlock159 (by decide) (by decide) (by decide) c160
  exact floorBlock160

private theorem numericGroup4 :
    scan 2637830 16384 ((marks sieveRows 2621446) % 2^16384) 2621446 191307 2621431 44 (-277) (-283) = (192425,2637799,2,-295,-303) ∧
    scan 2654214 16384 ((marks sieveRows 2637830) % 2^16384) 2637830 192425 2637799 2 (-295) (-303) = (193541,2654213,4,-291,-303) ∧
    scan 2670598 16384 ((marks sieveRows 2654214) % 2^16384) 2654214 193541 2654213 4 (-291) (-303) = (194641,2670589,18,-274,-303) ∧
    scan 2686982 16384 ((marks sieveRows 2670598) % 2^16384) 2670598 194641 2670589 18 (-274) (-303) = (195746,2686979,6,-245,-303) ∧
    scan 2703366 16384 ((marks sieveRows 2686982) % 2^16384) 2686982 195746 2686979 6 (-245) (-303) = (196860,2703347,6,-231,-303) ∧
    scan 2719750 16384 ((marks sieveRows 2703366) % 2^16384) 2703366 196860 2703347 6 (-231) (-303) = (198007,2719747,6,-235,-303) ∧
    scan 2736134 16384 ((marks sieveRows 2719750) % 2^16384) 2719750 198007 2719747 6 (-235) (-303) = (199062,2736131,42,-211,-303) ∧
    scan 2752518 16384 ((marks sieveRows 2736134) % 2^16384) 2736134 199062 2736131 42 (-211) (-303) = (200168,2752517,4,-235,-303) ∧
    scan 2768902 16384 ((marks sieveRows 2752518) % 2^16384) 2752518 200168 2752517 4 (-235) (-303) = (201277,2768897,4,-252,-303) ∧
    scan 2785286 16384 ((marks sieveRows 2768902) % 2^16384) 2768902 201277 2768897 4 (-252) (-303) = (202375,2785273,12,-244,-303) ∧
    scan 2801670 16384 ((marks sieveRows 2785286) % 2^16384) 2785286 202375 2785273 12 (-244) (-303) = (203469,2801641,20,-208,-303) ∧
    scan 2818054 16384 ((marks sieveRows 2801670) % 2^16384) 2801670 203469 2801641 20 (-208) (-303) = (204612,2818043,10,-217,-303) ∧
    scan 2834438 16384 ((marks sieveRows 2818054) % 2^16384) 2818054 204612 2818043 10 (-217) (-303) = (205730,2834417,4,-228,-303) ∧
    scan 2850822 16384 ((marks sieveRows 2834438) % 2^16384) 2834438 205730 2834417 4 (-228) (-303) = (206842,2850811,14,-232,-303) ∧
    scan 2867206 16384 ((marks sieveRows 2850822) % 2^16384) 2850822 206842 2850811 14 (-232) (-303) = (207936,2867107,8,-253,-303) ∧
    scan 2883590 16384 ((marks sieveRows 2867206) % 2^16384) 2867206 207936 2867107 8 (-253) (-303) = (209013,2883577,14,-250,-303) ∧
    scan 2899974 16384 ((marks sieveRows 2883590) % 2^16384) 2883590 209013 2883577 14 (-250) (-303) = (210105,2899943,12,-238,-303) ∧
    scan 2916358 16384 ((marks sieveRows 2899974) % 2^16384) 2899974 210105 2899943 12 (-238) (-303) = (211204,2916343,6,-249,-303) ∧
    scan 2932742 16384 ((marks sieveRows 2916358) % 2^16384) 2916358 211204 2916343 6 (-249) (-303) = (212304,2932711,8,-234,-303) ∧
    scan 2949126 16384 ((marks sieveRows 2932742) % 2^16384) 2932742 212304 2932711 8 (-234) (-303) = (213389,2949119,6,-232,-303) ∧
    scan 2965510 16384 ((marks sieveRows 2949126) % 2^16384) 2949126 213389 2949119 6 (-232) (-303) = (214491,2965499,16,-237,-303) ∧
    scan 2981894 16384 ((marks sieveRows 2965510) % 2^16384) 2965510 214491 2965499 16 (-237) (-303) = (215593,2981887,14,-237,-303) ∧
    scan 2998278 16384 ((marks sieveRows 2981894) % 2^16384) 2981894 215593 2981887 14 (-237) (-303) = (216702,2998253,10,-222,-303) ∧
    scan 3014662 16384 ((marks sieveRows 2998278) % 2^16384) 2998278 216702 2998253 10 (-222) (-303) = (217807,3014659,6,-220,-303) ∧
    scan 3031046 16384 ((marks sieveRows 3014662) % 2^16384) 3014662 217807 3014659 6 (-220) (-303) = (218882,3031043,12,-218,-303) ∧
    scan 3047430 16384 ((marks sieveRows 3031046) % 2^16384) 3031046 218882 3031043 12 (-218) (-303) = (219972,3047423,4,-196,-303) ∧
    scan 3063814 16384 ((marks sieveRows 3047430) % 2^16384) 3047430 219972 3047423 4 (-196) (-303) = (221050,3063803,4,-185,-303) ∧
    scan 3080198 16384 ((marks sieveRows 3063814) % 2^16384) 3063814 221050 3063803 4 (-185) (-303) = (222164,3080167,8,-180,-303) ∧
    scan 3096582 16384 ((marks sieveRows 3080198) % 2^16384) 3080198 222164 3080167 8 (-180) (-303) = (223283,3096571,18,-205,-303) ∧
    scan 3112966 16384 ((marks sieveRows 3096582) % 2^16384) 3096582 223283 3096571 18 (-205) (-303) = (224357,3112943,10,-200,-303) ∧
    scan 3129350 16384 ((marks sieveRows 3112966) % 2^16384) 3112966 224357 3112943 10 (-200) (-303) = (225463,3129323,34,-188,-303) ∧
    scan 3145734 16384 ((marks sieveRows 3129350) % 2^16384) 3129350 225463 3129323 34 (-188) (-303) = (226548,3145721,10,-194,-303) ∧
    scan 3162118 16384 ((marks sieveRows 3145734) % 2^16384) 3145734 226548 3145721 10 (-194) (-303) = (227640,3162101,34,-189,-303) ∧
    scan 3178502 16384 ((marks sieveRows 3162118) % 2^16384) 3162118 227640 3162101 34 (-189) (-303) = (228754,3178499,10,-164,-303) ∧
    scan 3194886 16384 ((marks sieveRows 3178502) % 2^16384) 3178502 228754 3178499 10 (-164) (-303) = (229861,3194881,2,-165,-303) ∧
    scan 3211270 16384 ((marks sieveRows 3194886) % 2^16384) 3194886 229861 3194881 2 (-165) (-303) = (230983,3211213,6,-144,-303) ∧
    scan 3227654 16384 ((marks sieveRows 3211270) % 2^16384) 3211270 230983 3211213 6 (-144) (-303) = (232076,3227641,2,-166,-303) ∧
    scan 3244038 16384 ((marks sieveRows 3227654) % 2^16384) 3227654 232076 3227641 2 (-166) (-303) = (233181,3244013,4,-198,-303) ∧
    scan 3260422 16384 ((marks sieveRows 3244038) % 2^16384) 3244038 233181 3244013 4 (-198) (-303) = (234274,3260417,10,-196,-303) ∧
    scan 3276806 16384 ((marks sieveRows 3260422) % 2^16384) 3260422 234274 3260417 10 (-196) (-303) = (235370,3276803,4,-203,-303) ∧ True := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

private theorem floorBlock200 : Valid 3276806 (235370,3276803,4,-203,-303) := by
  rcases numericGroup4 with ⟨c161, c162, c163, c164, c165, c166, c167, c168, c169, c170, c171, c172, c173, c174, c175, c176, c177, c178, c179, c180, c181, c182, c183, c184, c185, c186, c187, c188, c189, c190, c191, c192, c193, c194, c195, c196, c197, c198, c199, c200, _⟩
  have floorBlock161 : Valid 2637830 (192425,2637799,2,-295,-303) :=
    advanceBlock (width := 16384) floorBlock160 (by decide) (by decide) (by decide) c161
  have floorBlock162 : Valid 2654214 (193541,2654213,4,-291,-303) :=
    advanceBlock (width := 16384) floorBlock161 (by decide) (by decide) (by decide) c162
  have floorBlock163 : Valid 2670598 (194641,2670589,18,-274,-303) :=
    advanceBlock (width := 16384) floorBlock162 (by decide) (by decide) (by decide) c163
  have floorBlock164 : Valid 2686982 (195746,2686979,6,-245,-303) :=
    advanceBlock (width := 16384) floorBlock163 (by decide) (by decide) (by decide) c164
  have floorBlock165 : Valid 2703366 (196860,2703347,6,-231,-303) :=
    advanceBlock (width := 16384) floorBlock164 (by decide) (by decide) (by decide) c165
  have floorBlock166 : Valid 2719750 (198007,2719747,6,-235,-303) :=
    advanceBlock (width := 16384) floorBlock165 (by decide) (by decide) (by decide) c166
  have floorBlock167 : Valid 2736134 (199062,2736131,42,-211,-303) :=
    advanceBlock (width := 16384) floorBlock166 (by decide) (by decide) (by decide) c167
  have floorBlock168 : Valid 2752518 (200168,2752517,4,-235,-303) :=
    advanceBlock (width := 16384) floorBlock167 (by decide) (by decide) (by decide) c168
  have floorBlock169 : Valid 2768902 (201277,2768897,4,-252,-303) :=
    advanceBlock (width := 16384) floorBlock168 (by decide) (by decide) (by decide) c169
  have floorBlock170 : Valid 2785286 (202375,2785273,12,-244,-303) :=
    advanceBlock (width := 16384) floorBlock169 (by decide) (by decide) (by decide) c170
  have floorBlock171 : Valid 2801670 (203469,2801641,20,-208,-303) :=
    advanceBlock (width := 16384) floorBlock170 (by decide) (by decide) (by decide) c171
  have floorBlock172 : Valid 2818054 (204612,2818043,10,-217,-303) :=
    advanceBlock (width := 16384) floorBlock171 (by decide) (by decide) (by decide) c172
  have floorBlock173 : Valid 2834438 (205730,2834417,4,-228,-303) :=
    advanceBlock (width := 16384) floorBlock172 (by decide) (by decide) (by decide) c173
  have floorBlock174 : Valid 2850822 (206842,2850811,14,-232,-303) :=
    advanceBlock (width := 16384) floorBlock173 (by decide) (by decide) (by decide) c174
  have floorBlock175 : Valid 2867206 (207936,2867107,8,-253,-303) :=
    advanceBlock (width := 16384) floorBlock174 (by decide) (by decide) (by decide) c175
  have floorBlock176 : Valid 2883590 (209013,2883577,14,-250,-303) :=
    advanceBlock (width := 16384) floorBlock175 (by decide) (by decide) (by decide) c176
  have floorBlock177 : Valid 2899974 (210105,2899943,12,-238,-303) :=
    advanceBlock (width := 16384) floorBlock176 (by decide) (by decide) (by decide) c177
  have floorBlock178 : Valid 2916358 (211204,2916343,6,-249,-303) :=
    advanceBlock (width := 16384) floorBlock177 (by decide) (by decide) (by decide) c178
  have floorBlock179 : Valid 2932742 (212304,2932711,8,-234,-303) :=
    advanceBlock (width := 16384) floorBlock178 (by decide) (by decide) (by decide) c179
  have floorBlock180 : Valid 2949126 (213389,2949119,6,-232,-303) :=
    advanceBlock (width := 16384) floorBlock179 (by decide) (by decide) (by decide) c180
  have floorBlock181 : Valid 2965510 (214491,2965499,16,-237,-303) :=
    advanceBlock (width := 16384) floorBlock180 (by decide) (by decide) (by decide) c181
  have floorBlock182 : Valid 2981894 (215593,2981887,14,-237,-303) :=
    advanceBlock (width := 16384) floorBlock181 (by decide) (by decide) (by decide) c182
  have floorBlock183 : Valid 2998278 (216702,2998253,10,-222,-303) :=
    advanceBlock (width := 16384) floorBlock182 (by decide) (by decide) (by decide) c183
  have floorBlock184 : Valid 3014662 (217807,3014659,6,-220,-303) :=
    advanceBlock (width := 16384) floorBlock183 (by decide) (by decide) (by decide) c184
  have floorBlock185 : Valid 3031046 (218882,3031043,12,-218,-303) :=
    advanceBlock (width := 16384) floorBlock184 (by decide) (by decide) (by decide) c185
  have floorBlock186 : Valid 3047430 (219972,3047423,4,-196,-303) :=
    advanceBlock (width := 16384) floorBlock185 (by decide) (by decide) (by decide) c186
  have floorBlock187 : Valid 3063814 (221050,3063803,4,-185,-303) :=
    advanceBlock (width := 16384) floorBlock186 (by decide) (by decide) (by decide) c187
  have floorBlock188 : Valid 3080198 (222164,3080167,8,-180,-303) :=
    advanceBlock (width := 16384) floorBlock187 (by decide) (by decide) (by decide) c188
  have floorBlock189 : Valid 3096582 (223283,3096571,18,-205,-303) :=
    advanceBlock (width := 16384) floorBlock188 (by decide) (by decide) (by decide) c189
  have floorBlock190 : Valid 3112966 (224357,3112943,10,-200,-303) :=
    advanceBlock (width := 16384) floorBlock189 (by decide) (by decide) (by decide) c190
  have floorBlock191 : Valid 3129350 (225463,3129323,34,-188,-303) :=
    advanceBlock (width := 16384) floorBlock190 (by decide) (by decide) (by decide) c191
  have floorBlock192 : Valid 3145734 (226548,3145721,10,-194,-303) :=
    advanceBlock (width := 16384) floorBlock191 (by decide) (by decide) (by decide) c192
  have floorBlock193 : Valid 3162118 (227640,3162101,34,-189,-303) :=
    advanceBlock (width := 16384) floorBlock192 (by decide) (by decide) (by decide) c193
  have floorBlock194 : Valid 3178502 (228754,3178499,10,-164,-303) :=
    advanceBlock (width := 16384) floorBlock193 (by decide) (by decide) (by decide) c194
  have floorBlock195 : Valid 3194886 (229861,3194881,2,-165,-303) :=
    advanceBlock (width := 16384) floorBlock194 (by decide) (by decide) (by decide) c195
  have floorBlock196 : Valid 3211270 (230983,3211213,6,-144,-303) :=
    advanceBlock (width := 16384) floorBlock195 (by decide) (by decide) (by decide) c196
  have floorBlock197 : Valid 3227654 (232076,3227641,2,-166,-303) :=
    advanceBlock (width := 16384) floorBlock196 (by decide) (by decide) (by decide) c197
  have floorBlock198 : Valid 3244038 (233181,3244013,4,-198,-303) :=
    advanceBlock (width := 16384) floorBlock197 (by decide) (by decide) (by decide) c198
  have floorBlock199 : Valid 3260422 (234274,3260417,10,-196,-303) :=
    advanceBlock (width := 16384) floorBlock198 (by decide) (by decide) (by decide) c199
  have floorBlock200 : Valid 3276806 (235370,3276803,4,-203,-303) :=
    advanceBlock (width := 16384) floorBlock199 (by decide) (by decide) (by decide) c200
  exact floorBlock200

private theorem numericGroup5 :
    scan 3293190 16384 ((marks sieveRows 3276806) % 2^16384) 3276806 235370 3276803 4 (-203) (-303) = (236465,3293183,6,-180,-303) ∧
    scan 3309574 16384 ((marks sieveRows 3293190) % 2^16384) 3293190 236465 3293183 6 (-180) (-303) = (237544,3309571,8,-168,-303) ∧
    scan 3325958 16384 ((marks sieveRows 3309574) % 2^16384) 3309574 237544 3309571 8 (-168) (-303) = (238636,3325957,14,-182,-303) ∧
    scan 3342342 16384 ((marks sieveRows 3325958) % 2^16384) 3325958 238636 3325957 14 (-182) (-303) = (239725,3342341,10,-150,-303) ∧
    scan 3358726 16384 ((marks sieveRows 3342342) % 2^16384) 3342342 239725 3342341 10 (-150) (-303) = (240777,3358723,20,-157,-303) ∧
    scan 3375110 16384 ((marks sieveRows 3358726) % 2^16384) 3358726 240777 3358723 20 (-157) (-303) = (241873,3375109,26,-141,-303) ∧
    scan 3391494 16384 ((marks sieveRows 3375110) % 2^16384) 3375110 241873 3375109 26 (-141) (-303) = (242977,3391489,12,-177,-303) ∧
    scan 3407878 16384 ((marks sieveRows 3391494) % 2^16384) 3391494 242977 3391489 12 (-177) (-303) = (244068,3407857,6,-186,-303) ∧
    scan 3424262 16384 ((marks sieveRows 3407878) % 2^16384) 3407878 244068 3407857 6 (-186) (-303) = (245167,3424261,12,-185,-303) ∧
    scan 3440646 16384 ((marks sieveRows 3424262) % 2^16384) 3424262 245167 3424261 12 (-185) (-303) = (246281,3440627,6,-165,-303) ∧
    scan 3457030 16384 ((marks sieveRows 3440646) % 2^16384) 3440646 246281 3440627 6 (-165) (-303) = (247364,3457019,12,-141,-303) ∧
    scan 3473414 16384 ((marks sieveRows 3457030) % 2^16384) 3457030 247364 3457019 12 (-141) (-303) = (248428,3473399,16,-144,-303) ∧
    scan 3489798 16384 ((marks sieveRows 3473414) % 2^16384) 3473414 248428 3473399 16 (-144) (-303) = (249467,3489793,12,-132,-303) ∧
    scan 3506182 16384 ((marks sieveRows 3489798) % 2^16384) 3489798 249467 3489793 12 (-132) (-303) = (250562,3506179,8,-132,-303) ∧
    scan 3522566 16384 ((marks sieveRows 3506182) % 2^16384) 3506182 250562 3506179 8 (-132) (-303) = (251627,3522559,8,-147,-303) ∧
    scan 3538950 16384 ((marks sieveRows 3522566) % 2^16384) 3522566 251627 3522559 8 (-147) (-303) = (252687,3538949,16,-125,-303) ∧
    scan 3555334 16384 ((marks sieveRows 3538950) % 2^16384) 3538950 252687 3538949 16 (-125) (-303) = (253763,3555311,42,-113,-303) ∧
    scan 3571718 16384 ((marks sieveRows 3555334) % 2^16384) 3555334 253763 3555311 42 (-113) (-303) = (254866,3571699,18,-94,-303) ∧
    scan 3588102 16384 ((marks sieveRows 3571718) % 2^16384) 3571718 254866 3571699 18 (-94) (-303) = (255943,3588097,20,-70,-303) ∧
    scan 3604486 16384 ((marks sieveRows 3588102) % 2^16384) 3588102 255943 3588097 20 (-70) (-303) = (257024,3604481,30,-25,-303) ∧
    scan 3620870 16384 ((marks sieveRows 3604486) % 2^16384) 3604486 257024 3604481 30 (-25) (-303) = (258141,3620843,4,-14,-303) ∧
    scan 3637254 16384 ((marks sieveRows 3620870) % 2^16384) 3620870 258141 3620843 4 (-14) (-303) = (259243,3637223,6,-10,-303) ∧
    scan 3653638 16384 ((marks sieveRows 3637254) % 2^16384) 3637254 259243 3637223 6 (-10) (-303) = (260284,3653603,4,-24,-303) ∧
    scan 3670022 16384 ((marks sieveRows 3653638) % 2^16384) 3653638 260284 3653603 4 (-24) (-303) = (261377,3670013,12,-3,-303) ∧
    scan 3686406 16384 ((marks sieveRows 3670022) % 2^16384) 3670022 261377 3670013 12 (-3) (-303) = (262479,3686401,14,-13,-303) ∧
    scan 3702790 16384 ((marks sieveRows 3686406) % 2^16384) 3686406 262479 3686401 14 (-13) (-303) = (263581,3702757,60,2,-303) ∧
    scan 3719174 16384 ((marks sieveRows 3702790) % 2^16384) 3702790 263581 3702757 60 2 (-303) = (264660,3719167,6,-20,-303) ∧
    scan 3735558 16384 ((marks sieveRows 3719174) % 2^16384) 3719174 264660 3719167 6 (-20) (-303) = (265772,3735553,6,-17,-303) ∧
    scan 3751942 16384 ((marks sieveRows 3735558) % 2^16384) 3735558 265772 3735553 6 (-17) (-303) = (266855,3751919,12,-13,-303) ∧
    scan 3768326 16384 ((marks sieveRows 3751942) % 2^16384) 3751942 266855 3751919 12 (-13) (-303) = (267907,3768311,4,-22,-303) ∧
    scan 3784710 16384 ((marks sieveRows 3768326) % 2^16384) 3768326 267907 3768311 4 (-22) (-303) = (268983,3784691,4,4,-303) ∧
    scan 3801094 16384 ((marks sieveRows 3784710) % 2^16384) 3784710 268983 3784691 4 4 (-303) = (270054,3801073,6,48,-303) ∧
    scan 3817478 16384 ((marks sieveRows 3801094) % 2^16384) 3801094 270054 3801073 6 48 (-303) = (271157,3817447,50,38,-303) ∧
    scan 3833862 16384 ((marks sieveRows 3817478) % 2^16384) 3817478 271157 3817447 50 38 (-303) = (272243,3833833,56,53,-303) ∧
    scan 3850246 16384 ((marks sieveRows 3833862) % 2^16384) 3833862 272243 3833833 56 53 (-303) = (273336,3850241,4,61,-303) ∧
    scan 3866630 16384 ((marks sieveRows 3850246) % 2^16384) 3850246 273336 3850241 4 61 (-303) = (274394,3866627,4,44,-303) ∧
    scan 3883014 16384 ((marks sieveRows 3866630) % 2^16384) 3866630 274394 3866627 4 44 (-303) = (275466,3883001,42,34,-303) ∧
    scan 3899398 16384 ((marks sieveRows 3883014) % 2^16384) 3883014 275466 3883001 42 34 (-303) = (276569,3899383,2,27,-303) ∧
    scan 3915782 16384 ((marks sieveRows 3899398) % 2^16384) 3899398 276569 3899383 2 27 (-303) = (277639,3915781,20,42,-303) ∧
    scan 3932166 16384 ((marks sieveRows 3915782) % 2^16384) 3915782 277639 3915781 20 42 (-303) = (278736,3932153,6,18,-303) ∧ True := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

private theorem floorBlock240 : Valid 3932166 (278736,3932153,6,18,-303) := by
  rcases numericGroup5 with ⟨c201, c202, c203, c204, c205, c206, c207, c208, c209, c210, c211, c212, c213, c214, c215, c216, c217, c218, c219, c220, c221, c222, c223, c224, c225, c226, c227, c228, c229, c230, c231, c232, c233, c234, c235, c236, c237, c238, c239, c240, _⟩
  have floorBlock201 : Valid 3293190 (236465,3293183,6,-180,-303) :=
    advanceBlock (width := 16384) floorBlock200 (by decide) (by decide) (by decide) c201
  have floorBlock202 : Valid 3309574 (237544,3309571,8,-168,-303) :=
    advanceBlock (width := 16384) floorBlock201 (by decide) (by decide) (by decide) c202
  have floorBlock203 : Valid 3325958 (238636,3325957,14,-182,-303) :=
    advanceBlock (width := 16384) floorBlock202 (by decide) (by decide) (by decide) c203
  have floorBlock204 : Valid 3342342 (239725,3342341,10,-150,-303) :=
    advanceBlock (width := 16384) floorBlock203 (by decide) (by decide) (by decide) c204
  have floorBlock205 : Valid 3358726 (240777,3358723,20,-157,-303) :=
    advanceBlock (width := 16384) floorBlock204 (by decide) (by decide) (by decide) c205
  have floorBlock206 : Valid 3375110 (241873,3375109,26,-141,-303) :=
    advanceBlock (width := 16384) floorBlock205 (by decide) (by decide) (by decide) c206
  have floorBlock207 : Valid 3391494 (242977,3391489,12,-177,-303) :=
    advanceBlock (width := 16384) floorBlock206 (by decide) (by decide) (by decide) c207
  have floorBlock208 : Valid 3407878 (244068,3407857,6,-186,-303) :=
    advanceBlock (width := 16384) floorBlock207 (by decide) (by decide) (by decide) c208
  have floorBlock209 : Valid 3424262 (245167,3424261,12,-185,-303) :=
    advanceBlock (width := 16384) floorBlock208 (by decide) (by decide) (by decide) c209
  have floorBlock210 : Valid 3440646 (246281,3440627,6,-165,-303) :=
    advanceBlock (width := 16384) floorBlock209 (by decide) (by decide) (by decide) c210
  have floorBlock211 : Valid 3457030 (247364,3457019,12,-141,-303) :=
    advanceBlock (width := 16384) floorBlock210 (by decide) (by decide) (by decide) c211
  have floorBlock212 : Valid 3473414 (248428,3473399,16,-144,-303) :=
    advanceBlock (width := 16384) floorBlock211 (by decide) (by decide) (by decide) c212
  have floorBlock213 : Valid 3489798 (249467,3489793,12,-132,-303) :=
    advanceBlock (width := 16384) floorBlock212 (by decide) (by decide) (by decide) c213
  have floorBlock214 : Valid 3506182 (250562,3506179,8,-132,-303) :=
    advanceBlock (width := 16384) floorBlock213 (by decide) (by decide) (by decide) c214
  have floorBlock215 : Valid 3522566 (251627,3522559,8,-147,-303) :=
    advanceBlock (width := 16384) floorBlock214 (by decide) (by decide) (by decide) c215
  have floorBlock216 : Valid 3538950 (252687,3538949,16,-125,-303) :=
    advanceBlock (width := 16384) floorBlock215 (by decide) (by decide) (by decide) c216
  have floorBlock217 : Valid 3555334 (253763,3555311,42,-113,-303) :=
    advanceBlock (width := 16384) floorBlock216 (by decide) (by decide) (by decide) c217
  have floorBlock218 : Valid 3571718 (254866,3571699,18,-94,-303) :=
    advanceBlock (width := 16384) floorBlock217 (by decide) (by decide) (by decide) c218
  have floorBlock219 : Valid 3588102 (255943,3588097,20,-70,-303) :=
    advanceBlock (width := 16384) floorBlock218 (by decide) (by decide) (by decide) c219
  have floorBlock220 : Valid 3604486 (257024,3604481,30,-25,-303) :=
    advanceBlock (width := 16384) floorBlock219 (by decide) (by decide) (by decide) c220
  have floorBlock221 : Valid 3620870 (258141,3620843,4,-14,-303) :=
    advanceBlock (width := 16384) floorBlock220 (by decide) (by decide) (by decide) c221
  have floorBlock222 : Valid 3637254 (259243,3637223,6,-10,-303) :=
    advanceBlock (width := 16384) floorBlock221 (by decide) (by decide) (by decide) c222
  have floorBlock223 : Valid 3653638 (260284,3653603,4,-24,-303) :=
    advanceBlock (width := 16384) floorBlock222 (by decide) (by decide) (by decide) c223
  have floorBlock224 : Valid 3670022 (261377,3670013,12,-3,-303) :=
    advanceBlock (width := 16384) floorBlock223 (by decide) (by decide) (by decide) c224
  have floorBlock225 : Valid 3686406 (262479,3686401,14,-13,-303) :=
    advanceBlock (width := 16384) floorBlock224 (by decide) (by decide) (by decide) c225
  have floorBlock226 : Valid 3702790 (263581,3702757,60,2,-303) :=
    advanceBlock (width := 16384) floorBlock225 (by decide) (by decide) (by decide) c226
  have floorBlock227 : Valid 3719174 (264660,3719167,6,-20,-303) :=
    advanceBlock (width := 16384) floorBlock226 (by decide) (by decide) (by decide) c227
  have floorBlock228 : Valid 3735558 (265772,3735553,6,-17,-303) :=
    advanceBlock (width := 16384) floorBlock227 (by decide) (by decide) (by decide) c228
  have floorBlock229 : Valid 3751942 (266855,3751919,12,-13,-303) :=
    advanceBlock (width := 16384) floorBlock228 (by decide) (by decide) (by decide) c229
  have floorBlock230 : Valid 3768326 (267907,3768311,4,-22,-303) :=
    advanceBlock (width := 16384) floorBlock229 (by decide) (by decide) (by decide) c230
  have floorBlock231 : Valid 3784710 (268983,3784691,4,4,-303) :=
    advanceBlock (width := 16384) floorBlock230 (by decide) (by decide) (by decide) c231
  have floorBlock232 : Valid 3801094 (270054,3801073,6,48,-303) :=
    advanceBlock (width := 16384) floorBlock231 (by decide) (by decide) (by decide) c232
  have floorBlock233 : Valid 3817478 (271157,3817447,50,38,-303) :=
    advanceBlock (width := 16384) floorBlock232 (by decide) (by decide) (by decide) c233
  have floorBlock234 : Valid 3833862 (272243,3833833,56,53,-303) :=
    advanceBlock (width := 16384) floorBlock233 (by decide) (by decide) (by decide) c234
  have floorBlock235 : Valid 3850246 (273336,3850241,4,61,-303) :=
    advanceBlock (width := 16384) floorBlock234 (by decide) (by decide) (by decide) c235
  have floorBlock236 : Valid 3866630 (274394,3866627,4,44,-303) :=
    advanceBlock (width := 16384) floorBlock235 (by decide) (by decide) (by decide) c236
  have floorBlock237 : Valid 3883014 (275466,3883001,42,34,-303) :=
    advanceBlock (width := 16384) floorBlock236 (by decide) (by decide) (by decide) c237
  have floorBlock238 : Valid 3899398 (276569,3899383,2,27,-303) :=
    advanceBlock (width := 16384) floorBlock237 (by decide) (by decide) (by decide) c238
  have floorBlock239 : Valid 3915782 (277639,3915781,20,42,-303) :=
    advanceBlock (width := 16384) floorBlock238 (by decide) (by decide) (by decide) c239
  have floorBlock240 : Valid 3932166 (278736,3932153,6,18,-303) :=
    advanceBlock (width := 16384) floorBlock239 (by decide) (by decide) (by decide) c240
  exact floorBlock240

private theorem numericGroup6 :
    scan 3948550 16384 ((marks sieveRows 3932166) % 2^16384) 3932166 278736 3932153 6 18 (-303) = (279821,3948547,6,23,-303) ∧
    scan 3964934 16384 ((marks sieveRows 3948550) % 2^16384) 3948550 279821 3948547 6 23 (-303) = (280881,3964913,6,36,-303) ∧
    scan 3981318 16384 ((marks sieveRows 3964934) % 2^16384) 3964934 280881 3964913 6 36 (-303) = (281954,3981301,48,59,-303) ∧
    scan 3997702 16384 ((marks sieveRows 3981318) % 2^16384) 3981318 281954 3981301 48 59 (-303) = (282991,3997673,24,57,-303) ∧
    scan 4014086 16384 ((marks sieveRows 3997702) % 2^16384) 3997702 282991 3997673 24 57 (-303) = (284072,4014071,18,59,-303) ∧
    scan 4030470 16384 ((marks sieveRows 4014086) % 2^16384) 4014086 284072 4014071 18 59 (-303) = (285162,4030469,6,65,-303) ∧
    scan 4046854 16384 ((marks sieveRows 4030470) % 2^16384) 4030470 285162 4030469 6 65 (-303) = (286284,4046851,2,77,-303) ∧
    scan 4063238 16384 ((marks sieveRows 4046854) % 2^16384) 4046854 286284 4046851 2 77 (-303) = (287346,4063237,20,127,-303) ∧
    scan 4079622 16384 ((marks sieveRows 4063238) % 2^16384) 4063238 287346 4063237 20 127 (-303) = (288429,4079617,44,139,-303) ∧
    scan 4096006 16384 ((marks sieveRows 4079622) % 2^16384) 4079622 288429 4079617 44 139 (-303) = (289510,4095991,12,134,-303) ∧
    scan 4112390 16384 ((marks sieveRows 4096006) % 2^16384) 4096006 289510 4095991 12 134 (-303) = (290593,4112371,8,130,-303) ∧
    scan 4128774 16384 ((marks sieveRows 4112390) % 2^16384) 4112390 290593 4112371 8 130 (-303) = (291639,4128767,4,93,-303) ∧
    scan 4145158 16384 ((marks sieveRows 4128774) % 2^16384) 4128774 291639 4128767 4 93 (-303) = (292689,4145117,6,93,-303) ∧
    scan 4161542 16384 ((marks sieveRows 4145158) % 2^16384) 4145158 292689 4145117 6 93 (-303) = (293777,4161539,12,103,-303) ∧
    scan 4177926 16384 ((marks sieveRows 4161542) % 2^16384) 4161542 293777 4161539 12 103 (-303) = (294846,4177913,4,122,-303) ∧
    scan 4194310 16384 ((marks sieveRows 4177926) % 2^16384) 4177926 294846 4177913 4 122 (-303) = (295946,4194301,14,122,-303) ∧
    scan 4210694 16384 ((marks sieveRows 4194310) % 2^16384) 4194310 295946 4194301 14 122 (-303) = (297032,4210693,26,130,-303) ∧
    scan 4227078 16384 ((marks sieveRows 4210694) % 2^16384) 4210694 297032 4210693 26 130 (-303) = (298101,4227077,16,103,-303) ∧
    scan 4243462 16384 ((marks sieveRows 4227078) % 2^16384) 4227078 298101 4227077 16 103 (-303) = (299160,4243453,14,131,-303) ∧
    scan 4259846 16384 ((marks sieveRows 4243462) % 2^16384) 4243462 299160 4243453 14 131 (-303) = (300235,4259837,4,138,-303) ∧
    scan 4276230 16384 ((marks sieveRows 4259846) % 2^16384) 4259846 300235 4259837 4 138 (-303) = (301297,4276213,2,160,-303) ∧
    scan 4292614 16384 ((marks sieveRows 4276230) % 2^16384) 4276230 301297 4276213 2 160 (-303) = (302351,4292611,14,174,-303) ∧
    scan 4308998 16384 ((marks sieveRows 4292614) % 2^16384) 4292614 302351 4292611 14 174 (-303) = (303420,4308989,28,160,-303) ∧
    scan 4325382 16384 ((marks sieveRows 4308998) % 2^16384) 4308998 303420 4308989 28 160 (-303) = (304472,4325359,8,167,-303) ∧
    scan 4341766 16384 ((marks sieveRows 4325382) % 2^16384) 4325382 304472 4325359 8 167 (-303) = (305562,4341763,66,176,-303) ∧
    scan 4358150 16384 ((marks sieveRows 4341766) % 2^16384) 4341766 305562 4341763 66 176 (-303) = (306606,4358143,2,199,-303) ∧
    scan 4374534 16384 ((marks sieveRows 4358150) % 2^16384) 4358150 306606 4358143 2 199 (-303) = (307696,4374527,6,196,-303) ∧
    scan 4390918 16384 ((marks sieveRows 4374534) % 2^16384) 4374534 307696 4374527 6 196 (-303) = (308757,4390909,20,184,-303) ∧
    scan 4407302 16384 ((marks sieveRows 4390918) % 2^16384) 4390918 308757 4390909 20 184 (-303) = (309806,4407289,2,186,-303) ∧
    scan 4423686 16384 ((marks sieveRows 4407302) % 2^16384) 4407302 309806 4407289 2 186 (-303) = (310902,4423681,8,211,-303) ∧
    scan 4440070 16384 ((marks sieveRows 4423686) % 2^16384) 4423686 310902 4423681 8 211 (-303) = (312001,4440067,18,180,-303) ∧
    scan 4456454 16384 ((marks sieveRows 4440070) % 2^16384) 4440070 312001 4440067 18 180 (-303) = (313086,4456453,2,211,-303) ∧
    scan 4472838 16384 ((marks sieveRows 4456454) % 2^16384) 4456454 313086 4456453 2 211 (-303) = (314160,4472827,6,231,-303) ∧
    scan 4489222 16384 ((marks sieveRows 4472838) % 2^16384) 4472838 314160 4472827 6 231 (-303) = (315259,4489193,4,247,-303) ∧
    scan 4505606 16384 ((marks sieveRows 4489222) % 2^16384) 4489222 315259 4489193 4 247 (-303) = (316323,4505597,4,269,-303) ∧
    scan 4521990 16384 ((marks sieveRows 4505606) % 2^16384) 4505606 316323 4505597 4 269 (-303) = (317367,4521977,4,254,-303) ∧
    scan 4538374 16384 ((marks sieveRows 4521990) % 2^16384) 4521990 317367 4521977 4 254 (-303) = (318407,4538333,4,234,-303) ∧
    scan 4554758 16384 ((marks sieveRows 4538374) % 2^16384) 4538374 318407 4538333 4 234 (-303) = (319492,4554751,2,239,-303) ∧
    scan 4571142 16384 ((marks sieveRows 4554758) % 2^16384) 4554758 319492 4554751 2 239 (-303) = (320568,4571107,6,218,-303) ∧
    scan 4587526 16384 ((marks sieveRows 4571142) % 2^16384) 4571142 320568 4571107 6 218 (-303) = (321633,4587503,6,242,-303) ∧ True := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

private theorem floorBlock280 : Valid 4587526 (321633,4587503,6,242,-303) := by
  rcases numericGroup6 with ⟨c241, c242, c243, c244, c245, c246, c247, c248, c249, c250, c251, c252, c253, c254, c255, c256, c257, c258, c259, c260, c261, c262, c263, c264, c265, c266, c267, c268, c269, c270, c271, c272, c273, c274, c275, c276, c277, c278, c279, c280, _⟩
  have floorBlock241 : Valid 3948550 (279821,3948547,6,23,-303) :=
    advanceBlock (width := 16384) floorBlock240 (by decide) (by decide) (by decide) c241
  have floorBlock242 : Valid 3964934 (280881,3964913,6,36,-303) :=
    advanceBlock (width := 16384) floorBlock241 (by decide) (by decide) (by decide) c242
  have floorBlock243 : Valid 3981318 (281954,3981301,48,59,-303) :=
    advanceBlock (width := 16384) floorBlock242 (by decide) (by decide) (by decide) c243
  have floorBlock244 : Valid 3997702 (282991,3997673,24,57,-303) :=
    advanceBlock (width := 16384) floorBlock243 (by decide) (by decide) (by decide) c244
  have floorBlock245 : Valid 4014086 (284072,4014071,18,59,-303) :=
    advanceBlock (width := 16384) floorBlock244 (by decide) (by decide) (by decide) c245
  have floorBlock246 : Valid 4030470 (285162,4030469,6,65,-303) :=
    advanceBlock (width := 16384) floorBlock245 (by decide) (by decide) (by decide) c246
  have floorBlock247 : Valid 4046854 (286284,4046851,2,77,-303) :=
    advanceBlock (width := 16384) floorBlock246 (by decide) (by decide) (by decide) c247
  have floorBlock248 : Valid 4063238 (287346,4063237,20,127,-303) :=
    advanceBlock (width := 16384) floorBlock247 (by decide) (by decide) (by decide) c248
  have floorBlock249 : Valid 4079622 (288429,4079617,44,139,-303) :=
    advanceBlock (width := 16384) floorBlock248 (by decide) (by decide) (by decide) c249
  have floorBlock250 : Valid 4096006 (289510,4095991,12,134,-303) :=
    advanceBlock (width := 16384) floorBlock249 (by decide) (by decide) (by decide) c250
  have floorBlock251 : Valid 4112390 (290593,4112371,8,130,-303) :=
    advanceBlock (width := 16384) floorBlock250 (by decide) (by decide) (by decide) c251
  have floorBlock252 : Valid 4128774 (291639,4128767,4,93,-303) :=
    advanceBlock (width := 16384) floorBlock251 (by decide) (by decide) (by decide) c252
  have floorBlock253 : Valid 4145158 (292689,4145117,6,93,-303) :=
    advanceBlock (width := 16384) floorBlock252 (by decide) (by decide) (by decide) c253
  have floorBlock254 : Valid 4161542 (293777,4161539,12,103,-303) :=
    advanceBlock (width := 16384) floorBlock253 (by decide) (by decide) (by decide) c254
  have floorBlock255 : Valid 4177926 (294846,4177913,4,122,-303) :=
    advanceBlock (width := 16384) floorBlock254 (by decide) (by decide) (by decide) c255
  have floorBlock256 : Valid 4194310 (295946,4194301,14,122,-303) :=
    advanceBlock (width := 16384) floorBlock255 (by decide) (by decide) (by decide) c256
  have floorBlock257 : Valid 4210694 (297032,4210693,26,130,-303) :=
    advanceBlock (width := 16384) floorBlock256 (by decide) (by decide) (by decide) c257
  have floorBlock258 : Valid 4227078 (298101,4227077,16,103,-303) :=
    advanceBlock (width := 16384) floorBlock257 (by decide) (by decide) (by decide) c258
  have floorBlock259 : Valid 4243462 (299160,4243453,14,131,-303) :=
    advanceBlock (width := 16384) floorBlock258 (by decide) (by decide) (by decide) c259
  have floorBlock260 : Valid 4259846 (300235,4259837,4,138,-303) :=
    advanceBlock (width := 16384) floorBlock259 (by decide) (by decide) (by decide) c260
  have floorBlock261 : Valid 4276230 (301297,4276213,2,160,-303) :=
    advanceBlock (width := 16384) floorBlock260 (by decide) (by decide) (by decide) c261
  have floorBlock262 : Valid 4292614 (302351,4292611,14,174,-303) :=
    advanceBlock (width := 16384) floorBlock261 (by decide) (by decide) (by decide) c262
  have floorBlock263 : Valid 4308998 (303420,4308989,28,160,-303) :=
    advanceBlock (width := 16384) floorBlock262 (by decide) (by decide) (by decide) c263
  have floorBlock264 : Valid 4325382 (304472,4325359,8,167,-303) :=
    advanceBlock (width := 16384) floorBlock263 (by decide) (by decide) (by decide) c264
  have floorBlock265 : Valid 4341766 (305562,4341763,66,176,-303) :=
    advanceBlock (width := 16384) floorBlock264 (by decide) (by decide) (by decide) c265
  have floorBlock266 : Valid 4358150 (306606,4358143,2,199,-303) :=
    advanceBlock (width := 16384) floorBlock265 (by decide) (by decide) (by decide) c266
  have floorBlock267 : Valid 4374534 (307696,4374527,6,196,-303) :=
    advanceBlock (width := 16384) floorBlock266 (by decide) (by decide) (by decide) c267
  have floorBlock268 : Valid 4390918 (308757,4390909,20,184,-303) :=
    advanceBlock (width := 16384) floorBlock267 (by decide) (by decide) (by decide) c268
  have floorBlock269 : Valid 4407302 (309806,4407289,2,186,-303) :=
    advanceBlock (width := 16384) floorBlock268 (by decide) (by decide) (by decide) c269
  have floorBlock270 : Valid 4423686 (310902,4423681,8,211,-303) :=
    advanceBlock (width := 16384) floorBlock269 (by decide) (by decide) (by decide) c270
  have floorBlock271 : Valid 4440070 (312001,4440067,18,180,-303) :=
    advanceBlock (width := 16384) floorBlock270 (by decide) (by decide) (by decide) c271
  have floorBlock272 : Valid 4456454 (313086,4456453,2,211,-303) :=
    advanceBlock (width := 16384) floorBlock271 (by decide) (by decide) (by decide) c272
  have floorBlock273 : Valid 4472838 (314160,4472827,6,231,-303) :=
    advanceBlock (width := 16384) floorBlock272 (by decide) (by decide) (by decide) c273
  have floorBlock274 : Valid 4489222 (315259,4489193,4,247,-303) :=
    advanceBlock (width := 16384) floorBlock273 (by decide) (by decide) (by decide) c274
  have floorBlock275 : Valid 4505606 (316323,4505597,4,269,-303) :=
    advanceBlock (width := 16384) floorBlock274 (by decide) (by decide) (by decide) c275
  have floorBlock276 : Valid 4521990 (317367,4521977,4,254,-303) :=
    advanceBlock (width := 16384) floorBlock275 (by decide) (by decide) (by decide) c276
  have floorBlock277 : Valid 4538374 (318407,4538333,4,234,-303) :=
    advanceBlock (width := 16384) floorBlock276 (by decide) (by decide) (by decide) c277
  have floorBlock278 : Valid 4554758 (319492,4554751,2,239,-303) :=
    advanceBlock (width := 16384) floorBlock277 (by decide) (by decide) (by decide) c278
  have floorBlock279 : Valid 4571142 (320568,4571107,6,218,-303) :=
    advanceBlock (width := 16384) floorBlock278 (by decide) (by decide) (by decide) c279
  have floorBlock280 : Valid 4587526 (321633,4587503,6,242,-303) :=
    advanceBlock (width := 16384) floorBlock279 (by decide) (by decide) (by decide) c280
  exact floorBlock280

private theorem numericGroup7 :
    scan 4603910 16384 ((marks sieveRows 4587526) % 2^16384) 4587526 321633 4587503 6 242 (-303) = (322698,4603901,4,246,-303) ∧
    scan 4620294 16384 ((marks sieveRows 4603910) % 2^16384) 4603910 322698 4603901 4 246 (-303) = (323777,4620289,6,230,-303) ∧
    scan 4636678 16384 ((marks sieveRows 4620294) % 2^16384) 4620294 323777 4620289 6 230 (-303) = (324835,4636669,6,266,-303) ∧
    scan 4653062 16384 ((marks sieveRows 4636678) % 2^16384) 4636678 324835 4636669 6 266 (-303) = (325892,4653059,18,272,-303) ∧
    scan 4669446 16384 ((marks sieveRows 4653062) % 2^16384) 4653062 325892 4653059 18 272 (-303) = (326951,4669429,18,308,-303) ∧
    scan 4685830 16384 ((marks sieveRows 4669446) % 2^16384) 4669446 326951 4669429 18 308 (-303) = (328041,4685827,18,315,-303) ∧
    scan 4702214 16384 ((marks sieveRows 4685830) % 2^16384) 4685830 328041 4685827 18 315 (-303) = (329116,4702211,4,263,-303) ∧
    scan 4718598 16384 ((marks sieveRows 4702214) % 2^16384) 4702214 329116 4702211 4 263 (-303) = (330176,4718579,10,273,-303) ∧
    scan 4734982 16384 ((marks sieveRows 4718598) % 2^16384) 4718598 330176 4718579 10 273 (-303) = (331257,4734979,30,269,-303) ∧
    scan 4751366 16384 ((marks sieveRows 4734982) % 2^16384) 4734982 331257 4734979 30 269 (-303) = (332308,4751359,26,276,-303) ∧
    scan 4767750 16384 ((marks sieveRows 4751366) % 2^16384) 4751366 332308 4751359 26 276 (-303) = (333367,4767673,12,286,-303) ∧
    scan 4784134 16384 ((marks sieveRows 4767750) % 2^16384) 4767750 333367 4767673 12 286 (-303) = (334420,4784107,14,271,-303) ∧
    scan 4800518 16384 ((marks sieveRows 4784134) % 2^16384) 4784134 334420 4784107 14 271 (-303) = (335470,4800487,36,249,-303) ∧
    scan 4816902 16384 ((marks sieveRows 4800518) % 2^16384) 4800518 335470 4800487 36 249 (-303) = (336537,4816901,4,252,-303) ∧
    scan 4833286 16384 ((marks sieveRows 4816902) % 2^16384) 4816902 336537 4816901 4 252 (-303) = (337599,4833271,24,267,-303) ∧
    scan 4849670 16384 ((marks sieveRows 4833286) % 2^16384) 4833286 337599 4833271 24 267 (-303) = (338676,4849651,12,237,-303) ∧
    scan 4866054 16384 ((marks sieveRows 4849670) % 2^16384) 4849670 338676 4849651 12 237 (-303) = (339741,4866049,2,235,-303) ∧
    scan 4882438 16384 ((marks sieveRows 4866054) % 2^16384) 4866054 339741 4866049 2 235 (-303) = (340814,4882433,4,206,-303) ∧
    scan 4898822 16384 ((marks sieveRows 4882438) % 2^16384) 4882438 340814 4882433 4 206 (-303) = (341912,4898821,2,180,-303) ∧
    scan 4915206 16384 ((marks sieveRows 4898822) % 2^16384) 4898822 341912 4898821 2 180 (-303) = (342977,4915171,18,177,-303) ∧
    scan 4931590 16384 ((marks sieveRows 4915206) % 2^16384) 4915206 342977 4915171 18 177 (-303) = (344032,4931587,26,161,-303) ∧
    scan 4947974 16384 ((marks sieveRows 4931590) % 2^16384) 4931590 344032 4931587 26 161 (-303) = (345105,4947959,10,133,-303) ∧
    scan 4964358 16384 ((marks sieveRows 4947974) % 2^16384) 4947974 345105 4947959 10 133 (-303) = (346173,4964341,24,117,-303) ∧
    scan 4980742 16384 ((marks sieveRows 4964358) % 2^16384) 4964358 346173 4964341 24 117 (-303) = (347258,4980727,36,83,-303) ∧
    scan 4997126 16384 ((marks sieveRows 4980742) % 2^16384) 4980742 347258 4980727 36 83 (-303) = (348325,4997119,18,75,-303) ∧
    scan 5013510 16384 ((marks sieveRows 4997126) % 2^16384) 4997126 348325 4997119 18 75 (-303) = (349372,5013479,22,102,-303) ∧
    scan 5029894 16384 ((marks sieveRows 5013510) % 2^16384) 5013510 349372 5013479 22 102 (-303) = (350443,5029837,6,108,-303) ∧
    scan 5046278 16384 ((marks sieveRows 5029894) % 2^16384) 5029894 350443 5029837 6 108 (-303) = (351487,5046277,18,108,-303) ∧
    scan 5062662 16384 ((marks sieveRows 5046278) % 2^16384) 5046278 351487 5046277 18 108 (-303) = (352552,5062661,12,101,-303) ∧
    scan 5079046 16384 ((marks sieveRows 5062662) % 2^16384) 5062662 352552 5062661 12 101 (-303) = (353609,5079037,44,94,-303) ∧
    scan 5095430 16384 ((marks sieveRows 5079046) % 2^16384) 5079046 353609 5079037 44 94 (-303) = (354678,5095429,26,110,-303) ∧
    scan 5111814 16384 ((marks sieveRows 5095430) % 2^16384) 5095430 354678 5095429 26 110 (-303) = (355719,5111791,30,139,-303) ∧
    scan 5128198 16384 ((marks sieveRows 5111814) % 2^16384) 5111814 355719 5111791 30 139 (-303) = (356780,5128153,90,177,-303) ∧
    scan 5144582 16384 ((marks sieveRows 5128198) % 2^16384) 5128198 356780 5128153 90 177 (-303) = (357853,5144569,2,173,-303) ∧
    scan 5160966 16384 ((marks sieveRows 5144582) % 2^16384) 5144582 357853 5144569 2 173 (-303) = (358906,5160959,18,165,-303) ∧
    scan 5177350 16384 ((marks sieveRows 5160966) % 2^16384) 5160966 358906 5160959 18 165 (-303) = (359951,5177339,12,180,-303) ∧
    scan 5193734 16384 ((marks sieveRows 5177350) % 2^16384) 5177350 359951 5177339 12 180 (-303) = (360995,5193733,14,182,-303) ∧
    scan 5210118 16384 ((marks sieveRows 5193734) % 2^16384) 5193734 360995 5193733 14 182 (-303) = (362074,5210099,12,194,-303) ∧
    scan 5226502 16384 ((marks sieveRows 5210118) % 2^16384) 5210118 362074 5210099 12 194 (-303) = (363139,5226491,12,189,-303) ∧
    scan 5242886 16384 ((marks sieveRows 5226502) % 2^16384) 5226502 363139 5226491 12 189 (-303) = (364195,5242883,6,182,-303) ∧ True := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

private theorem floorBlock320 : Valid 5242886 (364195,5242883,6,182,-303) := by
  rcases numericGroup7 with ⟨c281, c282, c283, c284, c285, c286, c287, c288, c289, c290, c291, c292, c293, c294, c295, c296, c297, c298, c299, c300, c301, c302, c303, c304, c305, c306, c307, c308, c309, c310, c311, c312, c313, c314, c315, c316, c317, c318, c319, c320, _⟩
  have floorBlock281 : Valid 4603910 (322698,4603901,4,246,-303) :=
    advanceBlock (width := 16384) floorBlock280 (by decide) (by decide) (by decide) c281
  have floorBlock282 : Valid 4620294 (323777,4620289,6,230,-303) :=
    advanceBlock (width := 16384) floorBlock281 (by decide) (by decide) (by decide) c282
  have floorBlock283 : Valid 4636678 (324835,4636669,6,266,-303) :=
    advanceBlock (width := 16384) floorBlock282 (by decide) (by decide) (by decide) c283
  have floorBlock284 : Valid 4653062 (325892,4653059,18,272,-303) :=
    advanceBlock (width := 16384) floorBlock283 (by decide) (by decide) (by decide) c284
  have floorBlock285 : Valid 4669446 (326951,4669429,18,308,-303) :=
    advanceBlock (width := 16384) floorBlock284 (by decide) (by decide) (by decide) c285
  have floorBlock286 : Valid 4685830 (328041,4685827,18,315,-303) :=
    advanceBlock (width := 16384) floorBlock285 (by decide) (by decide) (by decide) c286
  have floorBlock287 : Valid 4702214 (329116,4702211,4,263,-303) :=
    advanceBlock (width := 16384) floorBlock286 (by decide) (by decide) (by decide) c287
  have floorBlock288 : Valid 4718598 (330176,4718579,10,273,-303) :=
    advanceBlock (width := 16384) floorBlock287 (by decide) (by decide) (by decide) c288
  have floorBlock289 : Valid 4734982 (331257,4734979,30,269,-303) :=
    advanceBlock (width := 16384) floorBlock288 (by decide) (by decide) (by decide) c289
  have floorBlock290 : Valid 4751366 (332308,4751359,26,276,-303) :=
    advanceBlock (width := 16384) floorBlock289 (by decide) (by decide) (by decide) c290
  have floorBlock291 : Valid 4767750 (333367,4767673,12,286,-303) :=
    advanceBlock (width := 16384) floorBlock290 (by decide) (by decide) (by decide) c291
  have floorBlock292 : Valid 4784134 (334420,4784107,14,271,-303) :=
    advanceBlock (width := 16384) floorBlock291 (by decide) (by decide) (by decide) c292
  have floorBlock293 : Valid 4800518 (335470,4800487,36,249,-303) :=
    advanceBlock (width := 16384) floorBlock292 (by decide) (by decide) (by decide) c293
  have floorBlock294 : Valid 4816902 (336537,4816901,4,252,-303) :=
    advanceBlock (width := 16384) floorBlock293 (by decide) (by decide) (by decide) c294
  have floorBlock295 : Valid 4833286 (337599,4833271,24,267,-303) :=
    advanceBlock (width := 16384) floorBlock294 (by decide) (by decide) (by decide) c295
  have floorBlock296 : Valid 4849670 (338676,4849651,12,237,-303) :=
    advanceBlock (width := 16384) floorBlock295 (by decide) (by decide) (by decide) c296
  have floorBlock297 : Valid 4866054 (339741,4866049,2,235,-303) :=
    advanceBlock (width := 16384) floorBlock296 (by decide) (by decide) (by decide) c297
  have floorBlock298 : Valid 4882438 (340814,4882433,4,206,-303) :=
    advanceBlock (width := 16384) floorBlock297 (by decide) (by decide) (by decide) c298
  have floorBlock299 : Valid 4898822 (341912,4898821,2,180,-303) :=
    advanceBlock (width := 16384) floorBlock298 (by decide) (by decide) (by decide) c299
  have floorBlock300 : Valid 4915206 (342977,4915171,18,177,-303) :=
    advanceBlock (width := 16384) floorBlock299 (by decide) (by decide) (by decide) c300
  have floorBlock301 : Valid 4931590 (344032,4931587,26,161,-303) :=
    advanceBlock (width := 16384) floorBlock300 (by decide) (by decide) (by decide) c301
  have floorBlock302 : Valid 4947974 (345105,4947959,10,133,-303) :=
    advanceBlock (width := 16384) floorBlock301 (by decide) (by decide) (by decide) c302
  have floorBlock303 : Valid 4964358 (346173,4964341,24,117,-303) :=
    advanceBlock (width := 16384) floorBlock302 (by decide) (by decide) (by decide) c303
  have floorBlock304 : Valid 4980742 (347258,4980727,36,83,-303) :=
    advanceBlock (width := 16384) floorBlock303 (by decide) (by decide) (by decide) c304
  have floorBlock305 : Valid 4997126 (348325,4997119,18,75,-303) :=
    advanceBlock (width := 16384) floorBlock304 (by decide) (by decide) (by decide) c305
  have floorBlock306 : Valid 5013510 (349372,5013479,22,102,-303) :=
    advanceBlock (width := 16384) floorBlock305 (by decide) (by decide) (by decide) c306
  have floorBlock307 : Valid 5029894 (350443,5029837,6,108,-303) :=
    advanceBlock (width := 16384) floorBlock306 (by decide) (by decide) (by decide) c307
  have floorBlock308 : Valid 5046278 (351487,5046277,18,108,-303) :=
    advanceBlock (width := 16384) floorBlock307 (by decide) (by decide) (by decide) c308
  have floorBlock309 : Valid 5062662 (352552,5062661,12,101,-303) :=
    advanceBlock (width := 16384) floorBlock308 (by decide) (by decide) (by decide) c309
  have floorBlock310 : Valid 5079046 (353609,5079037,44,94,-303) :=
    advanceBlock (width := 16384) floorBlock309 (by decide) (by decide) (by decide) c310
  have floorBlock311 : Valid 5095430 (354678,5095429,26,110,-303) :=
    advanceBlock (width := 16384) floorBlock310 (by decide) (by decide) (by decide) c311
  have floorBlock312 : Valid 5111814 (355719,5111791,30,139,-303) :=
    advanceBlock (width := 16384) floorBlock311 (by decide) (by decide) (by decide) c312
  have floorBlock313 : Valid 5128198 (356780,5128153,90,177,-303) :=
    advanceBlock (width := 16384) floorBlock312 (by decide) (by decide) (by decide) c313
  have floorBlock314 : Valid 5144582 (357853,5144569,2,173,-303) :=
    advanceBlock (width := 16384) floorBlock313 (by decide) (by decide) (by decide) c314
  have floorBlock315 : Valid 5160966 (358906,5160959,18,165,-303) :=
    advanceBlock (width := 16384) floorBlock314 (by decide) (by decide) (by decide) c315
  have floorBlock316 : Valid 5177350 (359951,5177339,12,180,-303) :=
    advanceBlock (width := 16384) floorBlock315 (by decide) (by decide) (by decide) c316
  have floorBlock317 : Valid 5193734 (360995,5193733,14,182,-303) :=
    advanceBlock (width := 16384) floorBlock316 (by decide) (by decide) (by decide) c317
  have floorBlock318 : Valid 5210118 (362074,5210099,12,194,-303) :=
    advanceBlock (width := 16384) floorBlock317 (by decide) (by decide) (by decide) c318
  have floorBlock319 : Valid 5226502 (363139,5226491,12,189,-303) :=
    advanceBlock (width := 16384) floorBlock318 (by decide) (by decide) (by decide) c319
  have floorBlock320 : Valid 5242886 (364195,5242883,6,182,-303) :=
    advanceBlock (width := 16384) floorBlock319 (by decide) (by decide) (by decide) c320
  exact floorBlock320

private theorem numericGroup8 :
    scan 5259270 16384 ((marks sieveRows 5242886) % 2^16384) 5242886 364195 5242883 6 182 (-303) = (365268,5259269,6,167,-303) ∧
    scan 5275654 16384 ((marks sieveRows 5259270) % 2^16384) 5259270 365268 5259269 6 167 (-303) = (366337,5275639,56,149,-303) ∧
    scan 5292038 16384 ((marks sieveRows 5275654) % 2^16384) 5275654 366337 5275639 56 149 (-303) = (367389,5292031,14,159,-303) ∧
    scan 5308422 16384 ((marks sieveRows 5292038) % 2^16384) 5292038 367389 5292031 14 159 (-303) = (368456,5308417,38,145,-303) ∧
    scan 5324806 16384 ((marks sieveRows 5308422) % 2^16384) 5308422 368456 5308417 38 145 (-303) = (369492,5324801,12,144,-303) ∧
    scan 5341190 16384 ((marks sieveRows 5324806) % 2^16384) 5324806 369492 5324801 12 144 (-303) = (370564,5341187,10,140,-303) ∧
    scan 5357574 16384 ((marks sieveRows 5341190) % 2^16384) 5341190 370564 5341187 10 140 (-303) = (371616,5357557,20,176,-303) ∧
    scan 5373958 16384 ((marks sieveRows 5357574) % 2^16384) 5357574 371616 5357557 20 176 (-303) = (372662,5373931,8,174,-303) ∧
    scan 5390342 16384 ((marks sieveRows 5373958) % 2^16384) 5373958 372662 5373931 8 174 (-303) = (373744,5390327,4,156,-303) ∧
    scan 5406726 16384 ((marks sieveRows 5390342) % 2^16384) 5390342 373744 5390327 4 156 (-303) = (374777,5406719,12,157,-303) ∧
    scan 5423110 16384 ((marks sieveRows 5406726) % 2^16384) 5406726 374777 5406719 12 157 (-303) = (375839,5423071,14,127,-303) ∧
    scan 5439494 16384 ((marks sieveRows 5423110) % 2^16384) 5423110 375839 5423071 14 127 (-303) = (376902,5439479,16,132,-303) ∧
    scan 5455878 16384 ((marks sieveRows 5439494) % 2^16384) 5439494 376902 5439479 16 132 (-303) = (377956,5455867,8,151,-303) ∧
    scan 5472262 16384 ((marks sieveRows 5455878) % 2^16384) 5455878 377956 5455867 8 151 (-303) = (379013,5472239,12,169,-303) ∧
    scan 5488646 16384 ((marks sieveRows 5472262) % 2^16384) 5472262 379013 5472239 12 169 (-303) = (380060,5488607,6,173,-303) ∧
    scan 5505030 16384 ((marks sieveRows 5488646) % 2^16384) 5488646 380060 5488607 6 173 (-303) = (381112,5505023,22,159,-303) ∧
    scan 5521414 16384 ((marks sieveRows 5505030) % 2^16384) 5505030 381112 5505023 22 159 (-303) = (382157,5521393,2,149,-303) ∧
    scan 5537798 16384 ((marks sieveRows 5521414) % 2^16384) 5521414 382157 5521393 2 149 (-303) = (383217,5537789,6,134,-303) ∧
    scan 5554182 16384 ((marks sieveRows 5537798) % 2^16384) 5537798 383217 5537789 6 134 (-303) = (384249,5554169,6,165,-303) ∧
    scan 5570566 16384 ((marks sieveRows 5554182) % 2^16384) 5554182 384249 5554169 6 165 (-303) = (385310,5570533,14,173,-303) ∧
    scan 5586950 16384 ((marks sieveRows 5570566) % 2^16384) 5570566 385310 5570533 14 173 (-303) = (386359,5586943,60,167,-303) ∧
    scan 5603334 16384 ((marks sieveRows 5586950) % 2^16384) 5586950 386359 5586943 60 167 (-303) = (387407,5603291,24,197,-303) ∧
    scan 5619718 16384 ((marks sieveRows 5603334) % 2^16384) 5603334 387407 5603291 24 197 (-303) = (388459,5619709,6,172,-303) ∧
    scan 5636102 16384 ((marks sieveRows 5619718) % 2^16384) 5619718 388459 5619709 6 172 (-303) = (389512,5636077,8,183,-303) ∧
    scan 5652486 16384 ((marks sieveRows 5636102) % 2^16384) 5636102 389512 5636077 8 183 (-303) = (390543,5652469,38,161,-303) ∧
    scan 5668870 16384 ((marks sieveRows 5652486) % 2^16384) 5652486 390543 5652469 38 161 (-303) = (391581,5668867,38,153,-303) ∧
    scan 5685254 16384 ((marks sieveRows 5668870) % 2^16384) 5668870 391581 5668867 38 153 (-303) = (392625,5685241,14,131,-303) ∧
    scan 5701638 16384 ((marks sieveRows 5685254) % 2^16384) 5685254 392625 5685241 14 131 (-303) = (393710,5701637,10,183,-303) ∧
    scan 5718022 16384 ((marks sieveRows 5701638) % 2^16384) 5701638 393710 5701637 10 183 (-303) = (394771,5717977,14,178,-303) ∧
    scan 5734406 16384 ((marks sieveRows 5718022) % 2^16384) 5718022 394771 5717977 14 178 (-303) = (395816,5734357,14,210,-303) ∧
    scan 5750790 16384 ((marks sieveRows 5734406) % 2^16384) 5734406 395816 5734357 14 210 (-303) = (396867,5750747,10,190,-303) ∧
    scan 5767174 16384 ((marks sieveRows 5750790) % 2^16384) 5750790 396867 5750747 10 190 (-303) = (397907,5767171,2,189,-303) ∧
    scan 5783558 16384 ((marks sieveRows 5767174) % 2^16384) 5767174 397907 5767171 2 189 (-303) = (398948,5783551,2,214,-303) ∧
    scan 5799942 16384 ((marks sieveRows 5783558) % 2^16384) 5783558 398948 5783551 2 214 (-303) = (399987,5799931,2,200,-303) ∧
    scan 5816326 16384 ((marks sieveRows 5799942) % 2^16384) 5799942 399987 5799931 2 200 (-303) = (401051,5816303,36,192,-303) ∧
    scan 5832710 16384 ((marks sieveRows 5816326) % 2^16384) 5816326 401051 5816303 36 192 (-303) = (402094,5832709,30,197,-303) ∧
    scan 5849094 16384 ((marks sieveRows 5832710) % 2^16384) 5832710 402094 5832709 30 197 (-303) = (403146,5849089,2,201,-303) ∧
    scan 5865478 16384 ((marks sieveRows 5849094) % 2^16384) 5849094 403146 5849089 2 201 (-303) = (404178,5865473,6,192,-303) ∧
    scan 5881862 16384 ((marks sieveRows 5865478) % 2^16384) 5865478 404178 5865473 6 192 (-303) = (405237,5881831,8,222,-303) ∧
    scan 5898246 16384 ((marks sieveRows 5881862) % 2^16384) 5881862 405237 5881831 8 222 (-303) = (406314,5898209,10,228,-303) ∧ True := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

private theorem floorBlock360 : Valid 5898246 (406314,5898209,10,228,-303) := by
  rcases numericGroup8 with ⟨c321, c322, c323, c324, c325, c326, c327, c328, c329, c330, c331, c332, c333, c334, c335, c336, c337, c338, c339, c340, c341, c342, c343, c344, c345, c346, c347, c348, c349, c350, c351, c352, c353, c354, c355, c356, c357, c358, c359, c360, _⟩
  have floorBlock321 : Valid 5259270 (365268,5259269,6,167,-303) :=
    advanceBlock (width := 16384) floorBlock320 (by decide) (by decide) (by decide) c321
  have floorBlock322 : Valid 5275654 (366337,5275639,56,149,-303) :=
    advanceBlock (width := 16384) floorBlock321 (by decide) (by decide) (by decide) c322
  have floorBlock323 : Valid 5292038 (367389,5292031,14,159,-303) :=
    advanceBlock (width := 16384) floorBlock322 (by decide) (by decide) (by decide) c323
  have floorBlock324 : Valid 5308422 (368456,5308417,38,145,-303) :=
    advanceBlock (width := 16384) floorBlock323 (by decide) (by decide) (by decide) c324
  have floorBlock325 : Valid 5324806 (369492,5324801,12,144,-303) :=
    advanceBlock (width := 16384) floorBlock324 (by decide) (by decide) (by decide) c325
  have floorBlock326 : Valid 5341190 (370564,5341187,10,140,-303) :=
    advanceBlock (width := 16384) floorBlock325 (by decide) (by decide) (by decide) c326
  have floorBlock327 : Valid 5357574 (371616,5357557,20,176,-303) :=
    advanceBlock (width := 16384) floorBlock326 (by decide) (by decide) (by decide) c327
  have floorBlock328 : Valid 5373958 (372662,5373931,8,174,-303) :=
    advanceBlock (width := 16384) floorBlock327 (by decide) (by decide) (by decide) c328
  have floorBlock329 : Valid 5390342 (373744,5390327,4,156,-303) :=
    advanceBlock (width := 16384) floorBlock328 (by decide) (by decide) (by decide) c329
  have floorBlock330 : Valid 5406726 (374777,5406719,12,157,-303) :=
    advanceBlock (width := 16384) floorBlock329 (by decide) (by decide) (by decide) c330
  have floorBlock331 : Valid 5423110 (375839,5423071,14,127,-303) :=
    advanceBlock (width := 16384) floorBlock330 (by decide) (by decide) (by decide) c331
  have floorBlock332 : Valid 5439494 (376902,5439479,16,132,-303) :=
    advanceBlock (width := 16384) floorBlock331 (by decide) (by decide) (by decide) c332
  have floorBlock333 : Valid 5455878 (377956,5455867,8,151,-303) :=
    advanceBlock (width := 16384) floorBlock332 (by decide) (by decide) (by decide) c333
  have floorBlock334 : Valid 5472262 (379013,5472239,12,169,-303) :=
    advanceBlock (width := 16384) floorBlock333 (by decide) (by decide) (by decide) c334
  have floorBlock335 : Valid 5488646 (380060,5488607,6,173,-303) :=
    advanceBlock (width := 16384) floorBlock334 (by decide) (by decide) (by decide) c335
  have floorBlock336 : Valid 5505030 (381112,5505023,22,159,-303) :=
    advanceBlock (width := 16384) floorBlock335 (by decide) (by decide) (by decide) c336
  have floorBlock337 : Valid 5521414 (382157,5521393,2,149,-303) :=
    advanceBlock (width := 16384) floorBlock336 (by decide) (by decide) (by decide) c337
  have floorBlock338 : Valid 5537798 (383217,5537789,6,134,-303) :=
    advanceBlock (width := 16384) floorBlock337 (by decide) (by decide) (by decide) c338
  have floorBlock339 : Valid 5554182 (384249,5554169,6,165,-303) :=
    advanceBlock (width := 16384) floorBlock338 (by decide) (by decide) (by decide) c339
  have floorBlock340 : Valid 5570566 (385310,5570533,14,173,-303) :=
    advanceBlock (width := 16384) floorBlock339 (by decide) (by decide) (by decide) c340
  have floorBlock341 : Valid 5586950 (386359,5586943,60,167,-303) :=
    advanceBlock (width := 16384) floorBlock340 (by decide) (by decide) (by decide) c341
  have floorBlock342 : Valid 5603334 (387407,5603291,24,197,-303) :=
    advanceBlock (width := 16384) floorBlock341 (by decide) (by decide) (by decide) c342
  have floorBlock343 : Valid 5619718 (388459,5619709,6,172,-303) :=
    advanceBlock (width := 16384) floorBlock342 (by decide) (by decide) (by decide) c343
  have floorBlock344 : Valid 5636102 (389512,5636077,8,183,-303) :=
    advanceBlock (width := 16384) floorBlock343 (by decide) (by decide) (by decide) c344
  have floorBlock345 : Valid 5652486 (390543,5652469,38,161,-303) :=
    advanceBlock (width := 16384) floorBlock344 (by decide) (by decide) (by decide) c345
  have floorBlock346 : Valid 5668870 (391581,5668867,38,153,-303) :=
    advanceBlock (width := 16384) floorBlock345 (by decide) (by decide) (by decide) c346
  have floorBlock347 : Valid 5685254 (392625,5685241,14,131,-303) :=
    advanceBlock (width := 16384) floorBlock346 (by decide) (by decide) (by decide) c347
  have floorBlock348 : Valid 5701638 (393710,5701637,10,183,-303) :=
    advanceBlock (width := 16384) floorBlock347 (by decide) (by decide) (by decide) c348
  have floorBlock349 : Valid 5718022 (394771,5717977,14,178,-303) :=
    advanceBlock (width := 16384) floorBlock348 (by decide) (by decide) (by decide) c349
  have floorBlock350 : Valid 5734406 (395816,5734357,14,210,-303) :=
    advanceBlock (width := 16384) floorBlock349 (by decide) (by decide) (by decide) c350
  have floorBlock351 : Valid 5750790 (396867,5750747,10,190,-303) :=
    advanceBlock (width := 16384) floorBlock350 (by decide) (by decide) (by decide) c351
  have floorBlock352 : Valid 5767174 (397907,5767171,2,189,-303) :=
    advanceBlock (width := 16384) floorBlock351 (by decide) (by decide) (by decide) c352
  have floorBlock353 : Valid 5783558 (398948,5783551,2,214,-303) :=
    advanceBlock (width := 16384) floorBlock352 (by decide) (by decide) (by decide) c353
  have floorBlock354 : Valid 5799942 (399987,5799931,2,200,-303) :=
    advanceBlock (width := 16384) floorBlock353 (by decide) (by decide) (by decide) c354
  have floorBlock355 : Valid 5816326 (401051,5816303,36,192,-303) :=
    advanceBlock (width := 16384) floorBlock354 (by decide) (by decide) (by decide) c355
  have floorBlock356 : Valid 5832710 (402094,5832709,30,197,-303) :=
    advanceBlock (width := 16384) floorBlock355 (by decide) (by decide) (by decide) c356
  have floorBlock357 : Valid 5849094 (403146,5849089,2,201,-303) :=
    advanceBlock (width := 16384) floorBlock356 (by decide) (by decide) (by decide) c357
  have floorBlock358 : Valid 5865478 (404178,5865473,6,192,-303) :=
    advanceBlock (width := 16384) floorBlock357 (by decide) (by decide) (by decide) c358
  have floorBlock359 : Valid 5881862 (405237,5881831,8,222,-303) :=
    advanceBlock (width := 16384) floorBlock358 (by decide) (by decide) (by decide) c359
  have floorBlock360 : Valid 5898246 (406314,5898209,10,228,-303) :=
    advanceBlock (width := 16384) floorBlock359 (by decide) (by decide) (by decide) c360
  exact floorBlock360

private theorem numericGroup9 :
    scan 5914630 16384 ((marks sieveRows 5898246) % 2^16384) 5898246 406314 5898209 10 228 (-303) = (407392,5914627,18,199,-303) ∧
    scan 5931014 16384 ((marks sieveRows 5914630) % 2^16384) 5914630 407392 5914627 18 199 (-303) = (408458,5930963,6,165,-303) ∧
    scan 5947398 16384 ((marks sieveRows 5931014) % 2^16384) 5931014 408458 5930963 6 165 (-303) = (409507,5947397,6,164,-303) ∧
    scan 5963782 16384 ((marks sieveRows 5947398) % 2^16384) 5947398 409507 5947397 6 164 (-303) = (410553,5963773,12,154,-303) ∧
    scan 5980166 16384 ((marks sieveRows 5963782) % 2^16384) 5963782 410553 5963773 12 154 (-303) = (411588,5980151,22,153,-303) ∧
    scan 5996550 16384 ((marks sieveRows 5980166) % 2^16384) 5980166 411588 5980151 22 153 (-303) = (412628,5996539,12,135,-303) ∧
    scan 6012934 16384 ((marks sieveRows 5996550) % 2^16384) 5996550 412628 5996539 12 135 (-303) = (413694,6012899,6,171,-303) ∧
    scan 6029318 16384 ((marks sieveRows 6012934) % 2^16384) 6012934 413694 6012899 6 171 (-303) = (414770,6029299,18,203,-303) ∧
    scan 6045702 16384 ((marks sieveRows 6029318) % 2^16384) 6029318 414770 6029299 18 203 (-303) = (415781,6045701,22,190,-303) ∧
    scan 6062086 16384 ((marks sieveRows 6045702) % 2^16384) 6045702 415781 6045701 22 190 (-303) = (416824,6062053,14,227,-303) ∧
    scan 6078470 16384 ((marks sieveRows 6062086) % 2^16384) 6062086 416824 6062053 14 227 (-303) = (417872,6078451,12,248,-303) ∧
    scan 6094854 16384 ((marks sieveRows 6078470) % 2^16384) 6078470 417872 6078451 12 248 (-303) = (418898,6094807,20,273,-303) ∧
    scan 6111238 16384 ((marks sieveRows 6094854) % 2^16384) 6094854 418898 6094807 20 273 (-303) = (419976,6111233,4,278,-303) ∧
    scan 6127622 16384 ((marks sieveRows 6111238) % 2^16384) 6111238 419976 6111233 4 278 (-303) = (421015,6127609,6,311,-303) ∧
    scan 6144006 16384 ((marks sieveRows 6127622) % 2^16384) 6127622 421015 6127609 6 311 (-303) = (422062,6144001,2,328,-303) ∧
    scan 6160390 16384 ((marks sieveRows 6144006) % 2^16384) 6144006 422062 6144001 2 328 (-303) = (423118,6160381,2,339,-303) ∧
    scan 6176774 16384 ((marks sieveRows 6160390) % 2^16384) 6160390 423118 6160381 2 339 (-303) = (424171,6176747,6,341,-303) ∧
    scan 6193158 16384 ((marks sieveRows 6176774) % 2^16384) 6176774 424171 6176747 6 341 (-303) = (425185,6193157,24,371,-303) ∧
    scan 6209542 16384 ((marks sieveRows 6193158) % 2^16384) 6193158 425185 6193157 24 371 (-303) = (426258,6209537,10,357,-303) ∧
    scan 6225926 16384 ((marks sieveRows 6209542) % 2^16384) 6209542 426258 6209537 10 357 (-303) = (427275,6225917,18,361,-303) ∧
    scan 6242310 16384 ((marks sieveRows 6225926) % 2^16384) 6225926 427275 6225917 18 361 (-303) = (428334,6242263,2,378,-303) ∧
    scan 6258694 16384 ((marks sieveRows 6242310) % 2^16384) 6242310 428334 6242263 2 378 (-303) = (429386,6258689,12,379,-303) ∧
    scan 6275078 16384 ((marks sieveRows 6258694) % 2^16384) 6258694 429386 6258689 12 379 (-303) = (430437,6275077,24,343,-303) ∧
    scan 6291462 16384 ((marks sieveRows 6275078) % 2^16384) 6275078 430437 6275077 24 343 (-303) = (431501,6291449,12,332,-303) ∧
    scan 6307846 16384 ((marks sieveRows 6291462) % 2^16384) 6291462 431501 6291449 12 332 (-303) = (432589,6307841,10,308,-303) ∧
    scan 6324230 16384 ((marks sieveRows 6307846) % 2^16384) 6307846 432589 6307841 10 308 (-303) = (433627,6324223,20,334,-303) ∧
    scan 6340614 16384 ((marks sieveRows 6324230) % 2^16384) 6324230 433627 6324223 20 334 (-303) = (434668,6340597,24,335,-303) ∧
    scan 6356998 16384 ((marks sieveRows 6340614) % 2^16384) 6340614 434668 6340597 24 335 (-303) = (435710,6356983,2,346,-303) ∧
    scan 6373382 16384 ((marks sieveRows 6356998) % 2^16384) 6356998 435710 6356983 2 346 (-303) = (436729,6373363,26,329,-303) ∧
    scan 6389766 16384 ((marks sieveRows 6373382) % 2^16384) 6373382 436729 6373363 26 329 (-303) = (437743,6389749,8,298,-303) ∧
    scan 6406150 16384 ((marks sieveRows 6389766) % 2^16384) 6389766 437743 6389749 8 298 (-303) = (438799,6406123,12,308,-303) ∧
    scan 6422534 16384 ((marks sieveRows 6406150) % 2^16384) 6406150 438799 6406123 12 308 (-303) = (439839,6422531,12,309,-303) ∧
    scan 6438918 16384 ((marks sieveRows 6422534) % 2^16384) 6422534 439839 6422531 12 309 (-303) = (440861,6438911,18,350,-303) ∧
    scan 6455302 16384 ((marks sieveRows 6438918) % 2^16384) 6438918 440861 6438911 18 350 (-303) = (441921,6455297,34,358,-303) ∧
    scan 6471686 16384 ((marks sieveRows 6455302) % 2^16384) 6455302 441921 6455297 34 358 (-303) = (442962,6471677,10,369,-303) ∧
    scan 6488070 16384 ((marks sieveRows 6471686) % 2^16384) 6471686 442962 6471677 10 369 (-303) = (443986,6488023,20,354,-303) ∧
    scan 6504454 16384 ((marks sieveRows 6488070) % 2^16384) 6488070 443986 6488023 20 354 (-303) = (445060,6504419,18,374,-303) ∧
    scan 6520838 16384 ((marks sieveRows 6504454) % 2^16384) 6504454 445060 6504419 18 374 (-303) = (446095,6520837,6,335,-303) ∧
    scan 6537222 16384 ((marks sieveRows 6520838) % 2^16384) 6520838 446095 6520837 6 335 (-303) = (447139,6537217,6,340,-303) ∧
    scan 6553606 16384 ((marks sieveRows 6537222) % 2^16384) 6537222 447139 6537217 6 340 (-303) = (448181,6553577,6,317,-303) ∧ True := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

private theorem floorBlock400 : Valid 6553606 (448181,6553577,6,317,-303) := by
  rcases numericGroup9 with ⟨c361, c362, c363, c364, c365, c366, c367, c368, c369, c370, c371, c372, c373, c374, c375, c376, c377, c378, c379, c380, c381, c382, c383, c384, c385, c386, c387, c388, c389, c390, c391, c392, c393, c394, c395, c396, c397, c398, c399, c400, _⟩
  have floorBlock361 : Valid 5914630 (407392,5914627,18,199,-303) :=
    advanceBlock (width := 16384) floorBlock360 (by decide) (by decide) (by decide) c361
  have floorBlock362 : Valid 5931014 (408458,5930963,6,165,-303) :=
    advanceBlock (width := 16384) floorBlock361 (by decide) (by decide) (by decide) c362
  have floorBlock363 : Valid 5947398 (409507,5947397,6,164,-303) :=
    advanceBlock (width := 16384) floorBlock362 (by decide) (by decide) (by decide) c363
  have floorBlock364 : Valid 5963782 (410553,5963773,12,154,-303) :=
    advanceBlock (width := 16384) floorBlock363 (by decide) (by decide) (by decide) c364
  have floorBlock365 : Valid 5980166 (411588,5980151,22,153,-303) :=
    advanceBlock (width := 16384) floorBlock364 (by decide) (by decide) (by decide) c365
  have floorBlock366 : Valid 5996550 (412628,5996539,12,135,-303) :=
    advanceBlock (width := 16384) floorBlock365 (by decide) (by decide) (by decide) c366
  have floorBlock367 : Valid 6012934 (413694,6012899,6,171,-303) :=
    advanceBlock (width := 16384) floorBlock366 (by decide) (by decide) (by decide) c367
  have floorBlock368 : Valid 6029318 (414770,6029299,18,203,-303) :=
    advanceBlock (width := 16384) floorBlock367 (by decide) (by decide) (by decide) c368
  have floorBlock369 : Valid 6045702 (415781,6045701,22,190,-303) :=
    advanceBlock (width := 16384) floorBlock368 (by decide) (by decide) (by decide) c369
  have floorBlock370 : Valid 6062086 (416824,6062053,14,227,-303) :=
    advanceBlock (width := 16384) floorBlock369 (by decide) (by decide) (by decide) c370
  have floorBlock371 : Valid 6078470 (417872,6078451,12,248,-303) :=
    advanceBlock (width := 16384) floorBlock370 (by decide) (by decide) (by decide) c371
  have floorBlock372 : Valid 6094854 (418898,6094807,20,273,-303) :=
    advanceBlock (width := 16384) floorBlock371 (by decide) (by decide) (by decide) c372
  have floorBlock373 : Valid 6111238 (419976,6111233,4,278,-303) :=
    advanceBlock (width := 16384) floorBlock372 (by decide) (by decide) (by decide) c373
  have floorBlock374 : Valid 6127622 (421015,6127609,6,311,-303) :=
    advanceBlock (width := 16384) floorBlock373 (by decide) (by decide) (by decide) c374
  have floorBlock375 : Valid 6144006 (422062,6144001,2,328,-303) :=
    advanceBlock (width := 16384) floorBlock374 (by decide) (by decide) (by decide) c375
  have floorBlock376 : Valid 6160390 (423118,6160381,2,339,-303) :=
    advanceBlock (width := 16384) floorBlock375 (by decide) (by decide) (by decide) c376
  have floorBlock377 : Valid 6176774 (424171,6176747,6,341,-303) :=
    advanceBlock (width := 16384) floorBlock376 (by decide) (by decide) (by decide) c377
  have floorBlock378 : Valid 6193158 (425185,6193157,24,371,-303) :=
    advanceBlock (width := 16384) floorBlock377 (by decide) (by decide) (by decide) c378
  have floorBlock379 : Valid 6209542 (426258,6209537,10,357,-303) :=
    advanceBlock (width := 16384) floorBlock378 (by decide) (by decide) (by decide) c379
  have floorBlock380 : Valid 6225926 (427275,6225917,18,361,-303) :=
    advanceBlock (width := 16384) floorBlock379 (by decide) (by decide) (by decide) c380
  have floorBlock381 : Valid 6242310 (428334,6242263,2,378,-303) :=
    advanceBlock (width := 16384) floorBlock380 (by decide) (by decide) (by decide) c381
  have floorBlock382 : Valid 6258694 (429386,6258689,12,379,-303) :=
    advanceBlock (width := 16384) floorBlock381 (by decide) (by decide) (by decide) c382
  have floorBlock383 : Valid 6275078 (430437,6275077,24,343,-303) :=
    advanceBlock (width := 16384) floorBlock382 (by decide) (by decide) (by decide) c383
  have floorBlock384 : Valid 6291462 (431501,6291449,12,332,-303) :=
    advanceBlock (width := 16384) floorBlock383 (by decide) (by decide) (by decide) c384
  have floorBlock385 : Valid 6307846 (432589,6307841,10,308,-303) :=
    advanceBlock (width := 16384) floorBlock384 (by decide) (by decide) (by decide) c385
  have floorBlock386 : Valid 6324230 (433627,6324223,20,334,-303) :=
    advanceBlock (width := 16384) floorBlock385 (by decide) (by decide) (by decide) c386
  have floorBlock387 : Valid 6340614 (434668,6340597,24,335,-303) :=
    advanceBlock (width := 16384) floorBlock386 (by decide) (by decide) (by decide) c387
  have floorBlock388 : Valid 6356998 (435710,6356983,2,346,-303) :=
    advanceBlock (width := 16384) floorBlock387 (by decide) (by decide) (by decide) c388
  have floorBlock389 : Valid 6373382 (436729,6373363,26,329,-303) :=
    advanceBlock (width := 16384) floorBlock388 (by decide) (by decide) (by decide) c389
  have floorBlock390 : Valid 6389766 (437743,6389749,8,298,-303) :=
    advanceBlock (width := 16384) floorBlock389 (by decide) (by decide) (by decide) c390
  have floorBlock391 : Valid 6406150 (438799,6406123,12,308,-303) :=
    advanceBlock (width := 16384) floorBlock390 (by decide) (by decide) (by decide) c391
  have floorBlock392 : Valid 6422534 (439839,6422531,12,309,-303) :=
    advanceBlock (width := 16384) floorBlock391 (by decide) (by decide) (by decide) c392
  have floorBlock393 : Valid 6438918 (440861,6438911,18,350,-303) :=
    advanceBlock (width := 16384) floorBlock392 (by decide) (by decide) (by decide) c393
  have floorBlock394 : Valid 6455302 (441921,6455297,34,358,-303) :=
    advanceBlock (width := 16384) floorBlock393 (by decide) (by decide) (by decide) c394
  have floorBlock395 : Valid 6471686 (442962,6471677,10,369,-303) :=
    advanceBlock (width := 16384) floorBlock394 (by decide) (by decide) (by decide) c395
  have floorBlock396 : Valid 6488070 (443986,6488023,20,354,-303) :=
    advanceBlock (width := 16384) floorBlock395 (by decide) (by decide) (by decide) c396
  have floorBlock397 : Valid 6504454 (445060,6504419,18,374,-303) :=
    advanceBlock (width := 16384) floorBlock396 (by decide) (by decide) (by decide) c397
  have floorBlock398 : Valid 6520838 (446095,6520837,6,335,-303) :=
    advanceBlock (width := 16384) floorBlock397 (by decide) (by decide) (by decide) c398
  have floorBlock399 : Valid 6537222 (447139,6537217,6,340,-303) :=
    advanceBlock (width := 16384) floorBlock398 (by decide) (by decide) (by decide) c399
  have floorBlock400 : Valid 6553606 (448181,6553577,6,317,-303) :=
    advanceBlock (width := 16384) floorBlock399 (by decide) (by decide) (by decide) c400
  exact floorBlock400

private theorem numericGroup10 :
    scan 6569990 16384 ((marks sieveRows 6553606) % 2^16384) 6553606 448181 6553577 6 317 (-303) = (449226,6569987,16,312,-303) ∧
    scan 6586374 16384 ((marks sieveRows 6569990) % 2^16384) 6569990 449226 6569987 16 312 (-303) = (450297,6586373,16,307,-303) ∧
    scan 6602758 16384 ((marks sieveRows 6586374) % 2^16384) 6586374 450297 6586373 16 307 (-303) = (451338,6602753,16,312,-303) ∧
    scan 6619142 16384 ((marks sieveRows 6602758) % 2^16384) 6602758 451338 6602753 16 312 (-303) = (452413,6619141,2,326,-303) ∧
    scan 6635526 16384 ((marks sieveRows 6619142) % 2^16384) 6619142 452413 6619141 2 326 (-303) = (453415,6635521,8,357,-303) ∧
    scan 6651910 16384 ((marks sieveRows 6635526) % 2^16384) 6635526 453415 6635521 8 357 (-303) = (454451,6651907,50,387,-303) ∧
    scan 6668294 16384 ((marks sieveRows 6651910) % 2^16384) 6651910 454451 6651907 50 387 (-303) = (455485,6668273,4,401,-303) ∧
    scan 6684678 16384 ((marks sieveRows 6668294) % 2^16384) 6668294 455485 6668273 4 401 (-303) = (456518,6684677,4,389,-303) ∧
    scan 6701062 16384 ((marks sieveRows 6684678) % 2^16384) 6684678 456518 6684677 4 389 (-303) = (457563,6701039,10,390,-303) ∧
    scan 6717446 16384 ((marks sieveRows 6701062) % 2^16384) 6701062 457563 6701039 10 390 (-303) = (458635,6717433,6,370,-303) ∧
    scan 6733830 16384 ((marks sieveRows 6717446) % 2^16384) 6717446 458635 6717433 6 370 (-303) = (459678,6733823,6,363,-303) ∧
    scan 6750214 16384 ((marks sieveRows 6733830) % 2^16384) 6733830 459678 6733823 6 363 (-303) = (460717,6750209,6,348,-303) ∧
    scan 6766598 16384 ((marks sieveRows 6750214) % 2^16384) 6750214 460717 6750209 6 348 (-303) = (461773,6766583,4,350,-303) ∧
    scan 6782982 16384 ((marks sieveRows 6766598) % 2^16384) 6766598 461773 6766583 4 350 (-303) = (462805,6782977,8,370,-303) ∧
    scan 6799366 16384 ((marks sieveRows 6782982) % 2^16384) 6782982 462805 6782977 8 370 (-303) = (463830,6799363,20,381,-303) ∧
    scan 6815750 16384 ((marks sieveRows 6799366) % 2^16384) 6799366 463830 6799363 20 381 (-303) = (464881,6815749,8,396,-303) ∧
    scan 6832134 16384 ((marks sieveRows 6815750) % 2^16384) 6815750 464881 6815749 8 396 (-303) = (465924,6832103,4,379,-303) ∧
    scan 6848518 16384 ((marks sieveRows 6832134) % 2^16384) 6832134 465924 6832103 4 379 (-303) = (466968,6848509,26,391,-303) ∧
    scan 6864902 16384 ((marks sieveRows 6848518) % 2^16384) 6848518 466968 6848509 26 391 (-303) = (468043,6864881,28,389,-303) ∧
    scan 6881286 16384 ((marks sieveRows 6864902) % 2^16384) 6864902 468043 6864881 28 389 (-303) = (469088,6881269,6,370,-303) ∧
    scan 6897670 16384 ((marks sieveRows 6881286) % 2^16384) 6881286 469088 6881269 6 370 (-303) = (470141,6897659,16,392,-303) ∧
    scan 6914054 16384 ((marks sieveRows 6897670) % 2^16384) 6897670 470141 6897659 16 392 (-303) = (471171,6914021,18,409,-303) ∧
    scan 6930438 16384 ((marks sieveRows 6914054) % 2^16384) 6914054 471171 6914021 18 409 (-303) = (472202,6930431,22,395,-303) ∧
    scan 6946822 16384 ((marks sieveRows 6930438) % 2^16384) 6930438 472202 6930431 22 395 (-303) = (473247,6946817,4,390,-303) ∧
    scan 6963206 16384 ((marks sieveRows 6946822) % 2^16384) 6946822 473247 6946817 4 390 (-303) = (474315,6963199,20,365,-303) ∧
    scan 6979590 16384 ((marks sieveRows 6963206) % 2^16384) 6963206 474315 6963199 20 365 (-303) = (475355,6979579,6,345,-303) ∧
    scan 6995974 16384 ((marks sieveRows 6979590) % 2^16384) 6979590 475355 6979579 6 345 (-303) = (476387,6995957,6,368,-303) ∧
    scan 7012358 16384 ((marks sieveRows 6995974) % 2^16384) 6995974 476387 6995957 6 368 (-303) = (477414,7012337,4,351,-303) ∧
    scan 7028742 16384 ((marks sieveRows 7012358) % 2^16384) 7012358 477414 7012337 4 351 (-303) = (478480,7028741,22,371,-303) ∧
    scan 7045126 16384 ((marks sieveRows 7028742) % 2^16384) 7028742 478480 7028741 22 371 (-303) = (479542,7045111,2,364,-303) ∧
    scan 7061510 16384 ((marks sieveRows 7045126) % 2^16384) 7045126 479542 7045111 2 364 (-303) = (480584,7061501,12,350,-303) ∧
    scan 7077894 16384 ((marks sieveRows 7061510) % 2^16384) 7061510 480584 7061501 12 350 (-303) = (481615,7077893,10,382,-303) ∧
    scan 7094278 16384 ((marks sieveRows 7077894) % 2^16384) 7077894 481615 7077893 10 382 (-303) = (482658,7094251,18,394,-303) ∧
    scan 7110662 16384 ((marks sieveRows 7094278) % 2^16384) 7094278 482658 7094251 18 394 (-303) = (483716,7110661,2,404,-303) ∧
    scan 7127046 16384 ((marks sieveRows 7110662) % 2^16384) 7110662 483716 7110661 2 404 (-303) = (484730,7127039,12,411,-303) ∧
    scan 7143430 16384 ((marks sieveRows 7127046) % 2^16384) 7127046 484730 7127039 12 411 (-303) = (485754,7143421,2,444,-303) ∧
    scan 7159814 16384 ((marks sieveRows 7143430) % 2^16384) 7143430 485754 7143421 2 444 (-303) = (486795,7159813,2,462,-303) ∧
    scan 7176198 16384 ((marks sieveRows 7159814) % 2^16384) 7159814 486795 7159813 2 462 (-303) = (487819,7176181,2,468,-303) ∧
    scan 7192582 16384 ((marks sieveRows 7176198) % 2^16384) 7176198 487819 7176181 2 468 (-303) = (488857,7192579,6,491,-303) ∧
    scan 7208966 16384 ((marks sieveRows 7192582) % 2^16384) 7192582 488857 7192579 6 491 (-303) = (489886,7208951,10,519,-303) ∧ True := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

private theorem floorBlock440 : Valid 7208966 (489886,7208951,10,519,-303) := by
  rcases numericGroup10 with ⟨c401, c402, c403, c404, c405, c406, c407, c408, c409, c410, c411, c412, c413, c414, c415, c416, c417, c418, c419, c420, c421, c422, c423, c424, c425, c426, c427, c428, c429, c430, c431, c432, c433, c434, c435, c436, c437, c438, c439, c440, _⟩
  have floorBlock401 : Valid 6569990 (449226,6569987,16,312,-303) :=
    advanceBlock (width := 16384) floorBlock400 (by decide) (by decide) (by decide) c401
  have floorBlock402 : Valid 6586374 (450297,6586373,16,307,-303) :=
    advanceBlock (width := 16384) floorBlock401 (by decide) (by decide) (by decide) c402
  have floorBlock403 : Valid 6602758 (451338,6602753,16,312,-303) :=
    advanceBlock (width := 16384) floorBlock402 (by decide) (by decide) (by decide) c403
  have floorBlock404 : Valid 6619142 (452413,6619141,2,326,-303) :=
    advanceBlock (width := 16384) floorBlock403 (by decide) (by decide) (by decide) c404
  have floorBlock405 : Valid 6635526 (453415,6635521,8,357,-303) :=
    advanceBlock (width := 16384) floorBlock404 (by decide) (by decide) (by decide) c405
  have floorBlock406 : Valid 6651910 (454451,6651907,50,387,-303) :=
    advanceBlock (width := 16384) floorBlock405 (by decide) (by decide) (by decide) c406
  have floorBlock407 : Valid 6668294 (455485,6668273,4,401,-303) :=
    advanceBlock (width := 16384) floorBlock406 (by decide) (by decide) (by decide) c407
  have floorBlock408 : Valid 6684678 (456518,6684677,4,389,-303) :=
    advanceBlock (width := 16384) floorBlock407 (by decide) (by decide) (by decide) c408
  have floorBlock409 : Valid 6701062 (457563,6701039,10,390,-303) :=
    advanceBlock (width := 16384) floorBlock408 (by decide) (by decide) (by decide) c409
  have floorBlock410 : Valid 6717446 (458635,6717433,6,370,-303) :=
    advanceBlock (width := 16384) floorBlock409 (by decide) (by decide) (by decide) c410
  have floorBlock411 : Valid 6733830 (459678,6733823,6,363,-303) :=
    advanceBlock (width := 16384) floorBlock410 (by decide) (by decide) (by decide) c411
  have floorBlock412 : Valid 6750214 (460717,6750209,6,348,-303) :=
    advanceBlock (width := 16384) floorBlock411 (by decide) (by decide) (by decide) c412
  have floorBlock413 : Valid 6766598 (461773,6766583,4,350,-303) :=
    advanceBlock (width := 16384) floorBlock412 (by decide) (by decide) (by decide) c413
  have floorBlock414 : Valid 6782982 (462805,6782977,8,370,-303) :=
    advanceBlock (width := 16384) floorBlock413 (by decide) (by decide) (by decide) c414
  have floorBlock415 : Valid 6799366 (463830,6799363,20,381,-303) :=
    advanceBlock (width := 16384) floorBlock414 (by decide) (by decide) (by decide) c415
  have floorBlock416 : Valid 6815750 (464881,6815749,8,396,-303) :=
    advanceBlock (width := 16384) floorBlock415 (by decide) (by decide) (by decide) c416
  have floorBlock417 : Valid 6832134 (465924,6832103,4,379,-303) :=
    advanceBlock (width := 16384) floorBlock416 (by decide) (by decide) (by decide) c417
  have floorBlock418 : Valid 6848518 (466968,6848509,26,391,-303) :=
    advanceBlock (width := 16384) floorBlock417 (by decide) (by decide) (by decide) c418
  have floorBlock419 : Valid 6864902 (468043,6864881,28,389,-303) :=
    advanceBlock (width := 16384) floorBlock418 (by decide) (by decide) (by decide) c419
  have floorBlock420 : Valid 6881286 (469088,6881269,6,370,-303) :=
    advanceBlock (width := 16384) floorBlock419 (by decide) (by decide) (by decide) c420
  have floorBlock421 : Valid 6897670 (470141,6897659,16,392,-303) :=
    advanceBlock (width := 16384) floorBlock420 (by decide) (by decide) (by decide) c421
  have floorBlock422 : Valid 6914054 (471171,6914021,18,409,-303) :=
    advanceBlock (width := 16384) floorBlock421 (by decide) (by decide) (by decide) c422
  have floorBlock423 : Valid 6930438 (472202,6930431,22,395,-303) :=
    advanceBlock (width := 16384) floorBlock422 (by decide) (by decide) (by decide) c423
  have floorBlock424 : Valid 6946822 (473247,6946817,4,390,-303) :=
    advanceBlock (width := 16384) floorBlock423 (by decide) (by decide) (by decide) c424
  have floorBlock425 : Valid 6963206 (474315,6963199,20,365,-303) :=
    advanceBlock (width := 16384) floorBlock424 (by decide) (by decide) (by decide) c425
  have floorBlock426 : Valid 6979590 (475355,6979579,6,345,-303) :=
    advanceBlock (width := 16384) floorBlock425 (by decide) (by decide) (by decide) c426
  have floorBlock427 : Valid 6995974 (476387,6995957,6,368,-303) :=
    advanceBlock (width := 16384) floorBlock426 (by decide) (by decide) (by decide) c427
  have floorBlock428 : Valid 7012358 (477414,7012337,4,351,-303) :=
    advanceBlock (width := 16384) floorBlock427 (by decide) (by decide) (by decide) c428
  have floorBlock429 : Valid 7028742 (478480,7028741,22,371,-303) :=
    advanceBlock (width := 16384) floorBlock428 (by decide) (by decide) (by decide) c429
  have floorBlock430 : Valid 7045126 (479542,7045111,2,364,-303) :=
    advanceBlock (width := 16384) floorBlock429 (by decide) (by decide) (by decide) c430
  have floorBlock431 : Valid 7061510 (480584,7061501,12,350,-303) :=
    advanceBlock (width := 16384) floorBlock430 (by decide) (by decide) (by decide) c431
  have floorBlock432 : Valid 7077894 (481615,7077893,10,382,-303) :=
    advanceBlock (width := 16384) floorBlock431 (by decide) (by decide) (by decide) c432
  have floorBlock433 : Valid 7094278 (482658,7094251,18,394,-303) :=
    advanceBlock (width := 16384) floorBlock432 (by decide) (by decide) (by decide) c433
  have floorBlock434 : Valid 7110662 (483716,7110661,2,404,-303) :=
    advanceBlock (width := 16384) floorBlock433 (by decide) (by decide) (by decide) c434
  have floorBlock435 : Valid 7127046 (484730,7127039,12,411,-303) :=
    advanceBlock (width := 16384) floorBlock434 (by decide) (by decide) (by decide) c435
  have floorBlock436 : Valid 7143430 (485754,7143421,2,444,-303) :=
    advanceBlock (width := 16384) floorBlock435 (by decide) (by decide) (by decide) c436
  have floorBlock437 : Valid 7159814 (486795,7159813,2,462,-303) :=
    advanceBlock (width := 16384) floorBlock436 (by decide) (by decide) (by decide) c437
  have floorBlock438 : Valid 7176198 (487819,7176181,2,468,-303) :=
    advanceBlock (width := 16384) floorBlock437 (by decide) (by decide) (by decide) c438
  have floorBlock439 : Valid 7192582 (488857,7192579,6,491,-303) :=
    advanceBlock (width := 16384) floorBlock438 (by decide) (by decide) (by decide) c439
  have floorBlock440 : Valid 7208966 (489886,7208951,10,519,-303) :=
    advanceBlock (width := 16384) floorBlock439 (by decide) (by decide) (by decide) c440
  exact floorBlock440

private theorem numericGroup11 :
    scan 7225350 16384 ((marks sieveRows 7208966) % 2^16384) 7208966 489886 7208951 10 519 (-303) = (490926,7225349,22,509,-303) ∧
    scan 7241734 16384 ((marks sieveRows 7225350) % 2^16384) 7225350 490926 7225349 22 509 (-303) = (491959,7241723,22,502,-303) ∧
    scan 7258118 16384 ((marks sieveRows 7241734) % 2^16384) 7241734 491959 7241723 22 502 (-303) = (493001,7258109,16,514,-303) ∧
    scan 7274502 16384 ((marks sieveRows 7258118) % 2^16384) 7258118 493001 7258109 16 514 (-303) = (494050,7274489,10,529,-303) ∧
    scan 7290886 16384 ((marks sieveRows 7274502) % 2^16384) 7274502 494050 7274489 10 529 (-303) = (495089,7290883,20,535,-303) ∧
    scan 7307270 16384 ((marks sieveRows 7290886) % 2^16384) 7290886 495089 7290883 20 535 (-303) = (496117,7307239,20,521,-303) ∧
    scan 7323654 16384 ((marks sieveRows 7307270) % 2^16384) 7307270 496117 7307239 20 521 (-303) = (497155,7323647,24,499,-303) ∧
    scan 7340038 16384 ((marks sieveRows 7323654) % 2^16384) 7323654 497155 7323647 24 499 (-303) = (498177,7340033,24,479,-303) ∧
    scan 7356422 16384 ((marks sieveRows 7340038) % 2^16384) 7340038 498177 7340033 24 479 (-303) = (499213,7356421,12,520,-303) ∧
    scan 7372806 16384 ((marks sieveRows 7356422) % 2^16384) 7356422 499213 7356421 12 520 (-303) = (500241,7372753,32,523,-303) ∧
    scan 7389190 16384 ((marks sieveRows 7372806) % 2^16384) 7372806 500241 7372753 32 523 (-303) = (501293,7389181,32,496,-303) ∧
    scan 7405574 16384 ((marks sieveRows 7389190) % 2^16384) 7389190 501293 7389181 32 496 (-303) = (502304,7405571,24,499,-303) ∧
    scan 7421958 16384 ((marks sieveRows 7405574) % 2^16384) 7405574 502304 7405571 24 499 (-303) = (503345,7421923,32,497,-303) ∧
    scan 7438342 16384 ((marks sieveRows 7421958) % 2^16384) 7421958 503345 7421923 32 497 (-303) = (504379,7438339,2,475,-303) ∧
    scan 7454726 16384 ((marks sieveRows 7438342) % 2^16384) 7438342 504379 7438339 2 475 (-303) = (505432,7454701,50,510,-303) ∧
    scan 7471110 16384 ((marks sieveRows 7454726) % 2^16384) 7454726 505432 7454701 50 510 (-303) = (506438,7471099,18,506,-303) ∧
    scan 7487494 16384 ((marks sieveRows 7471110) % 2^16384) 7471110 506438 7471099 18 506 (-303) = (507492,7487453,4,497,-303) ∧
    scan 7503878 16384 ((marks sieveRows 7487494) % 2^16384) 7487494 507492 7487453 4 497 (-303) = (508496,7503877,8,511,-303) ∧
    scan 7520262 16384 ((marks sieveRows 7503878) % 2^16384) 7503878 508496 7503877 8 511 (-303) = (509526,7520221,12,497,-303) ∧
    scan 7536646 16384 ((marks sieveRows 7520262) % 2^16384) 7520262 509526 7520221 12 497 (-303) = (510552,7536637,48,519,-303) ∧
    scan 7553030 16384 ((marks sieveRows 7536646) % 2^16384) 7536646 510552 7536637 48 519 (-303) = (511619,7553027,10,533,-303) ∧
    scan 7569414 16384 ((marks sieveRows 7553030) % 2^16384) 7553030 511619 7553027 10 533 (-303) = (512631,7569409,20,526,-303) ∧
    scan 7585798 16384 ((marks sieveRows 7569414) % 2^16384) 7569414 512631 7569409 20 526 (-303) = (513644,7585789,18,541,-303) ∧
    scan 7602182 16384 ((marks sieveRows 7585798) % 2^16384) 7585798 513644 7585789 18 541 (-303) = (514704,7602151,8,548,-303) ∧
    scan 7618566 16384 ((marks sieveRows 7602182) % 2^16384) 7602182 514704 7602151 8 548 (-303) = (515748,7618549,2,509,-303) ∧
    scan 7634950 16384 ((marks sieveRows 7618566) % 2^16384) 7618566 515748 7618549 2 509 (-303) = (516786,7634933,4,518,-303) ∧
    scan 7651334 16384 ((marks sieveRows 7634950) % 2^16384) 7634950 516786 7634933 4 518 (-303) = (517817,7651289,12,520,-303) ∧
    scan 7667718 16384 ((marks sieveRows 7651334) % 2^16384) 7651334 517817 7651289 12 520 (-303) = (518854,7667713,2,545,-303) ∧
    scan 7684102 16384 ((marks sieveRows 7667718) % 2^16384) 7667718 518854 7667713 2 545 (-303) = (519883,7684091,4,575,-303) ∧
    scan 7700486 16384 ((marks sieveRows 7684102) % 2^16384) 7684102 519883 7684091 4 575 (-303) = (520938,7700479,8,589,-303) ∧
    scan 7716870 16384 ((marks sieveRows 7700486) % 2^16384) 7700486 520938 7700479 8 589 (-303) = (521963,7716847,14,589,-303) ∧
    scan 7733254 16384 ((marks sieveRows 7716870) % 2^16384) 7716870 521963 7716847 14 589 (-303) = (522988,7733251,18,572,-303) ∧
    scan 7749638 16384 ((marks sieveRows 7733254) % 2^16384) 7733254 522988 7733251 18 572 (-303) = (524006,7749611,18,584,-303) ∧
    scan 7766022 16384 ((marks sieveRows 7749638) % 2^16384) 7749638 524006 7749611 18 584 (-303) = (525034,7766021,12,569,-303) ∧
    scan 7782406 16384 ((marks sieveRows 7766022) % 2^16384) 7766022 525034 7766021 12 569 (-303) = (526068,7782403,26,587,-303) ∧
    scan 7798790 16384 ((marks sieveRows 7782406) % 2^16384) 7782406 526068 7782403 26 587 (-303) = (527071,7798783,30,596,-303) ∧
    scan 7815174 16384 ((marks sieveRows 7798790) % 2^16384) 7798790 527071 7798783 30 596 (-303) = (528136,7815169,6,611,-303) ∧
    scan 7831558 16384 ((marks sieveRows 7815174) % 2^16384) 7815174 528136 7815169 6 611 (-303) = (529147,7831517,6,637,-303) ∧
    scan 7847942 16384 ((marks sieveRows 7831558) % 2^16384) 7831558 529147 7831517 6 637 (-303) = (530217,7847941,14,677,-303) ∧
    scan 7864326 16384 ((marks sieveRows 7847942) % 2^16384) 7847942 530217 7847941 14 677 (-303) = (531251,7864301,10,696,-303) ∧ True := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

private theorem floorBlock480 : Valid 7864326 (531251,7864301,10,696,-303) := by
  rcases numericGroup11 with ⟨c441, c442, c443, c444, c445, c446, c447, c448, c449, c450, c451, c452, c453, c454, c455, c456, c457, c458, c459, c460, c461, c462, c463, c464, c465, c466, c467, c468, c469, c470, c471, c472, c473, c474, c475, c476, c477, c478, c479, c480, _⟩
  have floorBlock441 : Valid 7225350 (490926,7225349,22,509,-303) :=
    advanceBlock (width := 16384) floorBlock440 (by decide) (by decide) (by decide) c441
  have floorBlock442 : Valid 7241734 (491959,7241723,22,502,-303) :=
    advanceBlock (width := 16384) floorBlock441 (by decide) (by decide) (by decide) c442
  have floorBlock443 : Valid 7258118 (493001,7258109,16,514,-303) :=
    advanceBlock (width := 16384) floorBlock442 (by decide) (by decide) (by decide) c443
  have floorBlock444 : Valid 7274502 (494050,7274489,10,529,-303) :=
    advanceBlock (width := 16384) floorBlock443 (by decide) (by decide) (by decide) c444
  have floorBlock445 : Valid 7290886 (495089,7290883,20,535,-303) :=
    advanceBlock (width := 16384) floorBlock444 (by decide) (by decide) (by decide) c445
  have floorBlock446 : Valid 7307270 (496117,7307239,20,521,-303) :=
    advanceBlock (width := 16384) floorBlock445 (by decide) (by decide) (by decide) c446
  have floorBlock447 : Valid 7323654 (497155,7323647,24,499,-303) :=
    advanceBlock (width := 16384) floorBlock446 (by decide) (by decide) (by decide) c447
  have floorBlock448 : Valid 7340038 (498177,7340033,24,479,-303) :=
    advanceBlock (width := 16384) floorBlock447 (by decide) (by decide) (by decide) c448
  have floorBlock449 : Valid 7356422 (499213,7356421,12,520,-303) :=
    advanceBlock (width := 16384) floorBlock448 (by decide) (by decide) (by decide) c449
  have floorBlock450 : Valid 7372806 (500241,7372753,32,523,-303) :=
    advanceBlock (width := 16384) floorBlock449 (by decide) (by decide) (by decide) c450
  have floorBlock451 : Valid 7389190 (501293,7389181,32,496,-303) :=
    advanceBlock (width := 16384) floorBlock450 (by decide) (by decide) (by decide) c451
  have floorBlock452 : Valid 7405574 (502304,7405571,24,499,-303) :=
    advanceBlock (width := 16384) floorBlock451 (by decide) (by decide) (by decide) c452
  have floorBlock453 : Valid 7421958 (503345,7421923,32,497,-303) :=
    advanceBlock (width := 16384) floorBlock452 (by decide) (by decide) (by decide) c453
  have floorBlock454 : Valid 7438342 (504379,7438339,2,475,-303) :=
    advanceBlock (width := 16384) floorBlock453 (by decide) (by decide) (by decide) c454
  have floorBlock455 : Valid 7454726 (505432,7454701,50,510,-303) :=
    advanceBlock (width := 16384) floorBlock454 (by decide) (by decide) (by decide) c455
  have floorBlock456 : Valid 7471110 (506438,7471099,18,506,-303) :=
    advanceBlock (width := 16384) floorBlock455 (by decide) (by decide) (by decide) c456
  have floorBlock457 : Valid 7487494 (507492,7487453,4,497,-303) :=
    advanceBlock (width := 16384) floorBlock456 (by decide) (by decide) (by decide) c457
  have floorBlock458 : Valid 7503878 (508496,7503877,8,511,-303) :=
    advanceBlock (width := 16384) floorBlock457 (by decide) (by decide) (by decide) c458
  have floorBlock459 : Valid 7520262 (509526,7520221,12,497,-303) :=
    advanceBlock (width := 16384) floorBlock458 (by decide) (by decide) (by decide) c459
  have floorBlock460 : Valid 7536646 (510552,7536637,48,519,-303) :=
    advanceBlock (width := 16384) floorBlock459 (by decide) (by decide) (by decide) c460
  have floorBlock461 : Valid 7553030 (511619,7553027,10,533,-303) :=
    advanceBlock (width := 16384) floorBlock460 (by decide) (by decide) (by decide) c461
  have floorBlock462 : Valid 7569414 (512631,7569409,20,526,-303) :=
    advanceBlock (width := 16384) floorBlock461 (by decide) (by decide) (by decide) c462
  have floorBlock463 : Valid 7585798 (513644,7585789,18,541,-303) :=
    advanceBlock (width := 16384) floorBlock462 (by decide) (by decide) (by decide) c463
  have floorBlock464 : Valid 7602182 (514704,7602151,8,548,-303) :=
    advanceBlock (width := 16384) floorBlock463 (by decide) (by decide) (by decide) c464
  have floorBlock465 : Valid 7618566 (515748,7618549,2,509,-303) :=
    advanceBlock (width := 16384) floorBlock464 (by decide) (by decide) (by decide) c465
  have floorBlock466 : Valid 7634950 (516786,7634933,4,518,-303) :=
    advanceBlock (width := 16384) floorBlock465 (by decide) (by decide) (by decide) c466
  have floorBlock467 : Valid 7651334 (517817,7651289,12,520,-303) :=
    advanceBlock (width := 16384) floorBlock466 (by decide) (by decide) (by decide) c467
  have floorBlock468 : Valid 7667718 (518854,7667713,2,545,-303) :=
    advanceBlock (width := 16384) floorBlock467 (by decide) (by decide) (by decide) c468
  have floorBlock469 : Valid 7684102 (519883,7684091,4,575,-303) :=
    advanceBlock (width := 16384) floorBlock468 (by decide) (by decide) (by decide) c469
  have floorBlock470 : Valid 7700486 (520938,7700479,8,589,-303) :=
    advanceBlock (width := 16384) floorBlock469 (by decide) (by decide) (by decide) c470
  have floorBlock471 : Valid 7716870 (521963,7716847,14,589,-303) :=
    advanceBlock (width := 16384) floorBlock470 (by decide) (by decide) (by decide) c471
  have floorBlock472 : Valid 7733254 (522988,7733251,18,572,-303) :=
    advanceBlock (width := 16384) floorBlock471 (by decide) (by decide) (by decide) c472
  have floorBlock473 : Valid 7749638 (524006,7749611,18,584,-303) :=
    advanceBlock (width := 16384) floorBlock472 (by decide) (by decide) (by decide) c473
  have floorBlock474 : Valid 7766022 (525034,7766021,12,569,-303) :=
    advanceBlock (width := 16384) floorBlock473 (by decide) (by decide) (by decide) c474
  have floorBlock475 : Valid 7782406 (526068,7782403,26,587,-303) :=
    advanceBlock (width := 16384) floorBlock474 (by decide) (by decide) (by decide) c475
  have floorBlock476 : Valid 7798790 (527071,7798783,30,596,-303) :=
    advanceBlock (width := 16384) floorBlock475 (by decide) (by decide) (by decide) c476
  have floorBlock477 : Valid 7815174 (528136,7815169,6,611,-303) :=
    advanceBlock (width := 16384) floorBlock476 (by decide) (by decide) (by decide) c477
  have floorBlock478 : Valid 7831558 (529147,7831517,6,637,-303) :=
    advanceBlock (width := 16384) floorBlock477 (by decide) (by decide) (by decide) c478
  have floorBlock479 : Valid 7847942 (530217,7847941,14,677,-303) :=
    advanceBlock (width := 16384) floorBlock478 (by decide) (by decide) (by decide) c479
  have floorBlock480 : Valid 7864326 (531251,7864301,10,696,-303) :=
    advanceBlock (width := 16384) floorBlock479 (by decide) (by decide) (by decide) c480
  exact floorBlock480

private theorem numericGroup12 :
    scan 7880710 16384 ((marks sieveRows 7864326) % 2^16384) 7864326 531251 7864301 10 696 (-303) = (532285,7880693,22,720,-303) ∧
    scan 7897094 16384 ((marks sieveRows 7880710) % 2^16384) 7880710 532285 7880693 22 720 (-303) = (533327,7897063,14,712,-303) ∧
    scan 7913478 16384 ((marks sieveRows 7897094) % 2^16384) 7897094 533327 7897063 14 712 (-303) = (534348,7913473,6,699,-303) ∧
    scan 7929862 16384 ((marks sieveRows 7913478) % 2^16384) 7913478 534348 7913473 6 699 (-303) = (535374,7929833,4,694,-303) ∧
    scan 7946246 16384 ((marks sieveRows 7929862) % 2^16384) 7929862 535374 7929833 4 694 (-303) = (536416,7946233,44,724,-303) ∧
    scan 7962630 16384 ((marks sieveRows 7946246) % 2^16384) 7946246 536416 7946233 44 724 (-303) = (537430,7962607,14,721,-303) ∧
    scan 7979014 16384 ((marks sieveRows 7962630) % 2^16384) 7962630 537430 7962607 14 721 (-303) = (538473,7979009,28,704,-303) ∧
    scan 7995398 16384 ((marks sieveRows 7979014) % 2^16384) 7979014 538473 7979009 28 704 (-303) = (539493,7995397,6,688,-303) ∧
    scan 8011782 16384 ((marks sieveRows 7995398) % 2^16384) 7995398 539493 7995397 6 688 (-303) = (540516,8011781,18,687,-303) ∧
    scan 8028166 16384 ((marks sieveRows 8011782) % 2^16384) 8011782 540516 8011781 18 687 (-303) = (541541,8028151,30,670,-303) ∧
    scan 8044550 16384 ((marks sieveRows 8028166) % 2^16384) 8028166 541541 8028151 30 670 (-303) = (542557,8044529,22,650,-303) ∧
    scan 8060934 16384 ((marks sieveRows 8044550) % 2^16384) 8044550 542557 8044529 22 650 (-303) = (543604,8060891,10,661,-303) ∧
    scan 8077318 16384 ((marks sieveRows 8060934) % 2^16384) 8060934 543604 8060891 10 661 (-303) = (544629,8077271,12,672,-303) ∧
    scan 8093702 16384 ((marks sieveRows 8077318) % 2^16384) 8077318 544629 8077271 12 672 (-303) = (545637,8093699,10,667,-303) ∧
    scan 8110086 16384 ((marks sieveRows 8093702) % 2^16384) 8093702 545637 8093699 10 667 (-303) = (546645,8110043,10,670,-303) ∧
    scan 8126470 16384 ((marks sieveRows 8110086) % 2^16384) 8110086 546645 8110043 10 670 (-303) = (547711,8126453,4,666,-303) ∧
    scan 8142854 16384 ((marks sieveRows 8126470) % 2^16384) 8126470 547711 8126453 4 666 (-303) = (548711,8142853,14,700,-303) ∧
    scan 8159238 16384 ((marks sieveRows 8142854) % 2^16384) 8142854 548711 8142853 14 700 (-303) = (549752,8159233,14,694,-303) ∧
    scan 8175622 16384 ((marks sieveRows 8159238) % 2^16384) 8159238 549752 8159233 14 694 (-303) = (550772,8175619,42,670,-303) ∧
    scan 8192006 16384 ((marks sieveRows 8175622) % 2^16384) 8175622 550772 8175619 42 670 (-303) = (551814,8192003,12,698,-303) ∧
    scan 8208390 16384 ((marks sieveRows 8192006) % 2^16384) 8192006 551814 8192003 12 698 (-303) = (552857,8208383,6,715,-303) ∧
    scan 8224774 16384 ((marks sieveRows 8208390) % 2^16384) 8208390 552857 8208383 6 715 (-303) = (553882,8224763,12,739,-303) ∧
    scan 8241158 16384 ((marks sieveRows 8224774) % 2^16384) 8224774 553882 8224763 12 739 (-303) = (554924,8241143,4,730,-303) ∧
    scan 8257542 16384 ((marks sieveRows 8241158) % 2^16384) 8241158 554924 8241143 4 730 (-303) = (555941,8257537,6,716,-303) ∧
    scan 8273926 16384 ((marks sieveRows 8257542) % 2^16384) 8257542 555941 8257537 6 716 (-303) = (556957,8273921,22,704,-303) ∧
    scan 8290310 16384 ((marks sieveRows 8273926) % 2^16384) 8273926 556957 8273921 22 704 (-303) = (557991,8290309,12,715,-303) ∧
    scan 8306694 16384 ((marks sieveRows 8290310) % 2^16384) 8290310 557991 8290309 12 715 (-303) = (559034,8306687,6,724,-303) ∧
    scan 8323078 16384 ((marks sieveRows 8306694) % 2^16384) 8306694 559034 8306687 6 724 (-303) = (560058,8323069,26,725,-303) ∧
    scan 8339462 16384 ((marks sieveRows 8323078) % 2^16384) 8323078 560058 8323069 26 725 (-303) = (561069,8339453,4,733,-303) ∧
    scan 8355846 16384 ((marks sieveRows 8339462) % 2^16384) 8339462 561069 8339453 4 733 (-303) = (562128,8355827,10,723,-303) ∧
    scan 8372230 16384 ((marks sieveRows 8355846) % 2^16384) 8355846 562128 8355827 10 723 (-303) = (563125,8372227,8,726,-303) ∧
    scan 8388614 16384 ((marks sieveRows 8372230) % 2^16384) 8372230 563125 8372227 8 726 (-303) = (564162,8388593,6,744,-303) ∧
    scan 8404998 16384 ((marks sieveRows 8388614) % 2^16384) 8388614 564162 8388593 6 744 (-303) = (565184,8404997,4,745,-303) ∧
    scan 8421382 16384 ((marks sieveRows 8404998) % 2^16384) 8404998 565184 8404997 4 745 (-303) = (566213,8421251,10,725,-303) ∧
    scan 8437766 16384 ((marks sieveRows 8421382) % 2^16384) 8421382 566213 8421251 10 725 (-303) = (567227,8437733,6,736,-303) ∧
    scan 8454150 16384 ((marks sieveRows 8437766) % 2^16384) 8437766 567227 8437733 6 736 (-303) = (568233,8454143,4,772,-303) ∧
    scan 8470534 16384 ((marks sieveRows 8454150) % 2^16384) 8454150 568233 8454143 4 772 (-303) = (569251,8470531,24,773,-303) ∧
    scan 8486918 16384 ((marks sieveRows 8470534) % 2^16384) 8470534 569251 8470531 24 773 (-303) = (570304,8486917,14,766,-303) ∧
    scan 8503302 16384 ((marks sieveRows 8486918) % 2^16384) 8486918 570304 8486917 14 766 (-303) = (571333,8503289,6,750,-303) ∧
    scan 8519686 16384 ((marks sieveRows 8503302) % 2^16384) 8503302 571333 8503289 6 750 (-303) = (572365,8519681,34,774,-303) ∧ True := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

private theorem floorBlock520 : Valid 8519686 (572365,8519681,34,774,-303) := by
  rcases numericGroup12 with ⟨c481, c482, c483, c484, c485, c486, c487, c488, c489, c490, c491, c492, c493, c494, c495, c496, c497, c498, c499, c500, c501, c502, c503, c504, c505, c506, c507, c508, c509, c510, c511, c512, c513, c514, c515, c516, c517, c518, c519, c520, _⟩
  have floorBlock481 : Valid 7880710 (532285,7880693,22,720,-303) :=
    advanceBlock (width := 16384) floorBlock480 (by decide) (by decide) (by decide) c481
  have floorBlock482 : Valid 7897094 (533327,7897063,14,712,-303) :=
    advanceBlock (width := 16384) floorBlock481 (by decide) (by decide) (by decide) c482
  have floorBlock483 : Valid 7913478 (534348,7913473,6,699,-303) :=
    advanceBlock (width := 16384) floorBlock482 (by decide) (by decide) (by decide) c483
  have floorBlock484 : Valid 7929862 (535374,7929833,4,694,-303) :=
    advanceBlock (width := 16384) floorBlock483 (by decide) (by decide) (by decide) c484
  have floorBlock485 : Valid 7946246 (536416,7946233,44,724,-303) :=
    advanceBlock (width := 16384) floorBlock484 (by decide) (by decide) (by decide) c485
  have floorBlock486 : Valid 7962630 (537430,7962607,14,721,-303) :=
    advanceBlock (width := 16384) floorBlock485 (by decide) (by decide) (by decide) c486
  have floorBlock487 : Valid 7979014 (538473,7979009,28,704,-303) :=
    advanceBlock (width := 16384) floorBlock486 (by decide) (by decide) (by decide) c487
  have floorBlock488 : Valid 7995398 (539493,7995397,6,688,-303) :=
    advanceBlock (width := 16384) floorBlock487 (by decide) (by decide) (by decide) c488
  have floorBlock489 : Valid 8011782 (540516,8011781,18,687,-303) :=
    advanceBlock (width := 16384) floorBlock488 (by decide) (by decide) (by decide) c489
  have floorBlock490 : Valid 8028166 (541541,8028151,30,670,-303) :=
    advanceBlock (width := 16384) floorBlock489 (by decide) (by decide) (by decide) c490
  have floorBlock491 : Valid 8044550 (542557,8044529,22,650,-303) :=
    advanceBlock (width := 16384) floorBlock490 (by decide) (by decide) (by decide) c491
  have floorBlock492 : Valid 8060934 (543604,8060891,10,661,-303) :=
    advanceBlock (width := 16384) floorBlock491 (by decide) (by decide) (by decide) c492
  have floorBlock493 : Valid 8077318 (544629,8077271,12,672,-303) :=
    advanceBlock (width := 16384) floorBlock492 (by decide) (by decide) (by decide) c493
  have floorBlock494 : Valid 8093702 (545637,8093699,10,667,-303) :=
    advanceBlock (width := 16384) floorBlock493 (by decide) (by decide) (by decide) c494
  have floorBlock495 : Valid 8110086 (546645,8110043,10,670,-303) :=
    advanceBlock (width := 16384) floorBlock494 (by decide) (by decide) (by decide) c495
  have floorBlock496 : Valid 8126470 (547711,8126453,4,666,-303) :=
    advanceBlock (width := 16384) floorBlock495 (by decide) (by decide) (by decide) c496
  have floorBlock497 : Valid 8142854 (548711,8142853,14,700,-303) :=
    advanceBlock (width := 16384) floorBlock496 (by decide) (by decide) (by decide) c497
  have floorBlock498 : Valid 8159238 (549752,8159233,14,694,-303) :=
    advanceBlock (width := 16384) floorBlock497 (by decide) (by decide) (by decide) c498
  have floorBlock499 : Valid 8175622 (550772,8175619,42,670,-303) :=
    advanceBlock (width := 16384) floorBlock498 (by decide) (by decide) (by decide) c499
  have floorBlock500 : Valid 8192006 (551814,8192003,12,698,-303) :=
    advanceBlock (width := 16384) floorBlock499 (by decide) (by decide) (by decide) c500
  have floorBlock501 : Valid 8208390 (552857,8208383,6,715,-303) :=
    advanceBlock (width := 16384) floorBlock500 (by decide) (by decide) (by decide) c501
  have floorBlock502 : Valid 8224774 (553882,8224763,12,739,-303) :=
    advanceBlock (width := 16384) floorBlock501 (by decide) (by decide) (by decide) c502
  have floorBlock503 : Valid 8241158 (554924,8241143,4,730,-303) :=
    advanceBlock (width := 16384) floorBlock502 (by decide) (by decide) (by decide) c503
  have floorBlock504 : Valid 8257542 (555941,8257537,6,716,-303) :=
    advanceBlock (width := 16384) floorBlock503 (by decide) (by decide) (by decide) c504
  have floorBlock505 : Valid 8273926 (556957,8273921,22,704,-303) :=
    advanceBlock (width := 16384) floorBlock504 (by decide) (by decide) (by decide) c505
  have floorBlock506 : Valid 8290310 (557991,8290309,12,715,-303) :=
    advanceBlock (width := 16384) floorBlock505 (by decide) (by decide) (by decide) c506
  have floorBlock507 : Valid 8306694 (559034,8306687,6,724,-303) :=
    advanceBlock (width := 16384) floorBlock506 (by decide) (by decide) (by decide) c507
  have floorBlock508 : Valid 8323078 (560058,8323069,26,725,-303) :=
    advanceBlock (width := 16384) floorBlock507 (by decide) (by decide) (by decide) c508
  have floorBlock509 : Valid 8339462 (561069,8339453,4,733,-303) :=
    advanceBlock (width := 16384) floorBlock508 (by decide) (by decide) (by decide) c509
  have floorBlock510 : Valid 8355846 (562128,8355827,10,723,-303) :=
    advanceBlock (width := 16384) floorBlock509 (by decide) (by decide) (by decide) c510
  have floorBlock511 : Valid 8372230 (563125,8372227,8,726,-303) :=
    advanceBlock (width := 16384) floorBlock510 (by decide) (by decide) (by decide) c511
  have floorBlock512 : Valid 8388614 (564162,8388593,6,744,-303) :=
    advanceBlock (width := 16384) floorBlock511 (by decide) (by decide) (by decide) c512
  have floorBlock513 : Valid 8404998 (565184,8404997,4,745,-303) :=
    advanceBlock (width := 16384) floorBlock512 (by decide) (by decide) (by decide) c513
  have floorBlock514 : Valid 8421382 (566213,8421251,10,725,-303) :=
    advanceBlock (width := 16384) floorBlock513 (by decide) (by decide) (by decide) c514
  have floorBlock515 : Valid 8437766 (567227,8437733,6,736,-303) :=
    advanceBlock (width := 16384) floorBlock514 (by decide) (by decide) (by decide) c515
  have floorBlock516 : Valid 8454150 (568233,8454143,4,772,-303) :=
    advanceBlock (width := 16384) floorBlock515 (by decide) (by decide) (by decide) c516
  have floorBlock517 : Valid 8470534 (569251,8470531,24,773,-303) :=
    advanceBlock (width := 16384) floorBlock516 (by decide) (by decide) (by decide) c517
  have floorBlock518 : Valid 8486918 (570304,8486917,14,766,-303) :=
    advanceBlock (width := 16384) floorBlock517 (by decide) (by decide) (by decide) c518
  have floorBlock519 : Valid 8503302 (571333,8503289,6,750,-303) :=
    advanceBlock (width := 16384) floorBlock518 (by decide) (by decide) (by decide) c519
  have floorBlock520 : Valid 8519686 (572365,8519681,34,774,-303) :=
    advanceBlock (width := 16384) floorBlock519 (by decide) (by decide) (by decide) c520
  exact floorBlock520

private theorem numericGroup13 :
    scan 8536070 16384 ((marks sieveRows 8519686) % 2^16384) 8519686 572365 8519681 34 774 (-303) = (573414,8536069,26,790,-303) ∧
    scan 8552454 16384 ((marks sieveRows 8536070) % 2^16384) 8536070 573414 8536069 26 790 (-303) = (574441,8552443,6,787,-303) ∧
    scan 8568838 16384 ((marks sieveRows 8552454) % 2^16384) 8552454 574441 8552443 6 787 (-303) = (575459,8568823,36,792,-303) ∧
    scan 8585222 16384 ((marks sieveRows 8568838) % 2^16384) 8568838 575459 8568823 36 792 (-303) = (576519,8585209,18,827,-303) ∧
    scan 8601606 16384 ((marks sieveRows 8585222) % 2^16384) 8585222 576519 8585209 18 827 (-303) = (577540,8601587,6,847,-303) ∧
    scan 8617990 16384 ((marks sieveRows 8601606) % 2^16384) 8601606 577540 8601587 6 847 (-303) = (578579,8617949,6,870,-303) ∧
    scan 8634374 16384 ((marks sieveRows 8617990) % 2^16384) 8617990 578579 8617949 6 870 (-303) = (579591,8634371,12,845,-303) ∧
    scan 8650758 16384 ((marks sieveRows 8634374) % 2^16384) 8634374 579591 8634371 12 845 (-303) = (580619,8650753,26,814,-303) ∧
    scan 8667142 16384 ((marks sieveRows 8650758) % 2^16384) 8650758 580619 8650753 26 814 (-303) = (581656,8667137,16,812,-303) ∧
    scan 8683526 16384 ((marks sieveRows 8667142) % 2^16384) 8667142 581656 8667137 16 812 (-303) = (582667,8683523,6,801,-303) ∧
    scan 8699910 16384 ((marks sieveRows 8683526) % 2^16384) 8683526 582667 8683523 6 801 (-303) = (583705,8699893,14,812,-303) ∧
    scan 8716294 16384 ((marks sieveRows 8699910) % 2^16384) 8699910 583705 8699893 14 812 (-303) = (584751,8716289,6,819,-303) ∧
    scan 8732678 16384 ((marks sieveRows 8716294) % 2^16384) 8716294 584751 8716289 6 819 (-303) = (585791,8732677,24,803,-303) ∧
    scan 8749062 16384 ((marks sieveRows 8732678) % 2^16384) 8732678 585791 8732677 24 803 (-303) = (586798,8749049,30,775,-303) ∧
    scan 8765446 16384 ((marks sieveRows 8749062) % 2^16384) 8749062 586798 8749049 30 775 (-303) = (587844,8765437,8,745,-303) ∧
    scan 8781830 16384 ((marks sieveRows 8765446) % 2^16384) 8765446 587844 8765437 8 745 (-303) = (588866,8781797,4,739,-303) ∧
    scan 8798214 16384 ((marks sieveRows 8781830) % 2^16384) 8781830 588866 8781797 4 739 (-303) = (589895,8798201,28,766,-303) ∧
    scan 8814598 16384 ((marks sieveRows 8798214) % 2^16384) 8798214 589895 8798201 28 766 (-303) = (590909,8814593,16,773,-303) ∧
    scan 8830982 16384 ((marks sieveRows 8814598) % 2^16384) 8814598 590909 8814593 16 773 (-303) = (591932,8830961,4,779,-303) ∧
    scan 8847366 16384 ((marks sieveRows 8830982) % 2^16384) 8830982 591932 8830961 4 779 (-303) = (592936,8847359,6,780,-303) ∧
    scan 8863750 16384 ((marks sieveRows 8847366) % 2^16384) 8847366 592936 8847359 6 780 (-303) = (593957,8863703,6,756,-303) ∧
    scan 8880134 16384 ((marks sieveRows 8863750) % 2^16384) 8863750 593957 8863703 6 756 (-303) = (594979,8880107,6,748,-303) ∧
    scan 8896518 16384 ((marks sieveRows 8880134) % 2^16384) 8880134 594979 8880107 6 748 (-303) = (596001,8896507,20,771,-303) ∧
    scan 8912902 16384 ((marks sieveRows 8896518) % 2^16384) 8896518 596001 8896507 20 771 (-303) = (597015,8912887,24,766,-303) ∧
    scan 8929286 16384 ((marks sieveRows 8912902) % 2^16384) 8912902 597015 8912887 24 766 (-303) = (598070,8929253,22,728,-303) ∧
    scan 8945670 16384 ((marks sieveRows 8929286) % 2^16384) 8929286 598070 8929253 22 728 (-303) = (599086,8945669,6,734,-303) ∧
    scan 8962054 16384 ((marks sieveRows 8945670) % 2^16384) 8945670 599086 8945669 6 734 (-303) = (600099,8962039,12,726,-303) ∧
    scan 8978438 16384 ((marks sieveRows 8962054) % 2^16384) 8962054 600099 8962039 12 726 (-303) = (601107,8978381,4,701,-303) ∧
    scan 8994822 16384 ((marks sieveRows 8978438) % 2^16384) 8978438 601107 8978381 4 701 (-303) = (602154,8994781,2,673,-303) ∧
    scan 9011206 16384 ((marks sieveRows 8994822) % 2^16384) 8994822 602154 8994781 2 673 (-303) = (603142,9011201,18,665,-303) ∧
    scan 9027590 16384 ((marks sieveRows 9011206) % 2^16384) 9011206 603142 9011201 18 665 (-303) = (604155,9027587,28,665,-303) ∧
    scan 9043974 16384 ((marks sieveRows 9027590) % 2^16384) 9027590 604155 9027587 28 665 (-303) = (605169,9043967,4,658,-303) ∧
    scan 9060358 16384 ((marks sieveRows 9043974) % 2^16384) 9043974 605169 9043967 4 658 (-303) = (606181,9060349,26,659,-303) ∧
    scan 9076742 16384 ((marks sieveRows 9060358) % 2^16384) 9060358 606181 9060349 26 659 (-303) = (607197,9076733,10,654,-303) ∧
    scan 9093126 16384 ((marks sieveRows 9076742) % 2^16384) 9076742 607197 9076733 10 654 (-303) = (608243,9093121,12,651,-303) ∧
    scan 9109510 16384 ((marks sieveRows 9093126) % 2^16384) 9093126 608243 9093121 12 651 (-303) = (609267,9109483,14,652,-303) ∧
    scan 9125894 16384 ((marks sieveRows 9109510) % 2^16384) 9109510 609267 9109483 14 652 (-303) = (610262,9125891,4,645,-303) ∧
    scan 9142278 16384 ((marks sieveRows 9125894) % 2^16384) 9125894 610262 9125891 4 645 (-303) = (611305,9142229,22,648,-303) ∧
    scan 9158662 16384 ((marks sieveRows 9142278) % 2^16384) 9142278 611305 9142229 22 648 (-303) = (612311,9158651,52,680,-303) ∧
    scan 9175046 16384 ((marks sieveRows 9158662) % 2^16384) 9158662 612311 9158651 52 680 (-303) = (613333,9175037,24,687,-303) ∧ True := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

private theorem floorBlock560 : Valid 9175046 (613333,9175037,24,687,-303) := by
  rcases numericGroup13 with ⟨c521, c522, c523, c524, c525, c526, c527, c528, c529, c530, c531, c532, c533, c534, c535, c536, c537, c538, c539, c540, c541, c542, c543, c544, c545, c546, c547, c548, c549, c550, c551, c552, c553, c554, c555, c556, c557, c558, c559, c560, _⟩
  have floorBlock521 : Valid 8536070 (573414,8536069,26,790,-303) :=
    advanceBlock (width := 16384) floorBlock520 (by decide) (by decide) (by decide) c521
  have floorBlock522 : Valid 8552454 (574441,8552443,6,787,-303) :=
    advanceBlock (width := 16384) floorBlock521 (by decide) (by decide) (by decide) c522
  have floorBlock523 : Valid 8568838 (575459,8568823,36,792,-303) :=
    advanceBlock (width := 16384) floorBlock522 (by decide) (by decide) (by decide) c523
  have floorBlock524 : Valid 8585222 (576519,8585209,18,827,-303) :=
    advanceBlock (width := 16384) floorBlock523 (by decide) (by decide) (by decide) c524
  have floorBlock525 : Valid 8601606 (577540,8601587,6,847,-303) :=
    advanceBlock (width := 16384) floorBlock524 (by decide) (by decide) (by decide) c525
  have floorBlock526 : Valid 8617990 (578579,8617949,6,870,-303) :=
    advanceBlock (width := 16384) floorBlock525 (by decide) (by decide) (by decide) c526
  have floorBlock527 : Valid 8634374 (579591,8634371,12,845,-303) :=
    advanceBlock (width := 16384) floorBlock526 (by decide) (by decide) (by decide) c527
  have floorBlock528 : Valid 8650758 (580619,8650753,26,814,-303) :=
    advanceBlock (width := 16384) floorBlock527 (by decide) (by decide) (by decide) c528
  have floorBlock529 : Valid 8667142 (581656,8667137,16,812,-303) :=
    advanceBlock (width := 16384) floorBlock528 (by decide) (by decide) (by decide) c529
  have floorBlock530 : Valid 8683526 (582667,8683523,6,801,-303) :=
    advanceBlock (width := 16384) floorBlock529 (by decide) (by decide) (by decide) c530
  have floorBlock531 : Valid 8699910 (583705,8699893,14,812,-303) :=
    advanceBlock (width := 16384) floorBlock530 (by decide) (by decide) (by decide) c531
  have floorBlock532 : Valid 8716294 (584751,8716289,6,819,-303) :=
    advanceBlock (width := 16384) floorBlock531 (by decide) (by decide) (by decide) c532
  have floorBlock533 : Valid 8732678 (585791,8732677,24,803,-303) :=
    advanceBlock (width := 16384) floorBlock532 (by decide) (by decide) (by decide) c533
  have floorBlock534 : Valid 8749062 (586798,8749049,30,775,-303) :=
    advanceBlock (width := 16384) floorBlock533 (by decide) (by decide) (by decide) c534
  have floorBlock535 : Valid 8765446 (587844,8765437,8,745,-303) :=
    advanceBlock (width := 16384) floorBlock534 (by decide) (by decide) (by decide) c535
  have floorBlock536 : Valid 8781830 (588866,8781797,4,739,-303) :=
    advanceBlock (width := 16384) floorBlock535 (by decide) (by decide) (by decide) c536
  have floorBlock537 : Valid 8798214 (589895,8798201,28,766,-303) :=
    advanceBlock (width := 16384) floorBlock536 (by decide) (by decide) (by decide) c537
  have floorBlock538 : Valid 8814598 (590909,8814593,16,773,-303) :=
    advanceBlock (width := 16384) floorBlock537 (by decide) (by decide) (by decide) c538
  have floorBlock539 : Valid 8830982 (591932,8830961,4,779,-303) :=
    advanceBlock (width := 16384) floorBlock538 (by decide) (by decide) (by decide) c539
  have floorBlock540 : Valid 8847366 (592936,8847359,6,780,-303) :=
    advanceBlock (width := 16384) floorBlock539 (by decide) (by decide) (by decide) c540
  have floorBlock541 : Valid 8863750 (593957,8863703,6,756,-303) :=
    advanceBlock (width := 16384) floorBlock540 (by decide) (by decide) (by decide) c541
  have floorBlock542 : Valid 8880134 (594979,8880107,6,748,-303) :=
    advanceBlock (width := 16384) floorBlock541 (by decide) (by decide) (by decide) c542
  have floorBlock543 : Valid 8896518 (596001,8896507,20,771,-303) :=
    advanceBlock (width := 16384) floorBlock542 (by decide) (by decide) (by decide) c543
  have floorBlock544 : Valid 8912902 (597015,8912887,24,766,-303) :=
    advanceBlock (width := 16384) floorBlock543 (by decide) (by decide) (by decide) c544
  have floorBlock545 : Valid 8929286 (598070,8929253,22,728,-303) :=
    advanceBlock (width := 16384) floorBlock544 (by decide) (by decide) (by decide) c545
  have floorBlock546 : Valid 8945670 (599086,8945669,6,734,-303) :=
    advanceBlock (width := 16384) floorBlock545 (by decide) (by decide) (by decide) c546
  have floorBlock547 : Valid 8962054 (600099,8962039,12,726,-303) :=
    advanceBlock (width := 16384) floorBlock546 (by decide) (by decide) (by decide) c547
  have floorBlock548 : Valid 8978438 (601107,8978381,4,701,-303) :=
    advanceBlock (width := 16384) floorBlock547 (by decide) (by decide) (by decide) c548
  have floorBlock549 : Valid 8994822 (602154,8994781,2,673,-303) :=
    advanceBlock (width := 16384) floorBlock548 (by decide) (by decide) (by decide) c549
  have floorBlock550 : Valid 9011206 (603142,9011201,18,665,-303) :=
    advanceBlock (width := 16384) floorBlock549 (by decide) (by decide) (by decide) c550
  have floorBlock551 : Valid 9027590 (604155,9027587,28,665,-303) :=
    advanceBlock (width := 16384) floorBlock550 (by decide) (by decide) (by decide) c551
  have floorBlock552 : Valid 9043974 (605169,9043967,4,658,-303) :=
    advanceBlock (width := 16384) floorBlock551 (by decide) (by decide) (by decide) c552
  have floorBlock553 : Valid 9060358 (606181,9060349,26,659,-303) :=
    advanceBlock (width := 16384) floorBlock552 (by decide) (by decide) (by decide) c553
  have floorBlock554 : Valid 9076742 (607197,9076733,10,654,-303) :=
    advanceBlock (width := 16384) floorBlock553 (by decide) (by decide) (by decide) c554
  have floorBlock555 : Valid 9093126 (608243,9093121,12,651,-303) :=
    advanceBlock (width := 16384) floorBlock554 (by decide) (by decide) (by decide) c555
  have floorBlock556 : Valid 9109510 (609267,9109483,14,652,-303) :=
    advanceBlock (width := 16384) floorBlock555 (by decide) (by decide) (by decide) c556
  have floorBlock557 : Valid 9125894 (610262,9125891,4,645,-303) :=
    advanceBlock (width := 16384) floorBlock556 (by decide) (by decide) (by decide) c557
  have floorBlock558 : Valid 9142278 (611305,9142229,22,648,-303) :=
    advanceBlock (width := 16384) floorBlock557 (by decide) (by decide) (by decide) c558
  have floorBlock559 : Valid 9158662 (612311,9158651,52,680,-303) :=
    advanceBlock (width := 16384) floorBlock558 (by decide) (by decide) (by decide) c559
  have floorBlock560 : Valid 9175046 (613333,9175037,24,687,-303) :=
    advanceBlock (width := 16384) floorBlock559 (by decide) (by decide) (by decide) c560
  exact floorBlock560

private theorem numericGroup14 :
    scan 9191430 16384 ((marks sieveRows 9175046) % 2^16384) 9175046 613333 9175037 24 687 (-303) = (614373,9191423,6,655,-303) ∧
    scan 9207814 16384 ((marks sieveRows 9191430) % 2^16384) 9191430 614373 9191423 6 655 (-303) = (615392,9207787,14,655,-303) ∧
    scan 9224198 16384 ((marks sieveRows 9207814) % 2^16384) 9207814 615392 9207787 14 655 (-303) = (616438,9224197,6,646,-303) ∧
    scan 9240582 16384 ((marks sieveRows 9224198) % 2^16384) 9224198 616438 9224197 6 646 (-303) = (617463,9240523,14,609,-303) ∧
    scan 9256966 16384 ((marks sieveRows 9240582) % 2^16384) 9240582 617463 9240523 14 609 (-303) = (618492,9256963,6,618,-303) ∧
    scan 9273350 16384 ((marks sieveRows 9256966) % 2^16384) 9256966 618492 9256963 6 618 (-303) = (619510,9273323,6,606,-303) ∧
    scan 9289734 16384 ((marks sieveRows 9273350) % 2^16384) 9273350 619510 9273323 6 606 (-303) = (620525,9289733,70,630,-303) ∧
    scan 9306118 16384 ((marks sieveRows 9289734) % 2^16384) 9289734 620525 9289733 70 630 (-303) = (621558,9306097,18,630,-303) ∧
    scan 9322502 16384 ((marks sieveRows 9306118) % 2^16384) 9306118 621558 9306097 18 630 (-303) = (622560,9322501,8,620,-303) ∧
    scan 9338886 16384 ((marks sieveRows 9322502) % 2^16384) 9322502 622560 9322501 8 620 (-303) = (623600,9338881,18,651,-303) ∧
    scan 9355270 16384 ((marks sieveRows 9338886) % 2^16384) 9338886 623600 9338881 18 651 (-303) = (624624,9355267,18,661,-303) ∧
    scan 9371654 16384 ((marks sieveRows 9355270) % 2^16384) 9355270 624624 9355267 18 661 (-303) = (625656,9371651,22,644,-303) ∧
    scan 9388038 16384 ((marks sieveRows 9371654) % 2^16384) 9371654 625656 9371651 22 644 (-303) = (626658,9388031,24,665,-303) ∧
    scan 9404422 16384 ((marks sieveRows 9388038) % 2^16384) 9388038 626658 9388031 24 665 (-303) = (627669,9404399,6,713,-303) ∧
    scan 9420806 16384 ((marks sieveRows 9404422) % 2^16384) 9404422 627669 9404399 6 713 (-303) = (628687,9420793,36,735,-303) ∧
    scan 9437190 16384 ((marks sieveRows 9420806) % 2^16384) 9420806 628687 9420793 36 735 (-303) = (629686,9437189,10,726,-303) ∧
    scan 9453574 16384 ((marks sieveRows 9437190) % 2^16384) 9437190 629686 9437189 10 726 (-303) = (630704,9453569,10,736,-303) ∧
    scan 9469958 16384 ((marks sieveRows 9453574) % 2^16384) 9453574 630704 9453569 10 736 (-303) = (631719,9469939,2,714,-303) ∧
    scan 9486342 16384 ((marks sieveRows 9469958) % 2^16384) 9469958 631719 9469939 2 714 (-303) = (632731,9486331,14,726,-303) ∧
    scan 9502726 16384 ((marks sieveRows 9486342) % 2^16384) 9486342 632731 9486331 14 726 (-303) = (633755,9502723,2,721,-303) ∧
    scan 9519110 16384 ((marks sieveRows 9502726) % 2^16384) 9502726 633755 9502723 2 721 (-303) = (634771,9519109,36,726,-303) ∧
    scan 9535494 16384 ((marks sieveRows 9519110) % 2^16384) 9519110 634771 9519109 36 726 (-303) = (635803,9535469,18,748,-303) ∧
    scan 9551878 16384 ((marks sieveRows 9535494) % 2^16384) 9535494 635803 9535469 18 748 (-303) = (636803,9551837,4,726,-303) ∧
    scan 9568262 16384 ((marks sieveRows 9551878) % 2^16384) 9551878 636803 9551837 4 726 (-303) = (637820,9568259,40,741,-303) ∧
    scan 9584646 16384 ((marks sieveRows 9568262) % 2^16384) 9568262 637820 9568259 40 741 (-303) = (638885,9584639,6,715,-303) ∧
    scan 9601030 16384 ((marks sieveRows 9584646) % 2^16384) 9584646 638885 9584639 6 715 (-303) = (639915,9601027,14,692,-303) ∧
    scan 9617414 16384 ((marks sieveRows 9601030) % 2^16384) 9601030 639915 9601027 14 692 (-303) = (640926,9617371,2,681,-303) ∧
    scan 9633798 16384 ((marks sieveRows 9617414) % 2^16384) 9617414 640926 9617371 2 681 (-303) = (641939,9633797,10,702,-303) ∧
    scan 9650182 16384 ((marks sieveRows 9633798) % 2^16384) 9633798 641939 9633797 10 702 (-303) = (642972,9650171,4,695,-303) ∧
    scan 9666566 16384 ((marks sieveRows 9650182) % 2^16384) 9650182 642972 9650171 4 695 (-303) = (643991,9666563,12,695,-303) ∧
    scan 9682950 16384 ((marks sieveRows 9666566) % 2^16384) 9666566 643991 9666563 12 695 (-303) = (645019,9682919,18,693,-303) ∧
    scan 9699334 16384 ((marks sieveRows 9682950) % 2^16384) 9682950 645019 9682919 18 693 (-303) = (646005,9699331,8,712,-303) ∧
    scan 9715718 16384 ((marks sieveRows 9699334) % 2^16384) 9699334 646005 9699331 8 712 (-303) = (647024,9715709,12,708,-303) ∧
    scan 9732102 16384 ((marks sieveRows 9715718) % 2^16384) 9715718 647024 9715709 12 708 (-303) = (648052,9732097,6,720,-303) ∧
    scan 9748486 16384 ((marks sieveRows 9732102) % 2^16384) 9732102 648052 9732097 6 720 (-303) = (649083,9748469,12,735,-303) ∧
    scan 9764870 16384 ((marks sieveRows 9748486) % 2^16384) 9748486 649083 9748469 12 735 (-303) = (650081,9764863,14,738,-303) ∧
    scan 9781254 16384 ((marks sieveRows 9764870) % 2^16384) 9764870 650081 9764863 14 738 (-303) = (651087,9781249,12,738,-303) ∧
    scan 9797638 16384 ((marks sieveRows 9781254) % 2^16384) 9781254 651087 9781249 12 738 (-303) = (652113,9797603,52,735,-303) ∧
    scan 9814022 16384 ((marks sieveRows 9797638) % 2^16384) 9797638 652113 9797603 52 735 (-303) = (653128,9813997,26,723,-303) ∧
    scan 9830406 16384 ((marks sieveRows 9814022) % 2^16384) 9814022 653128 9813997 26 723 (-303) = (654169,9830393,16,729,-303) ∧ True := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

private theorem floorBlock600 : Valid 9830406 (654169,9830393,16,729,-303) := by
  rcases numericGroup14 with ⟨c561, c562, c563, c564, c565, c566, c567, c568, c569, c570, c571, c572, c573, c574, c575, c576, c577, c578, c579, c580, c581, c582, c583, c584, c585, c586, c587, c588, c589, c590, c591, c592, c593, c594, c595, c596, c597, c598, c599, c600, _⟩
  have floorBlock561 : Valid 9191430 (614373,9191423,6,655,-303) :=
    advanceBlock (width := 16384) floorBlock560 (by decide) (by decide) (by decide) c561
  have floorBlock562 : Valid 9207814 (615392,9207787,14,655,-303) :=
    advanceBlock (width := 16384) floorBlock561 (by decide) (by decide) (by decide) c562
  have floorBlock563 : Valid 9224198 (616438,9224197,6,646,-303) :=
    advanceBlock (width := 16384) floorBlock562 (by decide) (by decide) (by decide) c563
  have floorBlock564 : Valid 9240582 (617463,9240523,14,609,-303) :=
    advanceBlock (width := 16384) floorBlock563 (by decide) (by decide) (by decide) c564
  have floorBlock565 : Valid 9256966 (618492,9256963,6,618,-303) :=
    advanceBlock (width := 16384) floorBlock564 (by decide) (by decide) (by decide) c565
  have floorBlock566 : Valid 9273350 (619510,9273323,6,606,-303) :=
    advanceBlock (width := 16384) floorBlock565 (by decide) (by decide) (by decide) c566
  have floorBlock567 : Valid 9289734 (620525,9289733,70,630,-303) :=
    advanceBlock (width := 16384) floorBlock566 (by decide) (by decide) (by decide) c567
  have floorBlock568 : Valid 9306118 (621558,9306097,18,630,-303) :=
    advanceBlock (width := 16384) floorBlock567 (by decide) (by decide) (by decide) c568
  have floorBlock569 : Valid 9322502 (622560,9322501,8,620,-303) :=
    advanceBlock (width := 16384) floorBlock568 (by decide) (by decide) (by decide) c569
  have floorBlock570 : Valid 9338886 (623600,9338881,18,651,-303) :=
    advanceBlock (width := 16384) floorBlock569 (by decide) (by decide) (by decide) c570
  have floorBlock571 : Valid 9355270 (624624,9355267,18,661,-303) :=
    advanceBlock (width := 16384) floorBlock570 (by decide) (by decide) (by decide) c571
  have floorBlock572 : Valid 9371654 (625656,9371651,22,644,-303) :=
    advanceBlock (width := 16384) floorBlock571 (by decide) (by decide) (by decide) c572
  have floorBlock573 : Valid 9388038 (626658,9388031,24,665,-303) :=
    advanceBlock (width := 16384) floorBlock572 (by decide) (by decide) (by decide) c573
  have floorBlock574 : Valid 9404422 (627669,9404399,6,713,-303) :=
    advanceBlock (width := 16384) floorBlock573 (by decide) (by decide) (by decide) c574
  have floorBlock575 : Valid 9420806 (628687,9420793,36,735,-303) :=
    advanceBlock (width := 16384) floorBlock574 (by decide) (by decide) (by decide) c575
  have floorBlock576 : Valid 9437190 (629686,9437189,10,726,-303) :=
    advanceBlock (width := 16384) floorBlock575 (by decide) (by decide) (by decide) c576
  have floorBlock577 : Valid 9453574 (630704,9453569,10,736,-303) :=
    advanceBlock (width := 16384) floorBlock576 (by decide) (by decide) (by decide) c577
  have floorBlock578 : Valid 9469958 (631719,9469939,2,714,-303) :=
    advanceBlock (width := 16384) floorBlock577 (by decide) (by decide) (by decide) c578
  have floorBlock579 : Valid 9486342 (632731,9486331,14,726,-303) :=
    advanceBlock (width := 16384) floorBlock578 (by decide) (by decide) (by decide) c579
  have floorBlock580 : Valid 9502726 (633755,9502723,2,721,-303) :=
    advanceBlock (width := 16384) floorBlock579 (by decide) (by decide) (by decide) c580
  have floorBlock581 : Valid 9519110 (634771,9519109,36,726,-303) :=
    advanceBlock (width := 16384) floorBlock580 (by decide) (by decide) (by decide) c581
  have floorBlock582 : Valid 9535494 (635803,9535469,18,748,-303) :=
    advanceBlock (width := 16384) floorBlock581 (by decide) (by decide) (by decide) c582
  have floorBlock583 : Valid 9551878 (636803,9551837,4,726,-303) :=
    advanceBlock (width := 16384) floorBlock582 (by decide) (by decide) (by decide) c583
  have floorBlock584 : Valid 9568262 (637820,9568259,40,741,-303) :=
    advanceBlock (width := 16384) floorBlock583 (by decide) (by decide) (by decide) c584
  have floorBlock585 : Valid 9584646 (638885,9584639,6,715,-303) :=
    advanceBlock (width := 16384) floorBlock584 (by decide) (by decide) (by decide) c585
  have floorBlock586 : Valid 9601030 (639915,9601027,14,692,-303) :=
    advanceBlock (width := 16384) floorBlock585 (by decide) (by decide) (by decide) c586
  have floorBlock587 : Valid 9617414 (640926,9617371,2,681,-303) :=
    advanceBlock (width := 16384) floorBlock586 (by decide) (by decide) (by decide) c587
  have floorBlock588 : Valid 9633798 (641939,9633797,10,702,-303) :=
    advanceBlock (width := 16384) floorBlock587 (by decide) (by decide) (by decide) c588
  have floorBlock589 : Valid 9650182 (642972,9650171,4,695,-303) :=
    advanceBlock (width := 16384) floorBlock588 (by decide) (by decide) (by decide) c589
  have floorBlock590 : Valid 9666566 (643991,9666563,12,695,-303) :=
    advanceBlock (width := 16384) floorBlock589 (by decide) (by decide) (by decide) c590
  have floorBlock591 : Valid 9682950 (645019,9682919,18,693,-303) :=
    advanceBlock (width := 16384) floorBlock590 (by decide) (by decide) (by decide) c591
  have floorBlock592 : Valid 9699334 (646005,9699331,8,712,-303) :=
    advanceBlock (width := 16384) floorBlock591 (by decide) (by decide) (by decide) c592
  have floorBlock593 : Valid 9715718 (647024,9715709,12,708,-303) :=
    advanceBlock (width := 16384) floorBlock592 (by decide) (by decide) (by decide) c593
  have floorBlock594 : Valid 9732102 (648052,9732097,6,720,-303) :=
    advanceBlock (width := 16384) floorBlock593 (by decide) (by decide) (by decide) c594
  have floorBlock595 : Valid 9748486 (649083,9748469,12,735,-303) :=
    advanceBlock (width := 16384) floorBlock594 (by decide) (by decide) (by decide) c595
  have floorBlock596 : Valid 9764870 (650081,9764863,14,738,-303) :=
    advanceBlock (width := 16384) floorBlock595 (by decide) (by decide) (by decide) c596
  have floorBlock597 : Valid 9781254 (651087,9781249,12,738,-303) :=
    advanceBlock (width := 16384) floorBlock596 (by decide) (by decide) (by decide) c597
  have floorBlock598 : Valid 9797638 (652113,9797603,52,735,-303) :=
    advanceBlock (width := 16384) floorBlock597 (by decide) (by decide) (by decide) c598
  have floorBlock599 : Valid 9814022 (653128,9813997,26,723,-303) :=
    advanceBlock (width := 16384) floorBlock598 (by decide) (by decide) (by decide) c599
  have floorBlock600 : Valid 9830406 (654169,9830393,16,729,-303) :=
    advanceBlock (width := 16384) floorBlock599 (by decide) (by decide) (by decide) c600
  exact floorBlock600

private theorem numericGroup15 :
    scan 9846790 16384 ((marks sieveRows 9830406) % 2^16384) 9830406 654169 9830393 16 729 (-303) = (655159,9846779,36,749,-303) ∧
    scan 9863174 16384 ((marks sieveRows 9846790) % 2^16384) 9846790 655159 9846779 36 749 (-303) = (656180,9863171,22,763,-303) ∧
    scan 9879558 16384 ((marks sieveRows 9863174) % 2^16384) 9863174 656180 9863171 22 763 (-303) = (657175,9879557,36,753,-303) ∧
    scan 9895942 16384 ((marks sieveRows 9879558) % 2^16384) 9879558 657175 9879557 36 753 (-303) = (658197,9895939,50,749,-303) ∧
    scan 9912326 16384 ((marks sieveRows 9895942) % 2^16384) 9895942 658197 9895939 50 749 (-303) = (659196,9912313,2,763,-303) ∧
    scan 9928710 16384 ((marks sieveRows 9912326) % 2^16384) 9912326 659196 9912313 2 763 (-303) = (660195,9928693,14,763,-303) ∧
    scan 9945094 16384 ((marks sieveRows 9928710) % 2^16384) 9928710 660195 9928693 14 763 (-303) = (661226,9945077,6,749,-303) ∧
    scan 9961478 16384 ((marks sieveRows 9945094) % 2^16384) 9945094 661226 9945077 6 749 (-303) = (662225,9961463,4,745,-303) ∧
    scan 9977862 16384 ((marks sieveRows 9961478) % 2^16384) 9961478 662225 9961463 4 745 (-303) = (663238,9977839,20,742,-303) ∧
    scan 9994246 16384 ((marks sieveRows 9977862) % 2^16384) 9977862 663238 9977839 20 742 (-303) = (664227,9994223,4,736,-303) ∧
    scan 10010630 16384 ((marks sieveRows 9994246) % 2^16384) 9994246 664227 9994223 4 736 (-303) = (665236,10010629,36,757,-303) ∧
    scan 10027014 16384 ((marks sieveRows 10010630) % 2^16384) 10010630 665236 10010629 36 757 (-303) = (666269,10027009,30,723,-303) ∧
    scan 10043398 16384 ((marks sieveRows 10027014) % 2^16384) 10027014 666269 10027009 30 723 (-303) = (667291,10043351,4,686,-303) ∧
    scan 10059782 16384 ((marks sieveRows 10043398) % 2^16384) 10043398 667291 10043351 4 686 (-303) = (668322,10059761,4,705,-303) ∧
    scan 10076166 16384 ((marks sieveRows 10059782) % 2^16384) 10059782 668322 10059761 4 705 (-303) = (669331,10076161,2,698,-303) ∧
    scan 10092550 16384 ((marks sieveRows 10076166) % 2^16384) 10076166 669331 10076161 2 698 (-303) = (670352,10092547,8,686,-303) ∧
    scan 10108934 16384 ((marks sieveRows 10092550) % 2^16384) 10092550 670352 10092547 8 686 (-303) = (671367,10108933,6,682,-303) ∧
    scan 10125318 16384 ((marks sieveRows 10108934) % 2^16384) 10108934 671367 10108933 6 682 (-303) = (672389,10125317,10,682,-303) ∧
    scan 10141702 16384 ((marks sieveRows 10125318) % 2^16384) 10125318 672389 10125317 10 682 (-303) = (673401,10141667,36,665,-303) ∧
    scan 10158086 16384 ((marks sieveRows 10141702) % 2^16384) 10141702 673401 10141667 36 665 (-303) = (674424,10158079,2,669,-303) ∧
    scan 10174470 16384 ((marks sieveRows 10158086) % 2^16384) 10158086 674424 10158079 2 669 (-303) = (675423,10174457,4,660,-303) ∧
    scan 10190854 16384 ((marks sieveRows 10174470) % 2^16384) 10174470 675423 10174457 4 660 (-303) = (676426,10190827,8,664,-303) ∧
    scan 10207238 16384 ((marks sieveRows 10190854) % 2^16384) 10190854 676426 10190827 8 664 (-303) = (677425,10207229,28,648,-303) ∧
    scan 10223622 16384 ((marks sieveRows 10207238) % 2^16384) 10207238 677425 10207229 28 648 (-303) = (678427,10223621,4,681,-303) ∧
    scan 10240006 16384 ((marks sieveRows 10223622) % 2^16384) 10223622 678427 10223621 4 681 (-303) = (679460,10239989,16,680,-303) ∧
    scan 10256390 16384 ((marks sieveRows 10240006) % 2^16384) 10240006 679460 10239989 16 680 (-303) = (680469,10256369,16,701,-303) ∧
    scan 10272774 16384 ((marks sieveRows 10256390) % 2^16384) 10256390 680469 10256369 16 701 (-303) = (681497,10272767,4,690,-303) ∧
    scan 10289158 16384 ((marks sieveRows 10272774) % 2^16384) 10272774 681497 10272767 4 690 (-303) = (682512,10289141,12,724,-303) ∧
    scan 10305542 16384 ((marks sieveRows 10289158) % 2^16384) 10289158 682512 10289141 12 724 (-303) = (683511,10305539,18,716,-303) ∧
    scan 10321926 16384 ((marks sieveRows 10305542) % 2^16384) 10305542 683511 10305539 18 716 (-303) = (684517,10321919,18,709,-303) ∧
    scan 10338310 16384 ((marks sieveRows 10321926) % 2^16384) 10321926 684517 10321919 18 709 (-303) = (685552,10338287,18,708,-303) ∧
    scan 10354694 16384 ((marks sieveRows 10338310) % 2^16384) 10338310 685552 10338287 18 708 (-303) = (686546,10354667,10,694,-303) ∧
    scan 10371078 16384 ((marks sieveRows 10354694) % 2^16384) 10354694 686546 10354667 10 694 (-303) = (687583,10371077,18,680,-303) ∧
    scan 10387462 16384 ((marks sieveRows 10371078) % 2^16384) 10371078 687583 10371077 18 680 (-303) = (688587,10387427,30,688,-303) ∧
    scan 10403846 16384 ((marks sieveRows 10387462) % 2^16384) 10387462 688587 10387427 30 688 (-303) = (689631,10403839,8,698,-303) ∧
    scan 10420230 16384 ((marks sieveRows 10403846) % 2^16384) 10403846 689631 10403839 8 698 (-303) = (690645,10420217,34,716,-303) ∧
    scan 10436614 16384 ((marks sieveRows 10420230) % 2^16384) 10420230 690645 10420217 34 716 (-303) = (691663,10436609,6,700,-303) ∧
    scan 10452998 16384 ((marks sieveRows 10436614) % 2^16384) 10436614 691663 10436609 6 700 (-303) = (692668,10452997,24,729,-303) ∧
    scan 10469382 16384 ((marks sieveRows 10452998) % 2^16384) 10452998 692668 10452997 24 729 (-303) = (693706,10469363,42,733,-303) ∧
    scan 10485766 16384 ((marks sieveRows 10469382) % 2^16384) 10469382 693706 10469363 42 733 (-303) = (694715,10485751,20,725,-303) ∧ True := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

private theorem floorBlock640 : Valid 10485766 (694715,10485751,20,725,-303) := by
  rcases numericGroup15 with ⟨c601, c602, c603, c604, c605, c606, c607, c608, c609, c610, c611, c612, c613, c614, c615, c616, c617, c618, c619, c620, c621, c622, c623, c624, c625, c626, c627, c628, c629, c630, c631, c632, c633, c634, c635, c636, c637, c638, c639, c640, _⟩
  have floorBlock601 : Valid 9846790 (655159,9846779,36,749,-303) :=
    advanceBlock (width := 16384) floorBlock600 (by decide) (by decide) (by decide) c601
  have floorBlock602 : Valid 9863174 (656180,9863171,22,763,-303) :=
    advanceBlock (width := 16384) floorBlock601 (by decide) (by decide) (by decide) c602
  have floorBlock603 : Valid 9879558 (657175,9879557,36,753,-303) :=
    advanceBlock (width := 16384) floorBlock602 (by decide) (by decide) (by decide) c603
  have floorBlock604 : Valid 9895942 (658197,9895939,50,749,-303) :=
    advanceBlock (width := 16384) floorBlock603 (by decide) (by decide) (by decide) c604
  have floorBlock605 : Valid 9912326 (659196,9912313,2,763,-303) :=
    advanceBlock (width := 16384) floorBlock604 (by decide) (by decide) (by decide) c605
  have floorBlock606 : Valid 9928710 (660195,9928693,14,763,-303) :=
    advanceBlock (width := 16384) floorBlock605 (by decide) (by decide) (by decide) c606
  have floorBlock607 : Valid 9945094 (661226,9945077,6,749,-303) :=
    advanceBlock (width := 16384) floorBlock606 (by decide) (by decide) (by decide) c607
  have floorBlock608 : Valid 9961478 (662225,9961463,4,745,-303) :=
    advanceBlock (width := 16384) floorBlock607 (by decide) (by decide) (by decide) c608
  have floorBlock609 : Valid 9977862 (663238,9977839,20,742,-303) :=
    advanceBlock (width := 16384) floorBlock608 (by decide) (by decide) (by decide) c609
  have floorBlock610 : Valid 9994246 (664227,9994223,4,736,-303) :=
    advanceBlock (width := 16384) floorBlock609 (by decide) (by decide) (by decide) c610
  have floorBlock611 : Valid 10010630 (665236,10010629,36,757,-303) :=
    advanceBlock (width := 16384) floorBlock610 (by decide) (by decide) (by decide) c611
  have floorBlock612 : Valid 10027014 (666269,10027009,30,723,-303) :=
    advanceBlock (width := 16384) floorBlock611 (by decide) (by decide) (by decide) c612
  have floorBlock613 : Valid 10043398 (667291,10043351,4,686,-303) :=
    advanceBlock (width := 16384) floorBlock612 (by decide) (by decide) (by decide) c613
  have floorBlock614 : Valid 10059782 (668322,10059761,4,705,-303) :=
    advanceBlock (width := 16384) floorBlock613 (by decide) (by decide) (by decide) c614
  have floorBlock615 : Valid 10076166 (669331,10076161,2,698,-303) :=
    advanceBlock (width := 16384) floorBlock614 (by decide) (by decide) (by decide) c615
  have floorBlock616 : Valid 10092550 (670352,10092547,8,686,-303) :=
    advanceBlock (width := 16384) floorBlock615 (by decide) (by decide) (by decide) c616
  have floorBlock617 : Valid 10108934 (671367,10108933,6,682,-303) :=
    advanceBlock (width := 16384) floorBlock616 (by decide) (by decide) (by decide) c617
  have floorBlock618 : Valid 10125318 (672389,10125317,10,682,-303) :=
    advanceBlock (width := 16384) floorBlock617 (by decide) (by decide) (by decide) c618
  have floorBlock619 : Valid 10141702 (673401,10141667,36,665,-303) :=
    advanceBlock (width := 16384) floorBlock618 (by decide) (by decide) (by decide) c619
  have floorBlock620 : Valid 10158086 (674424,10158079,2,669,-303) :=
    advanceBlock (width := 16384) floorBlock619 (by decide) (by decide) (by decide) c620
  have floorBlock621 : Valid 10174470 (675423,10174457,4,660,-303) :=
    advanceBlock (width := 16384) floorBlock620 (by decide) (by decide) (by decide) c621
  have floorBlock622 : Valid 10190854 (676426,10190827,8,664,-303) :=
    advanceBlock (width := 16384) floorBlock621 (by decide) (by decide) (by decide) c622
  have floorBlock623 : Valid 10207238 (677425,10207229,28,648,-303) :=
    advanceBlock (width := 16384) floorBlock622 (by decide) (by decide) (by decide) c623
  have floorBlock624 : Valid 10223622 (678427,10223621,4,681,-303) :=
    advanceBlock (width := 16384) floorBlock623 (by decide) (by decide) (by decide) c624
  have floorBlock625 : Valid 10240006 (679460,10239989,16,680,-303) :=
    advanceBlock (width := 16384) floorBlock624 (by decide) (by decide) (by decide) c625
  have floorBlock626 : Valid 10256390 (680469,10256369,16,701,-303) :=
    advanceBlock (width := 16384) floorBlock625 (by decide) (by decide) (by decide) c626
  have floorBlock627 : Valid 10272774 (681497,10272767,4,690,-303) :=
    advanceBlock (width := 16384) floorBlock626 (by decide) (by decide) (by decide) c627
  have floorBlock628 : Valid 10289158 (682512,10289141,12,724,-303) :=
    advanceBlock (width := 16384) floorBlock627 (by decide) (by decide) (by decide) c628
  have floorBlock629 : Valid 10305542 (683511,10305539,18,716,-303) :=
    advanceBlock (width := 16384) floorBlock628 (by decide) (by decide) (by decide) c629
  have floorBlock630 : Valid 10321926 (684517,10321919,18,709,-303) :=
    advanceBlock (width := 16384) floorBlock629 (by decide) (by decide) (by decide) c630
  have floorBlock631 : Valid 10338310 (685552,10338287,18,708,-303) :=
    advanceBlock (width := 16384) floorBlock630 (by decide) (by decide) (by decide) c631
  have floorBlock632 : Valid 10354694 (686546,10354667,10,694,-303) :=
    advanceBlock (width := 16384) floorBlock631 (by decide) (by decide) (by decide) c632
  have floorBlock633 : Valid 10371078 (687583,10371077,18,680,-303) :=
    advanceBlock (width := 16384) floorBlock632 (by decide) (by decide) (by decide) c633
  have floorBlock634 : Valid 10387462 (688587,10387427,30,688,-303) :=
    advanceBlock (width := 16384) floorBlock633 (by decide) (by decide) (by decide) c634
  have floorBlock635 : Valid 10403846 (689631,10403839,8,698,-303) :=
    advanceBlock (width := 16384) floorBlock634 (by decide) (by decide) (by decide) c635
  have floorBlock636 : Valid 10420230 (690645,10420217,34,716,-303) :=
    advanceBlock (width := 16384) floorBlock635 (by decide) (by decide) (by decide) c636
  have floorBlock637 : Valid 10436614 (691663,10436609,6,700,-303) :=
    advanceBlock (width := 16384) floorBlock636 (by decide) (by decide) (by decide) c637
  have floorBlock638 : Valid 10452998 (692668,10452997,24,729,-303) :=
    advanceBlock (width := 16384) floorBlock637 (by decide) (by decide) (by decide) c638
  have floorBlock639 : Valid 10469382 (693706,10469363,42,733,-303) :=
    advanceBlock (width := 16384) floorBlock638 (by decide) (by decide) (by decide) c639
  have floorBlock640 : Valid 10485766 (694715,10485751,20,725,-303) :=
    advanceBlock (width := 16384) floorBlock639 (by decide) (by decide) (by decide) c640
  exact floorBlock640

private theorem numericGroup16 :
    scan 10502150 16384 ((marks sieveRows 10485766) % 2^16384) 10485766 694715 10485751 20 725 (-303) = (695741,10502143,12,757,-303) ∧
    scan 10518534 16384 ((marks sieveRows 10502150) % 2^16384) 10502150 695741 10502143 12 757 (-303) = (696755,10518527,4,764,-303) ∧
    scan 10534918 16384 ((marks sieveRows 10518534) % 2^16384) 10518534 696755 10518527 4 764 (-303) = (697748,10534913,10,782,-303) ∧
    scan 10551302 16384 ((marks sieveRows 10534918) % 2^16384) 10534918 697748 10534913 10 782 (-303) = (698782,10551301,38,780,-303) ∧
    scan 10567686 16384 ((marks sieveRows 10551302) % 2^16384) 10551302 698782 10551301 38 780 (-303) = (699809,10567679,6,769,-303) ∧
    scan 10584070 16384 ((marks sieveRows 10567686) % 2^16384) 10567686 699809 10567679 6 769 (-303) = (700801,10584061,32,774,-303) ∧
    scan 10600454 16384 ((marks sieveRows 10584070) % 2^16384) 10584070 700801 10584061 32 774 (-303) = (701814,10600439,28,758,-303) ∧
    scan 10616838 16384 ((marks sieveRows 10600454) % 2^16384) 10600454 701814 10600439 28 758 (-303) = (702825,10616831,40,763,-303) ∧
    scan 10633222 16384 ((marks sieveRows 10616838) % 2^16384) 10616838 702825 10616831 40 763 (-303) = (703836,10633219,26,750,-303) ∧
    scan 10649606 16384 ((marks sieveRows 10633222) % 2^16384) 10633222 703836 10633219 26 750 (-303) = (704868,10649593,12,764,-303) ∧
    scan 10665990 16384 ((marks sieveRows 10649606) % 2^16384) 10649606 704868 10649593 12 764 (-303) = (705867,10665983,4,760,-303) ∧
    scan 10682374 16384 ((marks sieveRows 10665990) % 2^16384) 10665990 705867 10665983 4 760 (-303) = (706918,10682339,22,745,-303) ∧
    scan 10698758 16384 ((marks sieveRows 10682374) % 2^16384) 10682374 706918 10682339 22 745 (-303) = (707937,10698757,26,748,-303) ∧
    scan 10715142 16384 ((marks sieveRows 10698758) % 2^16384) 10698758 707937 10698757 26 748 (-303) = (708965,10715141,4,746,-303) ∧
    scan 10731526 16384 ((marks sieveRows 10715142) % 2^16384) 10715142 708965 10715141 4 746 (-303) = (709966,10731509,10,748,-303) ∧
    scan 10747910 16384 ((marks sieveRows 10731526) % 2^16384) 10731526 709966 10731509 10 748 (-303) = (710975,10747903,14,734,-303) ∧
    scan 10764294 16384 ((marks sieveRows 10747910) % 2^16384) 10747910 710975 10747903 14 734 (-303) = (711975,10764293,82,713,-303) ∧
    scan 10780678 16384 ((marks sieveRows 10764294) % 2^16384) 10764294 711975 10764293 82 713 (-303) = (712974,10780673,12,716,-303) ∧
    scan 10797062 16384 ((marks sieveRows 10780678) % 2^16384) 10780678 712974 10780673 12 716 (-303) = (713970,10797053,10,714,-303) ∧
    scan 10813446 16384 ((marks sieveRows 10797062) % 2^16384) 10797062 713970 10797053 10 714 (-303) = (714997,10813423,20,693,-303) ∧
    scan 10829830 16384 ((marks sieveRows 10813446) % 2^16384) 10813446 714997 10813423 20 693 (-303) = (715980,10829801,30,696,-303) ∧
    scan 10846214 16384 ((marks sieveRows 10829830) % 2^16384) 10829830 715980 10829801 30 696 (-303) = (717018,10846193,34,706,-303) ∧
    scan 10862598 16384 ((marks sieveRows 10846214) % 2^16384) 10846214 717018 10846193 34 706 (-303) = (718038,10862597,6,729,-303) ∧
    scan 10878982 16384 ((marks sieveRows 10862598) % 2^16384) 10862598 718038 10862597 6 729 (-303) = (719035,10878979,18,722,-303) ∧
    scan 10895366 16384 ((marks sieveRows 10878982) % 2^16384) 10878982 719035 10878979 18 722 (-303) = (720039,10895363,4,702,-303) ∧
    scan 10911750 16384 ((marks sieveRows 10895366) % 2^16384) 10895366 720039 10895363 4 702 (-303) = (721069,10911731,34,703,-303) ∧
    scan 10928134 16384 ((marks sieveRows 10911750) % 2^16384) 10911750 721069 10911731 34 703 (-303) = (722087,10928131,30,708,-303) ∧
    scan 10944518 16384 ((marks sieveRows 10928134) % 2^16384) 10928134 722087 10928131 30 708 (-303) = (723103,10944511,2,700,-303) ∧
    scan 10960902 16384 ((marks sieveRows 10944518) % 2^16384) 10944518 723103 10944511 2 700 (-303) = (724116,10960889,18,672,-303) ∧
    scan 10977286 16384 ((marks sieveRows 10960902) % 2^16384) 10960902 724116 10960889 18 672 (-303) = (725123,10977259,8,700,-303) ∧
    scan 10993670 16384 ((marks sieveRows 10977286) % 2^16384) 10977286 725123 10977259 8 700 (-303) = (726127,10993669,32,695,-303) ∧
    scan 11010054 16384 ((marks sieveRows 10993670) % 2^16384) 10993670 726127 10993669 32 695 (-303) = (727127,11010037,8,666,-303) ∧
    scan 11026438 16384 ((marks sieveRows 11010054) % 2^16384) 11010054 727127 11010037 8 666 (-303) = (728125,11026423,26,657,-303) ∧
    scan 11042822 16384 ((marks sieveRows 11026438) % 2^16384) 11026438 728125 11026423 26 657 (-303) = (729130,11042813,6,689,-303) ∧
    scan 11059206 16384 ((marks sieveRows 11042822) % 2^16384) 11042822 729130 11042813 6 689 (-303) = (730170,11059201,14,683,-303) ∧
    scan 11075590 16384 ((marks sieveRows 11059206) % 2^16384) 11059206 730170 11059201 14 683 (-303) = (731185,11075573,6,694,-303) ∧
    scan 11091974 16384 ((marks sieveRows 11075590) % 2^16384) 11075590 731185 11075573 6 694 (-303) = (732204,11091959,12,675,-303) ∧
    scan 11108358 16384 ((marks sieveRows 11091974) % 2^16384) 11091974 732204 11091959 12 675 (-303) = (733216,11108347,6,677,-303) ∧
    scan 11124742 16384 ((marks sieveRows 11108358) % 2^16384) 11108358 733216 11108347 6 677 (-303) = (734213,11124731,4,725,-303) ∧
    scan 11141126 16384 ((marks sieveRows 11124742) % 2^16384) 11124742 734213 11124731 4 725 (-303) = (735202,11141113,2,747,-303) ∧ True := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

private theorem floorBlock680 : Valid 11141126 (735202,11141113,2,747,-303) := by
  rcases numericGroup16 with ⟨c641, c642, c643, c644, c645, c646, c647, c648, c649, c650, c651, c652, c653, c654, c655, c656, c657, c658, c659, c660, c661, c662, c663, c664, c665, c666, c667, c668, c669, c670, c671, c672, c673, c674, c675, c676, c677, c678, c679, c680, _⟩
  have floorBlock641 : Valid 10502150 (695741,10502143,12,757,-303) :=
    advanceBlock (width := 16384) floorBlock640 (by decide) (by decide) (by decide) c641
  have floorBlock642 : Valid 10518534 (696755,10518527,4,764,-303) :=
    advanceBlock (width := 16384) floorBlock641 (by decide) (by decide) (by decide) c642
  have floorBlock643 : Valid 10534918 (697748,10534913,10,782,-303) :=
    advanceBlock (width := 16384) floorBlock642 (by decide) (by decide) (by decide) c643
  have floorBlock644 : Valid 10551302 (698782,10551301,38,780,-303) :=
    advanceBlock (width := 16384) floorBlock643 (by decide) (by decide) (by decide) c644
  have floorBlock645 : Valid 10567686 (699809,10567679,6,769,-303) :=
    advanceBlock (width := 16384) floorBlock644 (by decide) (by decide) (by decide) c645
  have floorBlock646 : Valid 10584070 (700801,10584061,32,774,-303) :=
    advanceBlock (width := 16384) floorBlock645 (by decide) (by decide) (by decide) c646
  have floorBlock647 : Valid 10600454 (701814,10600439,28,758,-303) :=
    advanceBlock (width := 16384) floorBlock646 (by decide) (by decide) (by decide) c647
  have floorBlock648 : Valid 10616838 (702825,10616831,40,763,-303) :=
    advanceBlock (width := 16384) floorBlock647 (by decide) (by decide) (by decide) c648
  have floorBlock649 : Valid 10633222 (703836,10633219,26,750,-303) :=
    advanceBlock (width := 16384) floorBlock648 (by decide) (by decide) (by decide) c649
  have floorBlock650 : Valid 10649606 (704868,10649593,12,764,-303) :=
    advanceBlock (width := 16384) floorBlock649 (by decide) (by decide) (by decide) c650
  have floorBlock651 : Valid 10665990 (705867,10665983,4,760,-303) :=
    advanceBlock (width := 16384) floorBlock650 (by decide) (by decide) (by decide) c651
  have floorBlock652 : Valid 10682374 (706918,10682339,22,745,-303) :=
    advanceBlock (width := 16384) floorBlock651 (by decide) (by decide) (by decide) c652
  have floorBlock653 : Valid 10698758 (707937,10698757,26,748,-303) :=
    advanceBlock (width := 16384) floorBlock652 (by decide) (by decide) (by decide) c653
  have floorBlock654 : Valid 10715142 (708965,10715141,4,746,-303) :=
    advanceBlock (width := 16384) floorBlock653 (by decide) (by decide) (by decide) c654
  have floorBlock655 : Valid 10731526 (709966,10731509,10,748,-303) :=
    advanceBlock (width := 16384) floorBlock654 (by decide) (by decide) (by decide) c655
  have floorBlock656 : Valid 10747910 (710975,10747903,14,734,-303) :=
    advanceBlock (width := 16384) floorBlock655 (by decide) (by decide) (by decide) c656
  have floorBlock657 : Valid 10764294 (711975,10764293,82,713,-303) :=
    advanceBlock (width := 16384) floorBlock656 (by decide) (by decide) (by decide) c657
  have floorBlock658 : Valid 10780678 (712974,10780673,12,716,-303) :=
    advanceBlock (width := 16384) floorBlock657 (by decide) (by decide) (by decide) c658
  have floorBlock659 : Valid 10797062 (713970,10797053,10,714,-303) :=
    advanceBlock (width := 16384) floorBlock658 (by decide) (by decide) (by decide) c659
  have floorBlock660 : Valid 10813446 (714997,10813423,20,693,-303) :=
    advanceBlock (width := 16384) floorBlock659 (by decide) (by decide) (by decide) c660
  have floorBlock661 : Valid 10829830 (715980,10829801,30,696,-303) :=
    advanceBlock (width := 16384) floorBlock660 (by decide) (by decide) (by decide) c661
  have floorBlock662 : Valid 10846214 (717018,10846193,34,706,-303) :=
    advanceBlock (width := 16384) floorBlock661 (by decide) (by decide) (by decide) c662
  have floorBlock663 : Valid 10862598 (718038,10862597,6,729,-303) :=
    advanceBlock (width := 16384) floorBlock662 (by decide) (by decide) (by decide) c663
  have floorBlock664 : Valid 10878982 (719035,10878979,18,722,-303) :=
    advanceBlock (width := 16384) floorBlock663 (by decide) (by decide) (by decide) c664
  have floorBlock665 : Valid 10895366 (720039,10895363,4,702,-303) :=
    advanceBlock (width := 16384) floorBlock664 (by decide) (by decide) (by decide) c665
  have floorBlock666 : Valid 10911750 (721069,10911731,34,703,-303) :=
    advanceBlock (width := 16384) floorBlock665 (by decide) (by decide) (by decide) c666
  have floorBlock667 : Valid 10928134 (722087,10928131,30,708,-303) :=
    advanceBlock (width := 16384) floorBlock666 (by decide) (by decide) (by decide) c667
  have floorBlock668 : Valid 10944518 (723103,10944511,2,700,-303) :=
    advanceBlock (width := 16384) floorBlock667 (by decide) (by decide) (by decide) c668
  have floorBlock669 : Valid 10960902 (724116,10960889,18,672,-303) :=
    advanceBlock (width := 16384) floorBlock668 (by decide) (by decide) (by decide) c669
  have floorBlock670 : Valid 10977286 (725123,10977259,8,700,-303) :=
    advanceBlock (width := 16384) floorBlock669 (by decide) (by decide) (by decide) c670
  have floorBlock671 : Valid 10993670 (726127,10993669,32,695,-303) :=
    advanceBlock (width := 16384) floorBlock670 (by decide) (by decide) (by decide) c671
  have floorBlock672 : Valid 11010054 (727127,11010037,8,666,-303) :=
    advanceBlock (width := 16384) floorBlock671 (by decide) (by decide) (by decide) c672
  have floorBlock673 : Valid 11026438 (728125,11026423,26,657,-303) :=
    advanceBlock (width := 16384) floorBlock672 (by decide) (by decide) (by decide) c673
  have floorBlock674 : Valid 11042822 (729130,11042813,6,689,-303) :=
    advanceBlock (width := 16384) floorBlock673 (by decide) (by decide) (by decide) c674
  have floorBlock675 : Valid 11059206 (730170,11059201,14,683,-303) :=
    advanceBlock (width := 16384) floorBlock674 (by decide) (by decide) (by decide) c675
  have floorBlock676 : Valid 11075590 (731185,11075573,6,694,-303) :=
    advanceBlock (width := 16384) floorBlock675 (by decide) (by decide) (by decide) c676
  have floorBlock677 : Valid 11091974 (732204,11091959,12,675,-303) :=
    advanceBlock (width := 16384) floorBlock676 (by decide) (by decide) (by decide) c677
  have floorBlock678 : Valid 11108358 (733216,11108347,6,677,-303) :=
    advanceBlock (width := 16384) floorBlock677 (by decide) (by decide) (by decide) c678
  have floorBlock679 : Valid 11124742 (734213,11124731,4,725,-303) :=
    advanceBlock (width := 16384) floorBlock678 (by decide) (by decide) (by decide) c679
  have floorBlock680 : Valid 11141126 (735202,11141113,2,747,-303) :=
    advanceBlock (width := 16384) floorBlock679 (by decide) (by decide) (by decide) c680
  exact floorBlock680

private theorem numericGroup17 :
    scan 11157510 16384 ((marks sieveRows 11141126) % 2^16384) 11141126 735202 11141113 2 747 (-303) = (736234,11157499,6,736,-303) ∧
    scan 11173894 16384 ((marks sieveRows 11157510) % 2^16384) 11157510 736234 11157499 6 736 (-303) = (737254,11173873,14,726,-303) ∧
    scan 11190278 16384 ((marks sieveRows 11173894) % 2^16384) 11173894 737254 11173873 14 726 (-303) = (738274,11190269,18,733,-303) ∧
    scan 11206662 16384 ((marks sieveRows 11190278) % 2^16384) 11190278 738274 11190269 18 733 (-303) = (739283,11206649,22,734,-303) ∧
    scan 11223046 16384 ((marks sieveRows 11206662) % 2^16384) 11206662 739283 11206649 22 734 (-303) = (740276,11223031,24,746,-303) ∧
    scan 11239430 16384 ((marks sieveRows 11223046) % 2^16384) 11223046 740276 11223031 24 746 (-303) = (741276,11239429,2,722,-303) ∧
    scan 11255814 16384 ((marks sieveRows 11239430) % 2^16384) 11239430 741276 11239429 2 722 (-303) = (742309,11255813,22,718,-303) ∧
    scan 11272198 16384 ((marks sieveRows 11255814) % 2^16384) 11255814 742309 11255813 22 718 (-303) = (743287,11272193,12,748,-303) ∧
    scan 11288582 16384 ((marks sieveRows 11272198) % 2^16384) 11272198 743287 11272193 12 748 (-303) = (744299,11288579,12,752,-303) ∧
    scan 11304966 16384 ((marks sieveRows 11288582) % 2^16384) 11288582 744299 11288579 12 752 (-303) = (745299,11304961,2,742,-303) ∧
    scan 11321350 16384 ((marks sieveRows 11304966) % 2^16384) 11304966 745299 11304961 2 742 (-303) = (746316,11321347,18,756,-303) ∧
    scan 11337734 16384 ((marks sieveRows 11321350) % 2^16384) 11321350 746316 11321347 18 756 (-303) = (747322,11337727,26,780,-303) ∧
    scan 11354118 16384 ((marks sieveRows 11337734) % 2^16384) 11337734 747322 11337727 26 780 (-303) = (748328,11354099,18,772,-303) ∧
    scan 11370502 16384 ((marks sieveRows 11354118) % 2^16384) 11354118 748328 11354099 18 772 (-303) = (749316,11370497,48,792,-303) ∧
    scan 11386886 16384 ((marks sieveRows 11370502) % 2^16384) 11370502 749316 11370497 48 792 (-303) = (750331,11386883,6,759,-303) ∧
    scan 11403270 16384 ((marks sieveRows 11386886) % 2^16384) 11386886 750331 11386883 6 759 (-303) = (751332,11403247,26,757,-303) ∧
    scan 11419654 16384 ((marks sieveRows 11403270) % 2^16384) 11403270 751332 11403247 26 757 (-303) = (752342,11419651,18,766,-303) ∧
    scan 11436038 16384 ((marks sieveRows 11419654) % 2^16384) 11419654 752342 11419651 18 766 (-303) = (753326,11436023,10,760,-303) ∧
    scan 11452422 16384 ((marks sieveRows 11436038) % 2^16384) 11436038 753326 11436023 10 760 (-303) = (754334,11452403,16,772,-303) ∧
    scan 11468806 16384 ((marks sieveRows 11452422) % 2^16384) 11452422 754334 11452403 16 772 (-303) = (755375,11468801,4,769,-303) ∧
    scan 11485190 16384 ((marks sieveRows 11468806) % 2^16384) 11468806 755375 11468801 4 769 (-303) = (756374,11485157,6,772,-303) ∧
    scan 11501574 16384 ((marks sieveRows 11485190) % 2^16384) 11485190 756374 11485157 6 772 (-303) = (757391,11501569,12,780,-303) ∧
    scan 11517958 16384 ((marks sieveRows 11501574) % 2^16384) 11501574 757391 11501569 12 780 (-303) = (758371,11517953,4,785,-303) ∧
    scan 11534342 16384 ((marks sieveRows 11517958) % 2^16384) 11517958 758371 11517953 4 785 (-303) = (759400,11534329,20,798,-303) ∧
    scan 11550726 16384 ((marks sieveRows 11534342) % 2^16384) 11534342 759400 11534329 20 798 (-303) = (760434,11550719,6,795,-303) ∧
    scan 11567110 16384 ((marks sieveRows 11550726) % 2^16384) 11550726 760434 11550719 6 795 (-303) = (761444,11567099,22,797,-303) ∧
    scan 11583494 16384 ((marks sieveRows 11567110) % 2^16384) 11567110 761444 11567099 22 797 (-303) = (762447,11583493,30,794,-303) ∧
    scan 11599878 16384 ((marks sieveRows 11583494) % 2^16384) 11583494 762447 11583493 30 794 (-303) = (763448,11599873,6,787,-303) ∧
    scan 11616262 16384 ((marks sieveRows 11599878) % 2^16384) 11599878 763448 11599873 6 787 (-303) = (764502,11616251,4,797,-303) ∧
    scan 11632646 16384 ((marks sieveRows 11616262) % 2^16384) 11616262 764502 11616251 4 797 (-303) = (765517,11632637,4,770,-303) ∧
    scan 11649030 16384 ((marks sieveRows 11632646) % 2^16384) 11632646 765517 11632637 4 770 (-303) = (766490,11649023,10,783,-303) ∧
    scan 11665414 16384 ((marks sieveRows 11649030) % 2^16384) 11649030 766490 11649023 10 783 (-303) = (767513,11665403,12,765,-303) ∧
    scan 11681798 16384 ((marks sieveRows 11665414) % 2^16384) 11665414 767513 11665403 12 765 (-303) = (768488,11681779,2,775,-303) ∧
    scan 11698182 16384 ((marks sieveRows 11681798) % 2^16384) 11681798 768488 11681779 2 775 (-303) = (769516,11698171,54,785,-303) ∧
    scan 11714566 16384 ((marks sieveRows 11698182) % 2^16384) 11698182 769516 11698171 54 785 (-303) = (770518,11714539,8,788,-303) ∧
    scan 11730950 16384 ((marks sieveRows 11714566) % 2^16384) 11714566 770518 11714539 8 788 (-303) = (771517,11730949,18,775,-303) ∧
    scan 11747334 16384 ((marks sieveRows 11730950) % 2^16384) 11730950 771517 11730949 18 775 (-303) = (772529,11747317,20,787,-303) ∧
    scan 11763718 16384 ((marks sieveRows 11747334) % 2^16384) 11747334 772529 11747317 20 787 (-303) = (773527,11763707,16,791,-303) ∧
    scan 11780102 16384 ((marks sieveRows 11763718) % 2^16384) 11763718 773527 11763707 16 791 (-303) = (774522,11780101,20,763,-303) ∧
    scan 11796486 16384 ((marks sieveRows 11780102) % 2^16384) 11780102 774522 11780101 20 763 (-303) = (775548,11796469,2,765,-303) ∧ True := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

private theorem floorBlock720 : Valid 11796486 (775548,11796469,2,765,-303) := by
  rcases numericGroup17 with ⟨c681, c682, c683, c684, c685, c686, c687, c688, c689, c690, c691, c692, c693, c694, c695, c696, c697, c698, c699, c700, c701, c702, c703, c704, c705, c706, c707, c708, c709, c710, c711, c712, c713, c714, c715, c716, c717, c718, c719, c720, _⟩
  have floorBlock681 : Valid 11157510 (736234,11157499,6,736,-303) :=
    advanceBlock (width := 16384) floorBlock680 (by decide) (by decide) (by decide) c681
  have floorBlock682 : Valid 11173894 (737254,11173873,14,726,-303) :=
    advanceBlock (width := 16384) floorBlock681 (by decide) (by decide) (by decide) c682
  have floorBlock683 : Valid 11190278 (738274,11190269,18,733,-303) :=
    advanceBlock (width := 16384) floorBlock682 (by decide) (by decide) (by decide) c683
  have floorBlock684 : Valid 11206662 (739283,11206649,22,734,-303) :=
    advanceBlock (width := 16384) floorBlock683 (by decide) (by decide) (by decide) c684
  have floorBlock685 : Valid 11223046 (740276,11223031,24,746,-303) :=
    advanceBlock (width := 16384) floorBlock684 (by decide) (by decide) (by decide) c685
  have floorBlock686 : Valid 11239430 (741276,11239429,2,722,-303) :=
    advanceBlock (width := 16384) floorBlock685 (by decide) (by decide) (by decide) c686
  have floorBlock687 : Valid 11255814 (742309,11255813,22,718,-303) :=
    advanceBlock (width := 16384) floorBlock686 (by decide) (by decide) (by decide) c687
  have floorBlock688 : Valid 11272198 (743287,11272193,12,748,-303) :=
    advanceBlock (width := 16384) floorBlock687 (by decide) (by decide) (by decide) c688
  have floorBlock689 : Valid 11288582 (744299,11288579,12,752,-303) :=
    advanceBlock (width := 16384) floorBlock688 (by decide) (by decide) (by decide) c689
  have floorBlock690 : Valid 11304966 (745299,11304961,2,742,-303) :=
    advanceBlock (width := 16384) floorBlock689 (by decide) (by decide) (by decide) c690
  have floorBlock691 : Valid 11321350 (746316,11321347,18,756,-303) :=
    advanceBlock (width := 16384) floorBlock690 (by decide) (by decide) (by decide) c691
  have floorBlock692 : Valid 11337734 (747322,11337727,26,780,-303) :=
    advanceBlock (width := 16384) floorBlock691 (by decide) (by decide) (by decide) c692
  have floorBlock693 : Valid 11354118 (748328,11354099,18,772,-303) :=
    advanceBlock (width := 16384) floorBlock692 (by decide) (by decide) (by decide) c693
  have floorBlock694 : Valid 11370502 (749316,11370497,48,792,-303) :=
    advanceBlock (width := 16384) floorBlock693 (by decide) (by decide) (by decide) c694
  have floorBlock695 : Valid 11386886 (750331,11386883,6,759,-303) :=
    advanceBlock (width := 16384) floorBlock694 (by decide) (by decide) (by decide) c695
  have floorBlock696 : Valid 11403270 (751332,11403247,26,757,-303) :=
    advanceBlock (width := 16384) floorBlock695 (by decide) (by decide) (by decide) c696
  have floorBlock697 : Valid 11419654 (752342,11419651,18,766,-303) :=
    advanceBlock (width := 16384) floorBlock696 (by decide) (by decide) (by decide) c697
  have floorBlock698 : Valid 11436038 (753326,11436023,10,760,-303) :=
    advanceBlock (width := 16384) floorBlock697 (by decide) (by decide) (by decide) c698
  have floorBlock699 : Valid 11452422 (754334,11452403,16,772,-303) :=
    advanceBlock (width := 16384) floorBlock698 (by decide) (by decide) (by decide) c699
  have floorBlock700 : Valid 11468806 (755375,11468801,4,769,-303) :=
    advanceBlock (width := 16384) floorBlock699 (by decide) (by decide) (by decide) c700
  have floorBlock701 : Valid 11485190 (756374,11485157,6,772,-303) :=
    advanceBlock (width := 16384) floorBlock700 (by decide) (by decide) (by decide) c701
  have floorBlock702 : Valid 11501574 (757391,11501569,12,780,-303) :=
    advanceBlock (width := 16384) floorBlock701 (by decide) (by decide) (by decide) c702
  have floorBlock703 : Valid 11517958 (758371,11517953,4,785,-303) :=
    advanceBlock (width := 16384) floorBlock702 (by decide) (by decide) (by decide) c703
  have floorBlock704 : Valid 11534342 (759400,11534329,20,798,-303) :=
    advanceBlock (width := 16384) floorBlock703 (by decide) (by decide) (by decide) c704
  have floorBlock705 : Valid 11550726 (760434,11550719,6,795,-303) :=
    advanceBlock (width := 16384) floorBlock704 (by decide) (by decide) (by decide) c705
  have floorBlock706 : Valid 11567110 (761444,11567099,22,797,-303) :=
    advanceBlock (width := 16384) floorBlock705 (by decide) (by decide) (by decide) c706
  have floorBlock707 : Valid 11583494 (762447,11583493,30,794,-303) :=
    advanceBlock (width := 16384) floorBlock706 (by decide) (by decide) (by decide) c707
  have floorBlock708 : Valid 11599878 (763448,11599873,6,787,-303) :=
    advanceBlock (width := 16384) floorBlock707 (by decide) (by decide) (by decide) c708
  have floorBlock709 : Valid 11616262 (764502,11616251,4,797,-303) :=
    advanceBlock (width := 16384) floorBlock708 (by decide) (by decide) (by decide) c709
  have floorBlock710 : Valid 11632646 (765517,11632637,4,770,-303) :=
    advanceBlock (width := 16384) floorBlock709 (by decide) (by decide) (by decide) c710
  have floorBlock711 : Valid 11649030 (766490,11649023,10,783,-303) :=
    advanceBlock (width := 16384) floorBlock710 (by decide) (by decide) (by decide) c711
  have floorBlock712 : Valid 11665414 (767513,11665403,12,765,-303) :=
    advanceBlock (width := 16384) floorBlock711 (by decide) (by decide) (by decide) c712
  have floorBlock713 : Valid 11681798 (768488,11681779,2,775,-303) :=
    advanceBlock (width := 16384) floorBlock712 (by decide) (by decide) (by decide) c713
  have floorBlock714 : Valid 11698182 (769516,11698171,54,785,-303) :=
    advanceBlock (width := 16384) floorBlock713 (by decide) (by decide) (by decide) c714
  have floorBlock715 : Valid 11714566 (770518,11714539,8,788,-303) :=
    advanceBlock (width := 16384) floorBlock714 (by decide) (by decide) (by decide) c715
  have floorBlock716 : Valid 11730950 (771517,11730949,18,775,-303) :=
    advanceBlock (width := 16384) floorBlock715 (by decide) (by decide) (by decide) c716
  have floorBlock717 : Valid 11747334 (772529,11747317,20,787,-303) :=
    advanceBlock (width := 16384) floorBlock716 (by decide) (by decide) (by decide) c717
  have floorBlock718 : Valid 11763718 (773527,11763707,16,791,-303) :=
    advanceBlock (width := 16384) floorBlock717 (by decide) (by decide) (by decide) c718
  have floorBlock719 : Valid 11780102 (774522,11780101,20,763,-303) :=
    advanceBlock (width := 16384) floorBlock718 (by decide) (by decide) (by decide) c719
  have floorBlock720 : Valid 11796486 (775548,11796469,2,765,-303) :=
    advanceBlock (width := 16384) floorBlock719 (by decide) (by decide) (by decide) c720
  exact floorBlock720

private theorem numericGroup18 :
    scan 11812870 16384 ((marks sieveRows 11796486) % 2^16384) 11796486 775548 11796469 2 765 (-303) = (776558,11812849,30,776,-303) ∧
    scan 11829254 16384 ((marks sieveRows 11812870) % 2^16384) 11812870 776558 11812849 30 776 (-303) = (777578,11829253,26,792,-303) ∧
    scan 11845638 16384 ((marks sieveRows 11829254) % 2^16384) 11829254 777578 11829253 26 792 (-303) = (778538,11845619,10,805,-303) ∧
    scan 11862022 16384 ((marks sieveRows 11845638) % 2^16384) 11845638 778538 11845619 10 805 (-303) = (779562,11862013,6,808,-303) ∧
    scan 11878406 16384 ((marks sieveRows 11862022) % 2^16384) 11862022 779562 11862013 6 808 (-303) = (780581,11878403,16,808,-303) ∧
    scan 11894790 16384 ((marks sieveRows 11878406) % 2^16384) 11878406 780581 11878403 16 808 (-303) = (781574,11894767,8,803,-303) ∧
    scan 11911174 16384 ((marks sieveRows 11894790) % 2^16384) 11894790 781574 11894767 8 803 (-303) = (782591,11911127,6,828,-303) ∧
    scan 11927558 16384 ((marks sieveRows 11911174) % 2^16384) 11911174 782591 11911127 6 828 (-303) = (783617,11927551,18,812,-303) ∧
    scan 11943942 16384 ((marks sieveRows 11927558) % 2^16384) 11927558 783617 11927551 18 812 (-303) = (784612,11943941,12,818,-303) ∧
    scan 11960326 16384 ((marks sieveRows 11943942) % 2^16384) 11943942 784612 11943941 12 818 (-303) = (785646,11960309,12,802,-303) ∧
    scan 11976710 16384 ((marks sieveRows 11960326) % 2^16384) 11960326 785646 11960309 12 802 (-303) = (786639,11976703,6,796,-303) ∧
    scan 11993094 16384 ((marks sieveRows 11976710) % 2^16384) 11976710 786639 11976703 6 796 (-303) = (787642,11993083,6,822,-303) ∧
    scan 12009478 16384 ((marks sieveRows 11993094) % 2^16384) 11993094 787642 11993083 6 822 (-303) = (788621,12009469,26,764,-303) ∧
    scan 12025862 16384 ((marks sieveRows 12009478) % 2^16384) 12009478 788621 12009469 26 764 (-303) = (789634,12025823,10,760,-303) ∧
    scan 12042246 16384 ((marks sieveRows 12025862) % 2^16384) 12025862 789634 12025823 10 760 (-303) = (790634,12042241,44,723,-303) ∧
    scan 12058630 16384 ((marks sieveRows 12042246) % 2^16384) 12042246 790634 12042241 44 723 (-303) = (791651,12058621,12,713,-303) ∧
    scan 12075014 16384 ((marks sieveRows 12058630) % 2^16384) 12058630 791651 12058621 12 713 (-303) = (792660,12075001,12,691,-303) ∧
    scan 12091398 16384 ((marks sieveRows 12075014) % 2^16384) 12075014 792660 12075001 12 691 (-303) = (793649,12091381,2,713,-303) ∧
    scan 12107782 16384 ((marks sieveRows 12091398) % 2^16384) 12091398 793649 12091381 2 713 (-303) = (794639,12107759,10,741,-303) ∧
    scan 12124166 16384 ((marks sieveRows 12107782) % 2^16384) 12107782 794639 12107759 10 741 (-303) = (795652,12124163,6,761,-303) ∧
    scan 12140550 16384 ((marks sieveRows 12124166) % 2^16384) 12124166 795652 12124163 6 761 (-303) = (796654,12140549,6,733,-303) ∧
    scan 12156934 16384 ((marks sieveRows 12140550) % 2^16384) 12140550 796654 12140549 6 733 (-303) = (797671,12156899,52,726,-303) ∧
    scan 12173318 16384 ((marks sieveRows 12156934) % 2^16384) 12156934 797671 12156899 52 726 (-303) = (798663,12173303,4,721,-303) ∧
    scan 12189702 16384 ((marks sieveRows 12173318) % 2^16384) 12173318 798663 12173303 4 721 (-303) = (799657,12189677,30,744,-303) ∧
    scan 12206086 16384 ((marks sieveRows 12189702) % 2^16384) 12189702 799657 12189677 30 744 (-303) = (800645,12206081,24,747,-303) ∧
    scan 12222470 16384 ((marks sieveRows 12206086) % 2^16384) 12206086 800645 12206081 24 747 (-303) = (801663,12222461,28,726,-303) ∧
    scan 12238854 16384 ((marks sieveRows 12222470) % 2^16384) 12222470 801663 12222461 28 726 (-303) = (802684,12238843,44,720,-303) ∧
    scan 12255238 16384 ((marks sieveRows 12238854) % 2^16384) 12238854 802684 12238843 44 720 (-303) = (803670,12255227,48,711,-303) ∧
    scan 12271622 16384 ((marks sieveRows 12255238) % 2^16384) 12255238 803670 12255227 48 711 (-303) = (804683,12271621,8,721,-303) ∧
    scan 12288006 16384 ((marks sieveRows 12271622) % 2^16384) 12271622 804683 12271621 8 721 (-303) = (805679,12287999,6,726,-303) ∧
    scan 12304390 16384 ((marks sieveRows 12288006) % 2^16384) 12288006 805679 12287999 6 726 (-303) = (806701,12304373,10,735,-303) ∧
    scan 12320774 16384 ((marks sieveRows 12304390) % 2^16384) 12304390 806701 12304373 10 735 (-303) = (807738,12320773,20,706,-303) ∧
    scan 12337158 16384 ((marks sieveRows 12320774) % 2^16384) 12320774 807738 12320773 20 706 (-303) = (808715,12337133,24,723,-303) ∧
    scan 12353542 16384 ((marks sieveRows 12337158) % 2^16384) 12337158 808715 12337133 24 723 (-303) = (809704,12353533,12,707,-303) ∧
    scan 12369926 16384 ((marks sieveRows 12353542) % 2^16384) 12353542 809704 12353533 12 707 (-303) = (810772,12369919,32,686,-303) ∧
    scan 12386310 16384 ((marks sieveRows 12369926) % 2^16384) 12369926 810772 12369919 32 686 (-303) = (811761,12386299,6,666,-303) ∧
    scan 12402694 16384 ((marks sieveRows 12386310) % 2^16384) 12386310 811761 12386299 6 666 (-303) = (812762,12402679,12,674,-303) ∧
    scan 12419078 16384 ((marks sieveRows 12402694) % 2^16384) 12402694 812762 12402679 12 674 (-303) = (813782,12419063,42,711,-303) ∧
    scan 12435462 16384 ((marks sieveRows 12419078) % 2^16384) 12419078 813782 12419063 42 711 (-303) = (814785,12435431,10,679,-303) ∧
    scan 12451846 16384 ((marks sieveRows 12435462) % 2^16384) 12435462 814785 12435431 10 679 (-303) = (815781,12451843,2,680,-303) ∧ True := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

private theorem floorBlock760 : Valid 12451846 (815781,12451843,2,680,-303) := by
  rcases numericGroup18 with ⟨c721, c722, c723, c724, c725, c726, c727, c728, c729, c730, c731, c732, c733, c734, c735, c736, c737, c738, c739, c740, c741, c742, c743, c744, c745, c746, c747, c748, c749, c750, c751, c752, c753, c754, c755, c756, c757, c758, c759, c760, _⟩
  have floorBlock721 : Valid 11812870 (776558,11812849,30,776,-303) :=
    advanceBlock (width := 16384) floorBlock720 (by decide) (by decide) (by decide) c721
  have floorBlock722 : Valid 11829254 (777578,11829253,26,792,-303) :=
    advanceBlock (width := 16384) floorBlock721 (by decide) (by decide) (by decide) c722
  have floorBlock723 : Valid 11845638 (778538,11845619,10,805,-303) :=
    advanceBlock (width := 16384) floorBlock722 (by decide) (by decide) (by decide) c723
  have floorBlock724 : Valid 11862022 (779562,11862013,6,808,-303) :=
    advanceBlock (width := 16384) floorBlock723 (by decide) (by decide) (by decide) c724
  have floorBlock725 : Valid 11878406 (780581,11878403,16,808,-303) :=
    advanceBlock (width := 16384) floorBlock724 (by decide) (by decide) (by decide) c725
  have floorBlock726 : Valid 11894790 (781574,11894767,8,803,-303) :=
    advanceBlock (width := 16384) floorBlock725 (by decide) (by decide) (by decide) c726
  have floorBlock727 : Valid 11911174 (782591,11911127,6,828,-303) :=
    advanceBlock (width := 16384) floorBlock726 (by decide) (by decide) (by decide) c727
  have floorBlock728 : Valid 11927558 (783617,11927551,18,812,-303) :=
    advanceBlock (width := 16384) floorBlock727 (by decide) (by decide) (by decide) c728
  have floorBlock729 : Valid 11943942 (784612,11943941,12,818,-303) :=
    advanceBlock (width := 16384) floorBlock728 (by decide) (by decide) (by decide) c729
  have floorBlock730 : Valid 11960326 (785646,11960309,12,802,-303) :=
    advanceBlock (width := 16384) floorBlock729 (by decide) (by decide) (by decide) c730
  have floorBlock731 : Valid 11976710 (786639,11976703,6,796,-303) :=
    advanceBlock (width := 16384) floorBlock730 (by decide) (by decide) (by decide) c731
  have floorBlock732 : Valid 11993094 (787642,11993083,6,822,-303) :=
    advanceBlock (width := 16384) floorBlock731 (by decide) (by decide) (by decide) c732
  have floorBlock733 : Valid 12009478 (788621,12009469,26,764,-303) :=
    advanceBlock (width := 16384) floorBlock732 (by decide) (by decide) (by decide) c733
  have floorBlock734 : Valid 12025862 (789634,12025823,10,760,-303) :=
    advanceBlock (width := 16384) floorBlock733 (by decide) (by decide) (by decide) c734
  have floorBlock735 : Valid 12042246 (790634,12042241,44,723,-303) :=
    advanceBlock (width := 16384) floorBlock734 (by decide) (by decide) (by decide) c735
  have floorBlock736 : Valid 12058630 (791651,12058621,12,713,-303) :=
    advanceBlock (width := 16384) floorBlock735 (by decide) (by decide) (by decide) c736
  have floorBlock737 : Valid 12075014 (792660,12075001,12,691,-303) :=
    advanceBlock (width := 16384) floorBlock736 (by decide) (by decide) (by decide) c737
  have floorBlock738 : Valid 12091398 (793649,12091381,2,713,-303) :=
    advanceBlock (width := 16384) floorBlock737 (by decide) (by decide) (by decide) c738
  have floorBlock739 : Valid 12107782 (794639,12107759,10,741,-303) :=
    advanceBlock (width := 16384) floorBlock738 (by decide) (by decide) (by decide) c739
  have floorBlock740 : Valid 12124166 (795652,12124163,6,761,-303) :=
    advanceBlock (width := 16384) floorBlock739 (by decide) (by decide) (by decide) c740
  have floorBlock741 : Valid 12140550 (796654,12140549,6,733,-303) :=
    advanceBlock (width := 16384) floorBlock740 (by decide) (by decide) (by decide) c741
  have floorBlock742 : Valid 12156934 (797671,12156899,52,726,-303) :=
    advanceBlock (width := 16384) floorBlock741 (by decide) (by decide) (by decide) c742
  have floorBlock743 : Valid 12173318 (798663,12173303,4,721,-303) :=
    advanceBlock (width := 16384) floorBlock742 (by decide) (by decide) (by decide) c743
  have floorBlock744 : Valid 12189702 (799657,12189677,30,744,-303) :=
    advanceBlock (width := 16384) floorBlock743 (by decide) (by decide) (by decide) c744
  have floorBlock745 : Valid 12206086 (800645,12206081,24,747,-303) :=
    advanceBlock (width := 16384) floorBlock744 (by decide) (by decide) (by decide) c745
  have floorBlock746 : Valid 12222470 (801663,12222461,28,726,-303) :=
    advanceBlock (width := 16384) floorBlock745 (by decide) (by decide) (by decide) c746
  have floorBlock747 : Valid 12238854 (802684,12238843,44,720,-303) :=
    advanceBlock (width := 16384) floorBlock746 (by decide) (by decide) (by decide) c747
  have floorBlock748 : Valid 12255238 (803670,12255227,48,711,-303) :=
    advanceBlock (width := 16384) floorBlock747 (by decide) (by decide) (by decide) c748
  have floorBlock749 : Valid 12271622 (804683,12271621,8,721,-303) :=
    advanceBlock (width := 16384) floorBlock748 (by decide) (by decide) (by decide) c749
  have floorBlock750 : Valid 12288006 (805679,12287999,6,726,-303) :=
    advanceBlock (width := 16384) floorBlock749 (by decide) (by decide) (by decide) c750
  have floorBlock751 : Valid 12304390 (806701,12304373,10,735,-303) :=
    advanceBlock (width := 16384) floorBlock750 (by decide) (by decide) (by decide) c751
  have floorBlock752 : Valid 12320774 (807738,12320773,20,706,-303) :=
    advanceBlock (width := 16384) floorBlock751 (by decide) (by decide) (by decide) c752
  have floorBlock753 : Valid 12337158 (808715,12337133,24,723,-303) :=
    advanceBlock (width := 16384) floorBlock752 (by decide) (by decide) (by decide) c753
  have floorBlock754 : Valid 12353542 (809704,12353533,12,707,-303) :=
    advanceBlock (width := 16384) floorBlock753 (by decide) (by decide) (by decide) c754
  have floorBlock755 : Valid 12369926 (810772,12369919,32,686,-303) :=
    advanceBlock (width := 16384) floorBlock754 (by decide) (by decide) (by decide) c755
  have floorBlock756 : Valid 12386310 (811761,12386299,6,666,-303) :=
    advanceBlock (width := 16384) floorBlock755 (by decide) (by decide) (by decide) c756
  have floorBlock757 : Valid 12402694 (812762,12402679,12,674,-303) :=
    advanceBlock (width := 16384) floorBlock756 (by decide) (by decide) (by decide) c757
  have floorBlock758 : Valid 12419078 (813782,12419063,42,711,-303) :=
    advanceBlock (width := 16384) floorBlock757 (by decide) (by decide) (by decide) c758
  have floorBlock759 : Valid 12435462 (814785,12435431,10,679,-303) :=
    advanceBlock (width := 16384) floorBlock758 (by decide) (by decide) (by decide) c759
  have floorBlock760 : Valid 12451846 (815781,12451843,2,680,-303) :=
    advanceBlock (width := 16384) floorBlock759 (by decide) (by decide) (by decide) c760
  exact floorBlock760

private theorem numericGroup19 :
    scan 12468230 16384 ((marks sieveRows 12451846) % 2^16384) 12451846 815781 12451843 2 680 (-303) = (816778,12468229,2,643,-303) ∧
    scan 12484614 16384 ((marks sieveRows 12468230) % 2^16384) 12468230 816778 12468229 2 643 (-303) = (817804,12484609,6,636,-303) ∧
    scan 12500998 16384 ((marks sieveRows 12484614) % 2^16384) 12484614 817804 12484609 6 636 (-303) = (818755,12500989,12,631,-303) ∧
    scan 12517382 16384 ((marks sieveRows 12500998) % 2^16384) 12500998 818755 12500989 12 631 (-303) = (819767,12517339,20,661,-303) ∧
    scan 12533766 16384 ((marks sieveRows 12517382) % 2^16384) 12517382 819767 12517339 20 661 (-303) = (820782,12533753,16,689,-303) ∧
    scan 12550150 16384 ((marks sieveRows 12533766) % 2^16384) 12533766 820782 12533753 16 689 (-303) = (821758,12550147,24,703,-303) ∧
    scan 12566534 16384 ((marks sieveRows 12550150) % 2^16384) 12550150 821758 12550147 24 703 (-303) = (822737,12566509,36,685,-303) ∧
    scan 12582918 16384 ((marks sieveRows 12566534) % 2^16384) 12566534 822737 12566509 36 685 (-303) = (823749,12582917,24,685,-303) ∧
    scan 12599302 16384 ((marks sieveRows 12582918) % 2^16384) 12582918 823749 12582917 24 685 (-303) = (824752,12599297,66,677,-303) ∧
    scan 12615686 16384 ((marks sieveRows 12599302) % 2^16384) 12599302 824752 12599297 66 677 (-303) = (825768,12615653,30,689,-303) ∧
    scan 12632070 16384 ((marks sieveRows 12615686) % 2^16384) 12615686 825768 12615653 30 689 (-303) = (826787,12632057,6,689,-303) ∧
    scan 12648454 16384 ((marks sieveRows 12632070) % 2^16384) 12632070 826787 12632057 6 689 (-303) = (827785,12648451,12,682,-303) ∧
    scan 12664838 16384 ((marks sieveRows 12648454) % 2^16384) 12648454 827785 12648451 12 682 (-303) = (828769,12664829,22,695,-303) ∧
    scan 12681222 16384 ((marks sieveRows 12664838) % 2^16384) 12664838 828769 12664829 22 695 (-303) = (829785,12681217,8,693,-303) ∧
    scan 12697606 16384 ((marks sieveRows 12681222) % 2^16384) 12681222 829785 12681217 8 693 (-303) = (830773,12697579,36,699,-303) ∧
    scan 12713990 16384 ((marks sieveRows 12697606) % 2^16384) 12697606 830773 12697579 36 699 (-303) = (831786,12713989,30,686,-303) ∧
    scan 12730374 16384 ((marks sieveRows 12713990) % 2^16384) 12713990 831786 12713989 30 686 (-303) = (832798,12730363,14,697,-303) ∧
    scan 12746758 16384 ((marks sieveRows 12730374) % 2^16384) 12730374 832798 12730363 14 697 (-303) = (833831,12746737,26,646,-303) ∧
    scan 12763142 16384 ((marks sieveRows 12746758) % 2^16384) 12746758 833831 12746737 26 646 (-303) = (834839,12763133,10,636,-303) ∧
    scan 12779526 16384 ((marks sieveRows 12763142) % 2^16384) 12763142 834839 12763133 10 636 (-303) = (835854,12779483,34,616,-303) ∧
    scan 12795910 16384 ((marks sieveRows 12779526) % 2^16384) 12779526 835854 12779483 34 616 (-303) = (836832,12795907,30,597,-303) ∧
    scan 12812294 16384 ((marks sieveRows 12795910) % 2^16384) 12795910 836832 12795907 30 597 (-303) = (837842,12812291,48,575,-303) ∧
    scan 12828678 16384 ((marks sieveRows 12812294) % 2^16384) 12812294 837842 12812291 48 575 (-303) = (838844,12828661,12,581,-303) ∧
    scan 12845062 16384 ((marks sieveRows 12828678) % 2^16384) 12828678 838844 12828661 12 581 (-303) = (839844,12845033,46,592,-303) ∧
    scan 12861446 16384 ((marks sieveRows 12845062) % 2^16384) 12845062 839844 12845033 46 592 (-303) = (840866,12861427,6,614,-303) ∧
    scan 12877830 16384 ((marks sieveRows 12861446) % 2^16384) 12861446 840866 12861427 6 614 (-303) = (841863,12877807,50,624,-303) ∧
    scan 12894214 16384 ((marks sieveRows 12877830) % 2^16384) 12877830 841863 12877807 50 624 (-303) = (842860,12894197,10,628,-303) ∧
    scan 12910598 16384 ((marks sieveRows 12894214) % 2^16384) 12894214 842860 12894197 10 628 (-303) = (843827,12910591,14,634,-303) ∧
    scan 12926982 16384 ((marks sieveRows 12910598) % 2^16384) 12910598 843827 12910591 14 634 (-303) = (844809,12926981,24,646,-303) ∧
    scan 12943366 16384 ((marks sieveRows 12926982) % 2^16384) 12926982 844809 12926981 24 646 (-303) = (845799,12943327,30,671,-303) ∧
    scan 12959750 16384 ((marks sieveRows 12943366) % 2^16384) 12943366 845799 12943327 30 671 (-303) = (846797,12959677,8,672,-303) ∧
    scan 12976134 16384 ((marks sieveRows 12959750) % 2^16384) 12959750 846797 12959677 8 672 (-303) = (847798,12976121,12,686,-303) ∧
    scan 12992518 16384 ((marks sieveRows 12976134) % 2^16384) 12976134 847798 12976121 12 686 (-303) = (848776,12992501,12,670,-303) ∧
    scan 13008902 16384 ((marks sieveRows 12992518) % 2^16384) 12992518 848776 12992501 12 670 (-303) = (849801,13008883,2,667,-303) ∧
    scan 13025286 16384 ((marks sieveRows 13008902) % 2^16384) 13008902 849801 13008883 2 667 (-303) = (850803,13025267,36,700,-303) ∧
    scan 13041670 16384 ((marks sieveRows 13025286) % 2^16384) 13025286 850803 13025267 36 700 (-303) = (851787,13041661,14,684,-303) ∧
    scan 13058054 16384 ((marks sieveRows 13041670) % 2^16384) 13041670 851787 13041661 14 684 (-303) = (852776,13058029,18,688,-303) ∧
    scan 13074438 16384 ((marks sieveRows 13058054) % 2^16384) 13058054 852776 13058029 18 688 (-303) = (853752,13074433,6,671,-303) ∧
    scan 13090822 16384 ((marks sieveRows 13074438) % 2^16384) 13074438 853752 13074433 6 671 (-303) = (854734,13090793,22,676,-303) ∧
    scan 13107206 16384 ((marks sieveRows 13090822) % 2^16384) 13090822 854734 13090793 22 676 (-303) = (855731,13107197,6,648,-303) ∧ True := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

private theorem floorBlock800 : Valid 13107206 (855731,13107197,6,648,-303) := by
  rcases numericGroup19 with ⟨c761, c762, c763, c764, c765, c766, c767, c768, c769, c770, c771, c772, c773, c774, c775, c776, c777, c778, c779, c780, c781, c782, c783, c784, c785, c786, c787, c788, c789, c790, c791, c792, c793, c794, c795, c796, c797, c798, c799, c800, _⟩
  have floorBlock761 : Valid 12468230 (816778,12468229,2,643,-303) :=
    advanceBlock (width := 16384) floorBlock760 (by decide) (by decide) (by decide) c761
  have floorBlock762 : Valid 12484614 (817804,12484609,6,636,-303) :=
    advanceBlock (width := 16384) floorBlock761 (by decide) (by decide) (by decide) c762
  have floorBlock763 : Valid 12500998 (818755,12500989,12,631,-303) :=
    advanceBlock (width := 16384) floorBlock762 (by decide) (by decide) (by decide) c763
  have floorBlock764 : Valid 12517382 (819767,12517339,20,661,-303) :=
    advanceBlock (width := 16384) floorBlock763 (by decide) (by decide) (by decide) c764
  have floorBlock765 : Valid 12533766 (820782,12533753,16,689,-303) :=
    advanceBlock (width := 16384) floorBlock764 (by decide) (by decide) (by decide) c765
  have floorBlock766 : Valid 12550150 (821758,12550147,24,703,-303) :=
    advanceBlock (width := 16384) floorBlock765 (by decide) (by decide) (by decide) c766
  have floorBlock767 : Valid 12566534 (822737,12566509,36,685,-303) :=
    advanceBlock (width := 16384) floorBlock766 (by decide) (by decide) (by decide) c767
  have floorBlock768 : Valid 12582918 (823749,12582917,24,685,-303) :=
    advanceBlock (width := 16384) floorBlock767 (by decide) (by decide) (by decide) c768
  have floorBlock769 : Valid 12599302 (824752,12599297,66,677,-303) :=
    advanceBlock (width := 16384) floorBlock768 (by decide) (by decide) (by decide) c769
  have floorBlock770 : Valid 12615686 (825768,12615653,30,689,-303) :=
    advanceBlock (width := 16384) floorBlock769 (by decide) (by decide) (by decide) c770
  have floorBlock771 : Valid 12632070 (826787,12632057,6,689,-303) :=
    advanceBlock (width := 16384) floorBlock770 (by decide) (by decide) (by decide) c771
  have floorBlock772 : Valid 12648454 (827785,12648451,12,682,-303) :=
    advanceBlock (width := 16384) floorBlock771 (by decide) (by decide) (by decide) c772
  have floorBlock773 : Valid 12664838 (828769,12664829,22,695,-303) :=
    advanceBlock (width := 16384) floorBlock772 (by decide) (by decide) (by decide) c773
  have floorBlock774 : Valid 12681222 (829785,12681217,8,693,-303) :=
    advanceBlock (width := 16384) floorBlock773 (by decide) (by decide) (by decide) c774
  have floorBlock775 : Valid 12697606 (830773,12697579,36,699,-303) :=
    advanceBlock (width := 16384) floorBlock774 (by decide) (by decide) (by decide) c775
  have floorBlock776 : Valid 12713990 (831786,12713989,30,686,-303) :=
    advanceBlock (width := 16384) floorBlock775 (by decide) (by decide) (by decide) c776
  have floorBlock777 : Valid 12730374 (832798,12730363,14,697,-303) :=
    advanceBlock (width := 16384) floorBlock776 (by decide) (by decide) (by decide) c777
  have floorBlock778 : Valid 12746758 (833831,12746737,26,646,-303) :=
    advanceBlock (width := 16384) floorBlock777 (by decide) (by decide) (by decide) c778
  have floorBlock779 : Valid 12763142 (834839,12763133,10,636,-303) :=
    advanceBlock (width := 16384) floorBlock778 (by decide) (by decide) (by decide) c779
  have floorBlock780 : Valid 12779526 (835854,12779483,34,616,-303) :=
    advanceBlock (width := 16384) floorBlock779 (by decide) (by decide) (by decide) c780
  have floorBlock781 : Valid 12795910 (836832,12795907,30,597,-303) :=
    advanceBlock (width := 16384) floorBlock780 (by decide) (by decide) (by decide) c781
  have floorBlock782 : Valid 12812294 (837842,12812291,48,575,-303) :=
    advanceBlock (width := 16384) floorBlock781 (by decide) (by decide) (by decide) c782
  have floorBlock783 : Valid 12828678 (838844,12828661,12,581,-303) :=
    advanceBlock (width := 16384) floorBlock782 (by decide) (by decide) (by decide) c783
  have floorBlock784 : Valid 12845062 (839844,12845033,46,592,-303) :=
    advanceBlock (width := 16384) floorBlock783 (by decide) (by decide) (by decide) c784
  have floorBlock785 : Valid 12861446 (840866,12861427,6,614,-303) :=
    advanceBlock (width := 16384) floorBlock784 (by decide) (by decide) (by decide) c785
  have floorBlock786 : Valid 12877830 (841863,12877807,50,624,-303) :=
    advanceBlock (width := 16384) floorBlock785 (by decide) (by decide) (by decide) c786
  have floorBlock787 : Valid 12894214 (842860,12894197,10,628,-303) :=
    advanceBlock (width := 16384) floorBlock786 (by decide) (by decide) (by decide) c787
  have floorBlock788 : Valid 12910598 (843827,12910591,14,634,-303) :=
    advanceBlock (width := 16384) floorBlock787 (by decide) (by decide) (by decide) c788
  have floorBlock789 : Valid 12926982 (844809,12926981,24,646,-303) :=
    advanceBlock (width := 16384) floorBlock788 (by decide) (by decide) (by decide) c789
  have floorBlock790 : Valid 12943366 (845799,12943327,30,671,-303) :=
    advanceBlock (width := 16384) floorBlock789 (by decide) (by decide) (by decide) c790
  have floorBlock791 : Valid 12959750 (846797,12959677,8,672,-303) :=
    advanceBlock (width := 16384) floorBlock790 (by decide) (by decide) (by decide) c791
  have floorBlock792 : Valid 12976134 (847798,12976121,12,686,-303) :=
    advanceBlock (width := 16384) floorBlock791 (by decide) (by decide) (by decide) c792
  have floorBlock793 : Valid 12992518 (848776,12992501,12,670,-303) :=
    advanceBlock (width := 16384) floorBlock792 (by decide) (by decide) (by decide) c793
  have floorBlock794 : Valid 13008902 (849801,13008883,2,667,-303) :=
    advanceBlock (width := 16384) floorBlock793 (by decide) (by decide) (by decide) c794
  have floorBlock795 : Valid 13025286 (850803,13025267,36,700,-303) :=
    advanceBlock (width := 16384) floorBlock794 (by decide) (by decide) (by decide) c795
  have floorBlock796 : Valid 13041670 (851787,13041661,14,684,-303) :=
    advanceBlock (width := 16384) floorBlock795 (by decide) (by decide) (by decide) c796
  have floorBlock797 : Valid 13058054 (852776,13058029,18,688,-303) :=
    advanceBlock (width := 16384) floorBlock796 (by decide) (by decide) (by decide) c797
  have floorBlock798 : Valid 13074438 (853752,13074433,6,671,-303) :=
    advanceBlock (width := 16384) floorBlock797 (by decide) (by decide) (by decide) c798
  have floorBlock799 : Valid 13090822 (854734,13090793,22,676,-303) :=
    advanceBlock (width := 16384) floorBlock798 (by decide) (by decide) (by decide) c799
  have floorBlock800 : Valid 13107206 (855731,13107197,6,648,-303) :=
    advanceBlock (width := 16384) floorBlock799 (by decide) (by decide) (by decide) c800
  exact floorBlock800

private theorem numericGroup20 :
    scan 13123590 16384 ((marks sieveRows 13107206) % 2^16384) 13107206 855731 13107197 6 648 (-303) = (856716,13123589,12,630,-303) ∧
    scan 13139974 16384 ((marks sieveRows 13123590) % 2^16384) 13123590 856716 13123589 12 630 (-303) = (857729,13139947,6,621,-303) ∧
    scan 13156358 16384 ((marks sieveRows 13139974) % 2^16384) 13139974 857729 13139947 6 621 (-303) = (858720,13156357,20,607,-303) ∧
    scan 13172742 16384 ((marks sieveRows 13156358) % 2^16384) 13156358 858720 13156357 20 607 (-303) = (859708,13172729,12,628,-303) ∧
    scan 13189126 16384 ((marks sieveRows 13172742) % 2^16384) 13172742 859708 13172729 12 628 (-303) = (860729,13189091,4,627,-303) ∧
    scan 13205510 16384 ((marks sieveRows 13189126) % 2^16384) 13189126 860729 13189091 4 627 (-303) = (861740,13205509,32,648,-303) ∧
    scan 13221894 16384 ((marks sieveRows 13205510) % 2^16384) 13205510 861740 13205509 32 648 (-303) = (862737,13221881,4,653,-303) ∧
    scan 13238278 16384 ((marks sieveRows 13221894) % 2^16384) 13221894 862737 13221881 4 653 (-303) = (863735,13238273,10,600,-303) ∧
    scan 13254662 16384 ((marks sieveRows 13238278) % 2^16384) 13238278 863735 13238273 10 600 (-303) = (864738,13254649,8,610,-303) ∧
    scan 13271046 16384 ((marks sieveRows 13254662) % 2^16384) 13254662 864738 13254649 8 610 (-303) = (865711,13271039,10,631,-303) ∧
    scan 13287430 16384 ((marks sieveRows 13271046) % 2^16384) 13271046 865711 13271039 10 631 (-303) = (866727,13287397,8,632,-303) ∧
    scan 13303814 16384 ((marks sieveRows 13287430) % 2^16384) 13287430 866727 13287397 8 632 (-303) = (867718,13303811,12,636,-303) ∧
    scan 13320198 16384 ((marks sieveRows 13303814) % 2^16384) 13303814 867718 13303811 12 636 (-303) = (868735,13320191,22,599,-303) ∧
    scan 13336582 16384 ((marks sieveRows 13320198) % 2^16384) 13320198 868735 13320191 22 599 (-303) = (869725,13336577,6,610,-303) ∧
    scan 13352966 16384 ((marks sieveRows 13336582) % 2^16384) 13336582 869725 13336577 6 610 (-303) = (870711,13352959,30,610,-303) ∧
    scan 13369350 16384 ((marks sieveRows 13352966) % 2^16384) 13352966 870711 13352959 30 610 (-303) = (871734,13369333,44,602,-303) ∧
    scan 13385734 16384 ((marks sieveRows 13369350) % 2^16384) 13369350 871734 13369333 44 602 (-303) = (872717,13385731,32,599,-303) ∧
    scan 13402118 16384 ((marks sieveRows 13385734) % 2^16384) 13385734 872717 13385731 32 599 (-303) = (873727,13402099,36,592,-303) ∧
    scan 13418502 16384 ((marks sieveRows 13402118) % 2^16384) 13402118 873727 13402099 36 592 (-303) = (874707,13418501,22,602,-303) ∧
    scan 13434886 16384 ((marks sieveRows 13418502) % 2^16384) 13418502 874707 13418501 22 602 (-303) = (875702,13434853,2,618,-303) ∧
    scan 13451270 16384 ((marks sieveRows 13434886) % 2^16384) 13434886 875702 13434853 2 618 (-303) = (876691,13451257,20,624,-303) ∧
    scan 13467654 16384 ((marks sieveRows 13451270) % 2^16384) 13451270 876691 13451257 20 624 (-303) = (877667,13467653,6,625,-303) ∧
    scan 13484038 16384 ((marks sieveRows 13467654) % 2^16384) 13467654 877667 13467653 6 625 (-303) = (878664,13484017,6,617,-303) ∧
    scan 13500422 16384 ((marks sieveRows 13484038) % 2^16384) 13484038 878664 13484017 6 617 (-303) = (879662,13500419,46,652,-303) ∧
    scan 13516806 16384 ((marks sieveRows 13500422) % 2^16384) 13500422 879662 13500419 46 652 (-303) = (880641,13516787,28,662,-303) ∧
    scan 13533190 16384 ((marks sieveRows 13516806) % 2^16384) 13516806 880641 13516787 28 662 (-303) = (881638,13533161,10,667,-303) ∧
    scan 13549574 16384 ((marks sieveRows 13533190) % 2^16384) 13533190 881638 13533161 10 667 (-303) = (882624,13549559,18,641,-303) ∧
    scan 13565958 16384 ((marks sieveRows 13549574) % 2^16384) 13549574 882624 13549559 18 641 (-303) = (883619,13565953,56,611,-303) ∧
    scan 13582342 16384 ((marks sieveRows 13565958) % 2^16384) 13565958 883619 13565953 56 611 (-303) = (884621,13582297,6,617,-303) ∧
    scan 13598726 16384 ((marks sieveRows 13582342) % 2^16384) 13582342 884621 13582297 6 617 (-303) = (885625,13598719,26,574,-303) ∧
    scan 13615110 16384 ((marks sieveRows 13598726) % 2^16384) 13598726 885625 13598719 26 574 (-303) = (886658,13615109,10,582,-303) ∧
    scan 13631494 16384 ((marks sieveRows 13615110) % 2^16384) 13615110 886658 13615109 10 582 (-303) = (887643,13631491,2,583,-303) ∧
    scan 13647878 16384 ((marks sieveRows 13631494) % 2^16384) 13631494 887643 13631491 2 583 (-303) = (888639,13647869,6,581,-303) ∧
    scan 13664262 16384 ((marks sieveRows 13647878) % 2^16384) 13647878 888639 13647869 6 581 (-303) = (889642,13664257,6,587,-303) ∧
    scan 13680646 16384 ((marks sieveRows 13664262) % 2^16384) 13664262 889642 13664257 6 587 (-303) = (890670,13680643,6,592,-303) ∧
    scan 13697030 16384 ((marks sieveRows 13680646) % 2^16384) 13680646 890670 13680643 6 592 (-303) = (891662,13697023,20,591,-303) ∧
    scan 13713414 16384 ((marks sieveRows 13697030) % 2^16384) 13697030 891662 13697023 20 591 (-303) = (892650,13713397,6,596,-303) ∧
    scan 13729798 16384 ((marks sieveRows 13713414) % 2^16384) 13713414 892650 13713397 6 596 (-303) = (893651,13729783,24,608,-303) ∧
    scan 13746182 16384 ((marks sieveRows 13729798) % 2^16384) 13729798 893651 13729783 24 608 (-303) = (894633,13746181,2,632,-303) ∧
    scan 13762566 16384 ((marks sieveRows 13746182) % 2^16384) 13746182 894633 13746181 2 632 (-303) = (895637,13762549,2,633,-303) ∧ True := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

private theorem floorBlock840 : Valid 13762566 (895637,13762549,2,633,-303) := by
  rcases numericGroup20 with ⟨c801, c802, c803, c804, c805, c806, c807, c808, c809, c810, c811, c812, c813, c814, c815, c816, c817, c818, c819, c820, c821, c822, c823, c824, c825, c826, c827, c828, c829, c830, c831, c832, c833, c834, c835, c836, c837, c838, c839, c840, _⟩
  have floorBlock801 : Valid 13123590 (856716,13123589,12,630,-303) :=
    advanceBlock (width := 16384) floorBlock800 (by decide) (by decide) (by decide) c801
  have floorBlock802 : Valid 13139974 (857729,13139947,6,621,-303) :=
    advanceBlock (width := 16384) floorBlock801 (by decide) (by decide) (by decide) c802
  have floorBlock803 : Valid 13156358 (858720,13156357,20,607,-303) :=
    advanceBlock (width := 16384) floorBlock802 (by decide) (by decide) (by decide) c803
  have floorBlock804 : Valid 13172742 (859708,13172729,12,628,-303) :=
    advanceBlock (width := 16384) floorBlock803 (by decide) (by decide) (by decide) c804
  have floorBlock805 : Valid 13189126 (860729,13189091,4,627,-303) :=
    advanceBlock (width := 16384) floorBlock804 (by decide) (by decide) (by decide) c805
  have floorBlock806 : Valid 13205510 (861740,13205509,32,648,-303) :=
    advanceBlock (width := 16384) floorBlock805 (by decide) (by decide) (by decide) c806
  have floorBlock807 : Valid 13221894 (862737,13221881,4,653,-303) :=
    advanceBlock (width := 16384) floorBlock806 (by decide) (by decide) (by decide) c807
  have floorBlock808 : Valid 13238278 (863735,13238273,10,600,-303) :=
    advanceBlock (width := 16384) floorBlock807 (by decide) (by decide) (by decide) c808
  have floorBlock809 : Valid 13254662 (864738,13254649,8,610,-303) :=
    advanceBlock (width := 16384) floorBlock808 (by decide) (by decide) (by decide) c809
  have floorBlock810 : Valid 13271046 (865711,13271039,10,631,-303) :=
    advanceBlock (width := 16384) floorBlock809 (by decide) (by decide) (by decide) c810
  have floorBlock811 : Valid 13287430 (866727,13287397,8,632,-303) :=
    advanceBlock (width := 16384) floorBlock810 (by decide) (by decide) (by decide) c811
  have floorBlock812 : Valid 13303814 (867718,13303811,12,636,-303) :=
    advanceBlock (width := 16384) floorBlock811 (by decide) (by decide) (by decide) c812
  have floorBlock813 : Valid 13320198 (868735,13320191,22,599,-303) :=
    advanceBlock (width := 16384) floorBlock812 (by decide) (by decide) (by decide) c813
  have floorBlock814 : Valid 13336582 (869725,13336577,6,610,-303) :=
    advanceBlock (width := 16384) floorBlock813 (by decide) (by decide) (by decide) c814
  have floorBlock815 : Valid 13352966 (870711,13352959,30,610,-303) :=
    advanceBlock (width := 16384) floorBlock814 (by decide) (by decide) (by decide) c815
  have floorBlock816 : Valid 13369350 (871734,13369333,44,602,-303) :=
    advanceBlock (width := 16384) floorBlock815 (by decide) (by decide) (by decide) c816
  have floorBlock817 : Valid 13385734 (872717,13385731,32,599,-303) :=
    advanceBlock (width := 16384) floorBlock816 (by decide) (by decide) (by decide) c817
  have floorBlock818 : Valid 13402118 (873727,13402099,36,592,-303) :=
    advanceBlock (width := 16384) floorBlock817 (by decide) (by decide) (by decide) c818
  have floorBlock819 : Valid 13418502 (874707,13418501,22,602,-303) :=
    advanceBlock (width := 16384) floorBlock818 (by decide) (by decide) (by decide) c819
  have floorBlock820 : Valid 13434886 (875702,13434853,2,618,-303) :=
    advanceBlock (width := 16384) floorBlock819 (by decide) (by decide) (by decide) c820
  have floorBlock821 : Valid 13451270 (876691,13451257,20,624,-303) :=
    advanceBlock (width := 16384) floorBlock820 (by decide) (by decide) (by decide) c821
  have floorBlock822 : Valid 13467654 (877667,13467653,6,625,-303) :=
    advanceBlock (width := 16384) floorBlock821 (by decide) (by decide) (by decide) c822
  have floorBlock823 : Valid 13484038 (878664,13484017,6,617,-303) :=
    advanceBlock (width := 16384) floorBlock822 (by decide) (by decide) (by decide) c823
  have floorBlock824 : Valid 13500422 (879662,13500419,46,652,-303) :=
    advanceBlock (width := 16384) floorBlock823 (by decide) (by decide) (by decide) c824
  have floorBlock825 : Valid 13516806 (880641,13516787,28,662,-303) :=
    advanceBlock (width := 16384) floorBlock824 (by decide) (by decide) (by decide) c825
  have floorBlock826 : Valid 13533190 (881638,13533161,10,667,-303) :=
    advanceBlock (width := 16384) floorBlock825 (by decide) (by decide) (by decide) c826
  have floorBlock827 : Valid 13549574 (882624,13549559,18,641,-303) :=
    advanceBlock (width := 16384) floorBlock826 (by decide) (by decide) (by decide) c827
  have floorBlock828 : Valid 13565958 (883619,13565953,56,611,-303) :=
    advanceBlock (width := 16384) floorBlock827 (by decide) (by decide) (by decide) c828
  have floorBlock829 : Valid 13582342 (884621,13582297,6,617,-303) :=
    advanceBlock (width := 16384) floorBlock828 (by decide) (by decide) (by decide) c829
  have floorBlock830 : Valid 13598726 (885625,13598719,26,574,-303) :=
    advanceBlock (width := 16384) floorBlock829 (by decide) (by decide) (by decide) c830
  have floorBlock831 : Valid 13615110 (886658,13615109,10,582,-303) :=
    advanceBlock (width := 16384) floorBlock830 (by decide) (by decide) (by decide) c831
  have floorBlock832 : Valid 13631494 (887643,13631491,2,583,-303) :=
    advanceBlock (width := 16384) floorBlock831 (by decide) (by decide) (by decide) c832
  have floorBlock833 : Valid 13647878 (888639,13647869,6,581,-303) :=
    advanceBlock (width := 16384) floorBlock832 (by decide) (by decide) (by decide) c833
  have floorBlock834 : Valid 13664262 (889642,13664257,6,587,-303) :=
    advanceBlock (width := 16384) floorBlock833 (by decide) (by decide) (by decide) c834
  have floorBlock835 : Valid 13680646 (890670,13680643,6,592,-303) :=
    advanceBlock (width := 16384) floorBlock834 (by decide) (by decide) (by decide) c835
  have floorBlock836 : Valid 13697030 (891662,13697023,20,591,-303) :=
    advanceBlock (width := 16384) floorBlock835 (by decide) (by decide) (by decide) c836
  have floorBlock837 : Valid 13713414 (892650,13713397,6,596,-303) :=
    advanceBlock (width := 16384) floorBlock836 (by decide) (by decide) (by decide) c837
  have floorBlock838 : Valid 13729798 (893651,13729783,24,608,-303) :=
    advanceBlock (width := 16384) floorBlock837 (by decide) (by decide) (by decide) c838
  have floorBlock839 : Valid 13746182 (894633,13746181,2,632,-303) :=
    advanceBlock (width := 16384) floorBlock838 (by decide) (by decide) (by decide) c839
  have floorBlock840 : Valid 13762566 (895637,13762549,2,633,-303) :=
    advanceBlock (width := 16384) floorBlock839 (by decide) (by decide) (by decide) c840
  exact floorBlock840

private theorem numericGroup21 :
    scan 13778950 16384 ((marks sieveRows 13762566) % 2^16384) 13762566 895637 13762549 2 633 (-303) = (896614,13778929,2,601,-303) ∧
    scan 13795334 16384 ((marks sieveRows 13778950) % 2^16384) 13778950 896614 13778929 2 601 (-303) = (897664,13795307,16,629,-303) ∧
    scan 13811718 16384 ((marks sieveRows 13795334) % 2^16384) 13795334 897664 13795307 16 629 (-303) = (898651,13811713,26,641,-303) ∧
    scan 13828102 16384 ((marks sieveRows 13811718) % 2^16384) 13811718 898651 13811713 26 641 (-303) = (899637,13828093,2,640,-303) ∧
    scan 13844486 16384 ((marks sieveRows 13828102) % 2^16384) 13828102 899637 13828093 2 640 (-303) = (900645,13844471,22,651,-303) ∧
    scan 13860870 16384 ((marks sieveRows 13844486) % 2^16384) 13844486 900645 13844471 22 651 (-303) = (901651,13860859,2,645,-303) ∧
    scan 13877254 16384 ((marks sieveRows 13860870) % 2^16384) 13860870 901651 13860859 2 645 (-303) = (902655,13877251,2,639,-303) ∧
    scan 13893638 16384 ((marks sieveRows 13877254) % 2^16384) 13877254 902655 13877251 2 639 (-303) = (903648,13893637,24,649,-303) ∧
    scan 13910022 16384 ((marks sieveRows 13893638) % 2^16384) 13893638 903648 13893637 24 649 (-303) = (904678,13910003,4,646,-303) ∧
    scan 13926406 16384 ((marks sieveRows 13910022) % 2^16384) 13910022 904678 13910003 4 646 (-303) = (905678,13926403,12,646,-303) ∧
    scan 13942790 16384 ((marks sieveRows 13926406) % 2^16384) 13926406 905678 13926403 12 646 (-303) = (906668,13942783,14,666,-303) ∧
    scan 13959174 16384 ((marks sieveRows 13942790) % 2^16384) 13942790 906668 13942783 14 666 (-303) = (907633,13959163,12,645,-303) ∧
    scan 13975558 16384 ((marks sieveRows 13959174) % 2^16384) 13959174 907633 13959163 12 645 (-303) = (908608,13975541,4,636,-303) ∧
    scan 13991942 16384 ((marks sieveRows 13975558) % 2^16384) 13975558 908608 13975541 4 636 (-303) = (909581,13991933,22,650,-303) ∧
    scan 14008326 16384 ((marks sieveRows 13991942) % 2^16384) 13991942 909581 13991933 22 650 (-303) = (910567,14008307,34,658,-303) ∧
    scan 14024710 16384 ((marks sieveRows 14008326) % 2^16384) 14008326 910567 14008307 34 658 (-303) = (911572,14024707,36,635,-303) ∧
    scan 14041094 16384 ((marks sieveRows 14024710) % 2^16384) 14024710 911572 14024707 36 635 (-303) = (912578,14041087,6,610,-303) ∧
    scan 14057478 16384 ((marks sieveRows 14041094) % 2^16384) 14041094 912578 14041087 6 610 (-303) = (913537,14057467,26,571,-303) ∧
    scan 14073862 16384 ((marks sieveRows 14057478) % 2^16384) 14057478 913537 14057467 26 571 (-303) = (914550,14073853,6,576,-303) ∧
    scan 14090246 16384 ((marks sieveRows 14073862) % 2^16384) 14073862 914550 14073853 6 576 (-303) = (915555,14090239,6,589,-303) ∧
    scan 14106630 16384 ((marks sieveRows 14090246) % 2^16384) 14090246 915555 14090239 6 589 (-303) = (916543,14106619,8,554,-303) ∧
    scan 14123014 16384 ((marks sieveRows 14106630) % 2^16384) 14106630 916543 14106619 8 554 (-303) = (917563,14123009,6,554,-303) ∧
    scan 14139398 16384 ((marks sieveRows 14123014) % 2^16384) 14123014 917563 14123009 6 554 (-303) = (918562,14139397,36,536,-303) ∧
    scan 14155782 16384 ((marks sieveRows 14139398) % 2^16384) 14139398 918562 14139397 36 536 (-303) = (919552,14155777,14,533,-303) ∧
    scan 14172166 16384 ((marks sieveRows 14155782) % 2^16384) 14155782 919552 14155777 14 533 (-303) = (920541,14172161,30,534,-303) ∧
    scan 14188550 16384 ((marks sieveRows 14172166) % 2^16384) 14172166 920541 14172161 30 534 (-303) = (921520,14188549,20,524,-303) ∧
    scan 14204934 16384 ((marks sieveRows 14188550) % 2^16384) 14188550 921520 14188549 20 524 (-303) = (922480,14204923,6,514,-303) ∧
    scan 14221318 16384 ((marks sieveRows 14204934) % 2^16384) 14204934 922480 14204923 6 514 (-303) = (923485,14221309,12,535,-303) ∧
    scan 14237702 16384 ((marks sieveRows 14221318) % 2^16384) 14221318 923485 14221309 12 535 (-303) = (924489,14237681,4,533,-303) ∧
    scan 14254086 16384 ((marks sieveRows 14237702) % 2^16384) 14237702 924489 14237681 4 533 (-303) = (925476,14254073,114,529,-303) ∧
    scan 14270470 16384 ((marks sieveRows 14254086) % 2^16384) 14254086 925476 14254073 114 529 (-303) = (926478,14270467,6,541,-303) ∧
    scan 14286854 16384 ((marks sieveRows 14270470) % 2^16384) 14270470 926478 14270467 6 541 (-303) = (927495,14286809,10,529,-303) ∧
    scan 14303238 16384 ((marks sieveRows 14286854) % 2^16384) 14286854 927495 14286809 10 529 (-303) = (928481,14303221,8,553,-303) ∧
    scan 14319622 16384 ((marks sieveRows 14303238) % 2^16384) 14303238 928481 14303221 8 553 (-303) = (929499,14319601,18,532,-303) ∧
    scan 14336006 16384 ((marks sieveRows 14319622) % 2^16384) 14319622 929499 14319601 18 532 (-303) = (930476,14335963,2,533,-303) ∧
    scan 14352390 16384 ((marks sieveRows 14336006) % 2^16384) 14336006 930476 14335963 2 533 (-303) = (931494,14352389,22,538,-303) ∧
    scan 14368774 16384 ((marks sieveRows 14352390) % 2^16384) 14352390 931494 14352389 22 538 (-303) = (932504,14368763,16,555,-303) ∧
    scan 14385158 16384 ((marks sieveRows 14368774) % 2^16384) 14368774 932504 14368763 16 555 (-303) = (933519,14385139,18,569,-303) ∧
    scan 14401542 16384 ((marks sieveRows 14385158) % 2^16384) 14385158 933519 14385139 18 569 (-303) = (934528,14401529,6,568,-303) ∧
    scan 14417926 16384 ((marks sieveRows 14401542) % 2^16384) 14401542 934528 14401529 6 568 (-303) = (935511,14417881,12,568,-303) ∧ True := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

private theorem floorBlock880 : Valid 14417926 (935511,14417881,12,568,-303) := by
  rcases numericGroup21 with ⟨c841, c842, c843, c844, c845, c846, c847, c848, c849, c850, c851, c852, c853, c854, c855, c856, c857, c858, c859, c860, c861, c862, c863, c864, c865, c866, c867, c868, c869, c870, c871, c872, c873, c874, c875, c876, c877, c878, c879, c880, _⟩
  have floorBlock841 : Valid 13778950 (896614,13778929,2,601,-303) :=
    advanceBlock (width := 16384) floorBlock840 (by decide) (by decide) (by decide) c841
  have floorBlock842 : Valid 13795334 (897664,13795307,16,629,-303) :=
    advanceBlock (width := 16384) floorBlock841 (by decide) (by decide) (by decide) c842
  have floorBlock843 : Valid 13811718 (898651,13811713,26,641,-303) :=
    advanceBlock (width := 16384) floorBlock842 (by decide) (by decide) (by decide) c843
  have floorBlock844 : Valid 13828102 (899637,13828093,2,640,-303) :=
    advanceBlock (width := 16384) floorBlock843 (by decide) (by decide) (by decide) c844
  have floorBlock845 : Valid 13844486 (900645,13844471,22,651,-303) :=
    advanceBlock (width := 16384) floorBlock844 (by decide) (by decide) (by decide) c845
  have floorBlock846 : Valid 13860870 (901651,13860859,2,645,-303) :=
    advanceBlock (width := 16384) floorBlock845 (by decide) (by decide) (by decide) c846
  have floorBlock847 : Valid 13877254 (902655,13877251,2,639,-303) :=
    advanceBlock (width := 16384) floorBlock846 (by decide) (by decide) (by decide) c847
  have floorBlock848 : Valid 13893638 (903648,13893637,24,649,-303) :=
    advanceBlock (width := 16384) floorBlock847 (by decide) (by decide) (by decide) c848
  have floorBlock849 : Valid 13910022 (904678,13910003,4,646,-303) :=
    advanceBlock (width := 16384) floorBlock848 (by decide) (by decide) (by decide) c849
  have floorBlock850 : Valid 13926406 (905678,13926403,12,646,-303) :=
    advanceBlock (width := 16384) floorBlock849 (by decide) (by decide) (by decide) c850
  have floorBlock851 : Valid 13942790 (906668,13942783,14,666,-303) :=
    advanceBlock (width := 16384) floorBlock850 (by decide) (by decide) (by decide) c851
  have floorBlock852 : Valid 13959174 (907633,13959163,12,645,-303) :=
    advanceBlock (width := 16384) floorBlock851 (by decide) (by decide) (by decide) c852
  have floorBlock853 : Valid 13975558 (908608,13975541,4,636,-303) :=
    advanceBlock (width := 16384) floorBlock852 (by decide) (by decide) (by decide) c853
  have floorBlock854 : Valid 13991942 (909581,13991933,22,650,-303) :=
    advanceBlock (width := 16384) floorBlock853 (by decide) (by decide) (by decide) c854
  have floorBlock855 : Valid 14008326 (910567,14008307,34,658,-303) :=
    advanceBlock (width := 16384) floorBlock854 (by decide) (by decide) (by decide) c855
  have floorBlock856 : Valid 14024710 (911572,14024707,36,635,-303) :=
    advanceBlock (width := 16384) floorBlock855 (by decide) (by decide) (by decide) c856
  have floorBlock857 : Valid 14041094 (912578,14041087,6,610,-303) :=
    advanceBlock (width := 16384) floorBlock856 (by decide) (by decide) (by decide) c857
  have floorBlock858 : Valid 14057478 (913537,14057467,26,571,-303) :=
    advanceBlock (width := 16384) floorBlock857 (by decide) (by decide) (by decide) c858
  have floorBlock859 : Valid 14073862 (914550,14073853,6,576,-303) :=
    advanceBlock (width := 16384) floorBlock858 (by decide) (by decide) (by decide) c859
  have floorBlock860 : Valid 14090246 (915555,14090239,6,589,-303) :=
    advanceBlock (width := 16384) floorBlock859 (by decide) (by decide) (by decide) c860
  have floorBlock861 : Valid 14106630 (916543,14106619,8,554,-303) :=
    advanceBlock (width := 16384) floorBlock860 (by decide) (by decide) (by decide) c861
  have floorBlock862 : Valid 14123014 (917563,14123009,6,554,-303) :=
    advanceBlock (width := 16384) floorBlock861 (by decide) (by decide) (by decide) c862
  have floorBlock863 : Valid 14139398 (918562,14139397,36,536,-303) :=
    advanceBlock (width := 16384) floorBlock862 (by decide) (by decide) (by decide) c863
  have floorBlock864 : Valid 14155782 (919552,14155777,14,533,-303) :=
    advanceBlock (width := 16384) floorBlock863 (by decide) (by decide) (by decide) c864
  have floorBlock865 : Valid 14172166 (920541,14172161,30,534,-303) :=
    advanceBlock (width := 16384) floorBlock864 (by decide) (by decide) (by decide) c865
  have floorBlock866 : Valid 14188550 (921520,14188549,20,524,-303) :=
    advanceBlock (width := 16384) floorBlock865 (by decide) (by decide) (by decide) c866
  have floorBlock867 : Valid 14204934 (922480,14204923,6,514,-303) :=
    advanceBlock (width := 16384) floorBlock866 (by decide) (by decide) (by decide) c867
  have floorBlock868 : Valid 14221318 (923485,14221309,12,535,-303) :=
    advanceBlock (width := 16384) floorBlock867 (by decide) (by decide) (by decide) c868
  have floorBlock869 : Valid 14237702 (924489,14237681,4,533,-303) :=
    advanceBlock (width := 16384) floorBlock868 (by decide) (by decide) (by decide) c869
  have floorBlock870 : Valid 14254086 (925476,14254073,114,529,-303) :=
    advanceBlock (width := 16384) floorBlock869 (by decide) (by decide) (by decide) c870
  have floorBlock871 : Valid 14270470 (926478,14270467,6,541,-303) :=
    advanceBlock (width := 16384) floorBlock870 (by decide) (by decide) (by decide) c871
  have floorBlock872 : Valid 14286854 (927495,14286809,10,529,-303) :=
    advanceBlock (width := 16384) floorBlock871 (by decide) (by decide) (by decide) c872
  have floorBlock873 : Valid 14303238 (928481,14303221,8,553,-303) :=
    advanceBlock (width := 16384) floorBlock872 (by decide) (by decide) (by decide) c873
  have floorBlock874 : Valid 14319622 (929499,14319601,18,532,-303) :=
    advanceBlock (width := 16384) floorBlock873 (by decide) (by decide) (by decide) c874
  have floorBlock875 : Valid 14336006 (930476,14335963,2,533,-303) :=
    advanceBlock (width := 16384) floorBlock874 (by decide) (by decide) (by decide) c875
  have floorBlock876 : Valid 14352390 (931494,14352389,22,538,-303) :=
    advanceBlock (width := 16384) floorBlock875 (by decide) (by decide) (by decide) c876
  have floorBlock877 : Valid 14368774 (932504,14368763,16,555,-303) :=
    advanceBlock (width := 16384) floorBlock876 (by decide) (by decide) (by decide) c877
  have floorBlock878 : Valid 14385158 (933519,14385139,18,569,-303) :=
    advanceBlock (width := 16384) floorBlock877 (by decide) (by decide) (by decide) c878
  have floorBlock879 : Valid 14401542 (934528,14401529,6,568,-303) :=
    advanceBlock (width := 16384) floorBlock878 (by decide) (by decide) (by decide) c879
  have floorBlock880 : Valid 14417926 (935511,14417881,12,568,-303) :=
    advanceBlock (width := 16384) floorBlock879 (by decide) (by decide) (by decide) c880
  exact floorBlock880

private theorem numericGroup22 :
    scan 14434310 16384 ((marks sieveRows 14417926) % 2^16384) 14417926 935511 14417881 12 568 (-303) = (936493,14434307,10,554,-303) ∧
    scan 14450694 16384 ((marks sieveRows 14434310) % 2^16384) 14434310 936493 14434307 10 554 (-303) = (937485,14450669,28,515,-303) ∧
    scan 14467078 16384 ((marks sieveRows 14450694) % 2^16384) 14450694 937485 14450669 28 515 (-303) = (938464,14467021,12,503,-303) ∧
    scan 14483462 16384 ((marks sieveRows 14467078) % 2^16384) 14467078 938464 14467021 12 503 (-303) = (939485,14483437,6,493,-303) ∧
    scan 14499846 16384 ((marks sieveRows 14483462) % 2^16384) 14483462 939485 14483437 6 493 (-303) = (940447,14499841,2,494,-303) ∧
    scan 14516230 16384 ((marks sieveRows 14499846) % 2^16384) 14499846 940447 14499841 2 494 (-303) = (941433,14516219,6,489,-303) ∧
    scan 14532614 16384 ((marks sieveRows 14516230) % 2^16384) 14516230 941433 14516219 6 489 (-303) = (942432,14532613,2,484,-303) ∧
    scan 14548998 16384 ((marks sieveRows 14532614) % 2^16384) 14532614 942432 14532613 2 484 (-303) = (943417,14548997,18,499,-303) ∧
    scan 14565382 16384 ((marks sieveRows 14548998) % 2^16384) 14548998 943417 14548997 18 499 (-303) = (944424,14565367,8,495,-303) ∧
    scan 14581766 16384 ((marks sieveRows 14565382) % 2^16384) 14565382 944424 14565367 8 495 (-303) = (945437,14581757,18,503,-303) ∧
    scan 14598150 16384 ((marks sieveRows 14581766) % 2^16384) 14581766 945437 14581757 18 503 (-303) = (946444,14598127,18,514,-303) ∧
    scan 14614534 16384 ((marks sieveRows 14598150) % 2^16384) 14598150 946444 14598127 18 514 (-303) = (947404,14614507,18,515,-303) ∧
    scan 14630918 16384 ((marks sieveRows 14614534) % 2^16384) 14614534 947404 14614507 18 515 (-303) = (948378,14630909,22,546,-303) ∧
    scan 14647302 16384 ((marks sieveRows 14630918) % 2^16384) 14630918 948378 14630909 22 546 (-303) = (949354,14647273,6,543,-303) ∧
    scan 14663686 16384 ((marks sieveRows 14647302) % 2^16384) 14647302 949354 14647273 6 543 (-303) = (950348,14663681,22,529,-303) ∧
    scan 14680070 16384 ((marks sieveRows 14663686) % 2^16384) 14663686 950348 14663681 22 529 (-303) = (951351,14680067,4,516,-303) ∧
    scan 14696454 16384 ((marks sieveRows 14680070) % 2^16384) 14680070 951351 14680067 4 516 (-303) = (952364,14696447,16,511,-303) ∧
    scan 14712838 16384 ((marks sieveRows 14696454) % 2^16384) 14696454 952364 14696447 16 511 (-303) = (953341,14712811,12,483,-303) ∧
    scan 14729222 16384 ((marks sieveRows 14712838) % 2^16384) 14712838 953341 14712811 12 483 (-303) = (954338,14729207,4,490,-303) ∧
    scan 14745606 16384 ((marks sieveRows 14729222) % 2^16384) 14729222 954338 14729207 4 490 (-303) = (955331,14745559,12,486,-303) ∧
    scan 14761990 16384 ((marks sieveRows 14745606) % 2^16384) 14745606 955331 14745559 12 486 (-303) = (956332,14761961,24,483,-303) ∧
    scan 14778374 16384 ((marks sieveRows 14761990) % 2^16384) 14761990 956332 14761961 24 483 (-303) = (957356,14778373,6,476,-303) ∧
    scan 14794758 16384 ((marks sieveRows 14778374) % 2^16384) 14778374 957356 14778373 6 476 (-303) = (958331,14794729,8,458,-303) ∧
    scan 14811142 16384 ((marks sieveRows 14794758) % 2^16384) 14794758 958331 14794729 8 458 (-303) = (959332,14811133,26,471,-303) ∧
    scan 14827526 16384 ((marks sieveRows 14811142) % 2^16384) 14811142 959332 14811133 26 471 (-303) = (960315,14827523,12,476,-303) ∧
    scan 14843910 16384 ((marks sieveRows 14827526) % 2^16384) 14827526 960315 14827523 12 476 (-303) = (961332,14843903,6,494,-303) ∧
    scan 14860294 16384 ((marks sieveRows 14843910) % 2^16384) 14843910 961332 14843903 6 494 (-303) = (962306,14860283,34,470,-303) ∧
    scan 14876678 16384 ((marks sieveRows 14860294) % 2^16384) 14860294 962306 14860283 34 470 (-303) = (963300,14876657,6,425,-303) ∧
    scan 14893062 16384 ((marks sieveRows 14876678) % 2^16384) 14876678 963300 14876657 6 425 (-303) = (964274,14893057,8,411,-303) ∧
    scan 14909446 16384 ((marks sieveRows 14893062) % 2^16384) 14893062 964274 14893057 8 411 (-303) = (965250,14909441,12,361,-303) ∧
    scan 14925830 16384 ((marks sieveRows 14909446) % 2^16384) 14909446 965250 14909441 12 361 (-303) = (966233,14925829,8,347,-303) ∧
    scan 14942214 16384 ((marks sieveRows 14925830) % 2^16384) 14925830 966233 14925829 8 347 (-303) = (967230,14942209,12,349,-303) ∧
    scan 14958598 16384 ((marks sieveRows 14942214) % 2^16384) 14942214 967230 14942209 12 349 (-303) = (968237,14958569,42,369,-303) ∧
    scan 14974982 16384 ((marks sieveRows 14958598) % 2^16384) 14958598 968237 14958569 42 369 (-303) = (969196,14974979,48,382,-303) ∧
    scan 14991366 16384 ((marks sieveRows 14974982) % 2^16384) 14974982 969196 14974979 48 382 (-303) = (970174,14991349,36,371,-303) ∧
    scan 15007750 16384 ((marks sieveRows 14991366) % 2^16384) 14991366 970174 14991349 36 371 (-303) = (971172,15007723,2,366,-303) ∧
    scan 15024134 16384 ((marks sieveRows 15007750) % 2^16384) 15007750 971172 15007723 2 366 (-303) = (972165,15024133,2,345,-303) ∧
    scan 15040518 16384 ((marks sieveRows 15024134) % 2^16384) 15024134 972165 15024133 2 345 (-303) = (973167,15040489,20,352,-303) ∧
    scan 15056902 16384 ((marks sieveRows 15040518) % 2^16384) 15040518 973167 15040489 20 352 (-303) = (974158,15056869,8,317,-303) ∧
    scan 15073286 16384 ((marks sieveRows 15056902) % 2^16384) 15056902 974158 15056869 8 317 (-303) = (975128,15073277,60,320,-303) ∧ True := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

private theorem floorBlock920 : Valid 15073286 (975128,15073277,60,320,-303) := by
  rcases numericGroup22 with ⟨c881, c882, c883, c884, c885, c886, c887, c888, c889, c890, c891, c892, c893, c894, c895, c896, c897, c898, c899, c900, c901, c902, c903, c904, c905, c906, c907, c908, c909, c910, c911, c912, c913, c914, c915, c916, c917, c918, c919, c920, _⟩
  have floorBlock881 : Valid 14434310 (936493,14434307,10,554,-303) :=
    advanceBlock (width := 16384) floorBlock880 (by decide) (by decide) (by decide) c881
  have floorBlock882 : Valid 14450694 (937485,14450669,28,515,-303) :=
    advanceBlock (width := 16384) floorBlock881 (by decide) (by decide) (by decide) c882
  have floorBlock883 : Valid 14467078 (938464,14467021,12,503,-303) :=
    advanceBlock (width := 16384) floorBlock882 (by decide) (by decide) (by decide) c883
  have floorBlock884 : Valid 14483462 (939485,14483437,6,493,-303) :=
    advanceBlock (width := 16384) floorBlock883 (by decide) (by decide) (by decide) c884
  have floorBlock885 : Valid 14499846 (940447,14499841,2,494,-303) :=
    advanceBlock (width := 16384) floorBlock884 (by decide) (by decide) (by decide) c885
  have floorBlock886 : Valid 14516230 (941433,14516219,6,489,-303) :=
    advanceBlock (width := 16384) floorBlock885 (by decide) (by decide) (by decide) c886
  have floorBlock887 : Valid 14532614 (942432,14532613,2,484,-303) :=
    advanceBlock (width := 16384) floorBlock886 (by decide) (by decide) (by decide) c887
  have floorBlock888 : Valid 14548998 (943417,14548997,18,499,-303) :=
    advanceBlock (width := 16384) floorBlock887 (by decide) (by decide) (by decide) c888
  have floorBlock889 : Valid 14565382 (944424,14565367,8,495,-303) :=
    advanceBlock (width := 16384) floorBlock888 (by decide) (by decide) (by decide) c889
  have floorBlock890 : Valid 14581766 (945437,14581757,18,503,-303) :=
    advanceBlock (width := 16384) floorBlock889 (by decide) (by decide) (by decide) c890
  have floorBlock891 : Valid 14598150 (946444,14598127,18,514,-303) :=
    advanceBlock (width := 16384) floorBlock890 (by decide) (by decide) (by decide) c891
  have floorBlock892 : Valid 14614534 (947404,14614507,18,515,-303) :=
    advanceBlock (width := 16384) floorBlock891 (by decide) (by decide) (by decide) c892
  have floorBlock893 : Valid 14630918 (948378,14630909,22,546,-303) :=
    advanceBlock (width := 16384) floorBlock892 (by decide) (by decide) (by decide) c893
  have floorBlock894 : Valid 14647302 (949354,14647273,6,543,-303) :=
    advanceBlock (width := 16384) floorBlock893 (by decide) (by decide) (by decide) c894
  have floorBlock895 : Valid 14663686 (950348,14663681,22,529,-303) :=
    advanceBlock (width := 16384) floorBlock894 (by decide) (by decide) (by decide) c895
  have floorBlock896 : Valid 14680070 (951351,14680067,4,516,-303) :=
    advanceBlock (width := 16384) floorBlock895 (by decide) (by decide) (by decide) c896
  have floorBlock897 : Valid 14696454 (952364,14696447,16,511,-303) :=
    advanceBlock (width := 16384) floorBlock896 (by decide) (by decide) (by decide) c897
  have floorBlock898 : Valid 14712838 (953341,14712811,12,483,-303) :=
    advanceBlock (width := 16384) floorBlock897 (by decide) (by decide) (by decide) c898
  have floorBlock899 : Valid 14729222 (954338,14729207,4,490,-303) :=
    advanceBlock (width := 16384) floorBlock898 (by decide) (by decide) (by decide) c899
  have floorBlock900 : Valid 14745606 (955331,14745559,12,486,-303) :=
    advanceBlock (width := 16384) floorBlock899 (by decide) (by decide) (by decide) c900
  have floorBlock901 : Valid 14761990 (956332,14761961,24,483,-303) :=
    advanceBlock (width := 16384) floorBlock900 (by decide) (by decide) (by decide) c901
  have floorBlock902 : Valid 14778374 (957356,14778373,6,476,-303) :=
    advanceBlock (width := 16384) floorBlock901 (by decide) (by decide) (by decide) c902
  have floorBlock903 : Valid 14794758 (958331,14794729,8,458,-303) :=
    advanceBlock (width := 16384) floorBlock902 (by decide) (by decide) (by decide) c903
  have floorBlock904 : Valid 14811142 (959332,14811133,26,471,-303) :=
    advanceBlock (width := 16384) floorBlock903 (by decide) (by decide) (by decide) c904
  have floorBlock905 : Valid 14827526 (960315,14827523,12,476,-303) :=
    advanceBlock (width := 16384) floorBlock904 (by decide) (by decide) (by decide) c905
  have floorBlock906 : Valid 14843910 (961332,14843903,6,494,-303) :=
    advanceBlock (width := 16384) floorBlock905 (by decide) (by decide) (by decide) c906
  have floorBlock907 : Valid 14860294 (962306,14860283,34,470,-303) :=
    advanceBlock (width := 16384) floorBlock906 (by decide) (by decide) (by decide) c907
  have floorBlock908 : Valid 14876678 (963300,14876657,6,425,-303) :=
    advanceBlock (width := 16384) floorBlock907 (by decide) (by decide) (by decide) c908
  have floorBlock909 : Valid 14893062 (964274,14893057,8,411,-303) :=
    advanceBlock (width := 16384) floorBlock908 (by decide) (by decide) (by decide) c909
  have floorBlock910 : Valid 14909446 (965250,14909441,12,361,-303) :=
    advanceBlock (width := 16384) floorBlock909 (by decide) (by decide) (by decide) c910
  have floorBlock911 : Valid 14925830 (966233,14925829,8,347,-303) :=
    advanceBlock (width := 16384) floorBlock910 (by decide) (by decide) (by decide) c911
  have floorBlock912 : Valid 14942214 (967230,14942209,12,349,-303) :=
    advanceBlock (width := 16384) floorBlock911 (by decide) (by decide) (by decide) c912
  have floorBlock913 : Valid 14958598 (968237,14958569,42,369,-303) :=
    advanceBlock (width := 16384) floorBlock912 (by decide) (by decide) (by decide) c913
  have floorBlock914 : Valid 14974982 (969196,14974979,48,382,-303) :=
    advanceBlock (width := 16384) floorBlock913 (by decide) (by decide) (by decide) c914
  have floorBlock915 : Valid 14991366 (970174,14991349,36,371,-303) :=
    advanceBlock (width := 16384) floorBlock914 (by decide) (by decide) (by decide) c915
  have floorBlock916 : Valid 15007750 (971172,15007723,2,366,-303) :=
    advanceBlock (width := 16384) floorBlock915 (by decide) (by decide) (by decide) c916
  have floorBlock917 : Valid 15024134 (972165,15024133,2,345,-303) :=
    advanceBlock (width := 16384) floorBlock916 (by decide) (by decide) (by decide) c917
  have floorBlock918 : Valid 15040518 (973167,15040489,20,352,-303) :=
    advanceBlock (width := 16384) floorBlock917 (by decide) (by decide) (by decide) c918
  have floorBlock919 : Valid 15056902 (974158,15056869,8,317,-303) :=
    advanceBlock (width := 16384) floorBlock918 (by decide) (by decide) (by decide) c919
  have floorBlock920 : Valid 15073286 (975128,15073277,60,320,-303) :=
    advanceBlock (width := 16384) floorBlock919 (by decide) (by decide) (by decide) c920
  exact floorBlock920

private theorem numericGroup23 :
    scan 15089670 16384 ((marks sieveRows 15073286) % 2^16384) 15073286 975128 15073277 60 320 (-303) = (976130,15089651,12,308,-303) ∧
    scan 15106054 16384 ((marks sieveRows 15089670) % 2^16384) 15089670 976130 15089651 12 308 (-303) = (977117,15106051,8,313,-303) ∧
    scan 15122438 16384 ((marks sieveRows 15106054) % 2^16384) 15106054 977117 15106051 8 313 (-303) = (978098,15122413,6,301,-303) ∧
    scan 15138822 16384 ((marks sieveRows 15122438) % 2^16384) 15122438 978098 15122413 6 301 (-303) = (979097,15138821,28,291,-303) ∧
    scan 15155206 16384 ((marks sieveRows 15138822) % 2^16384) 15138822 979097 15138821 28 291 (-303) = (980073,15155167,36,269,-303) ∧
    scan 15171590 16384 ((marks sieveRows 15155206) % 2^16384) 15155206 980073 15155167 36 269 (-303) = (981099,15171539,16,230,-303) ∧
    scan 15187974 16384 ((marks sieveRows 15171590) % 2^16384) 15171590 981099 15171539 16 230 (-303) = (982055,15187943,10,224,-303) ∧
    scan 15204358 16384 ((marks sieveRows 15187974) % 2^16384) 15187974 982055 15187943 10 224 (-303) = (983028,15204349,12,229,-303) ∧
    scan 15220742 16384 ((marks sieveRows 15204358) % 2^16384) 15204358 983028 15204349 12 229 (-303) = (984024,15220741,2,262,-303) ∧
    scan 15237126 16384 ((marks sieveRows 15220742) % 2^16384) 15220742 984024 15220741 2 262 (-303) = (985021,15237113,54,271,-303) ∧
    scan 15253510 16384 ((marks sieveRows 15237126) % 2^16384) 15237126 985021 15237113 54 271 (-303) = (986023,15253501,2,263,-303) ∧
    scan 15269894 16384 ((marks sieveRows 15253510) % 2^16384) 15253510 986023 15253501 2 263 (-303) = (987025,15269869,18,236,-303) ∧
    scan 15286278 16384 ((marks sieveRows 15269894) % 2^16384) 15269894 987025 15269869 18 236 (-303) = (988020,15286267,6,252,-303) ∧
    scan 15302662 16384 ((marks sieveRows 15286278) % 2^16384) 15286278 988020 15286267 6 252 (-303) = (989014,15302647,6,288,-303) ∧
    scan 15319046 16384 ((marks sieveRows 15302662) % 2^16384) 15302662 989014 15302647 6 288 (-303) = (990007,15319043,6,319,-303) ∧
    scan 15335430 16384 ((marks sieveRows 15319046) % 2^16384) 15319046 990007 15319043 6 319 (-303) = (990983,15335407,14,315,-303) ∧
    scan 15351814 16384 ((marks sieveRows 15335430) % 2^16384) 15335430 990983 15335407 14 315 (-303) = (991987,15351797,4,303,-303) ∧
    scan 15368198 16384 ((marks sieveRows 15351814) % 2^16384) 15351814 991987 15351797 4 303 (-303) = (992984,15368189,28,313,-303) ∧
    scan 15384582 16384 ((marks sieveRows 15368198) % 2^16384) 15368198 992984 15368189 28 313 (-303) = (993929,15384581,10,326,-303) ∧
    scan 15400966 16384 ((marks sieveRows 15384582) % 2^16384) 15384582 993929 15384581 10 326 (-303) = (994888,15400951,2,349,-303) ∧
    scan 15417350 16384 ((marks sieveRows 15400966) % 2^16384) 15400966 994888 15400951 2 349 (-303) = (995872,15417343,24,369,-303) ∧
    scan 15433734 16384 ((marks sieveRows 15417350) % 2^16384) 15417350 995872 15417343 24 369 (-303) = (996861,15433727,54,394,-303) ∧
    scan 15450118 16384 ((marks sieveRows 15433734) % 2^16384) 15433734 996861 15433727 54 394 (-303) = (997826,15450107,6,380,-303) ∧
    scan 15466502 16384 ((marks sieveRows 15450118) % 2^16384) 15450118 997826 15450107 6 380 (-303) = (998841,15466501,2,351,-303) ∧
    scan 15482886 16384 ((marks sieveRows 15466502) % 2^16384) 15466502 998841 15466501 2 351 (-303) = (999821,15482861,10,338,-303) ∧
    scan 15485868 2982 ((marks sieveRows 15482886) % 2^2982) 15482886 999821 15482861 10 338 (-303) = (1000000,15485867,4,343,-303) ∧ True := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩ <;> decide +kernel

private theorem floorBlock946 : Valid 15485868 (1000000,15485867,4,343,-303) := by
  rcases numericGroup23 with ⟨c921, c922, c923, c924, c925, c926, c927, c928, c929, c930, c931, c932, c933, c934, c935, c936, c937, c938, c939, c940, c941, c942, c943, c944, c945, c946, _⟩
  have floorBlock921 : Valid 15089670 (976130,15089651,12,308,-303) :=
    advanceBlock (width := 16384) floorBlock920 (by decide) (by decide) (by decide) c921
  have floorBlock922 : Valid 15106054 (977117,15106051,8,313,-303) :=
    advanceBlock (width := 16384) floorBlock921 (by decide) (by decide) (by decide) c922
  have floorBlock923 : Valid 15122438 (978098,15122413,6,301,-303) :=
    advanceBlock (width := 16384) floorBlock922 (by decide) (by decide) (by decide) c923
  have floorBlock924 : Valid 15138822 (979097,15138821,28,291,-303) :=
    advanceBlock (width := 16384) floorBlock923 (by decide) (by decide) (by decide) c924
  have floorBlock925 : Valid 15155206 (980073,15155167,36,269,-303) :=
    advanceBlock (width := 16384) floorBlock924 (by decide) (by decide) (by decide) c925
  have floorBlock926 : Valid 15171590 (981099,15171539,16,230,-303) :=
    advanceBlock (width := 16384) floorBlock925 (by decide) (by decide) (by decide) c926
  have floorBlock927 : Valid 15187974 (982055,15187943,10,224,-303) :=
    advanceBlock (width := 16384) floorBlock926 (by decide) (by decide) (by decide) c927
  have floorBlock928 : Valid 15204358 (983028,15204349,12,229,-303) :=
    advanceBlock (width := 16384) floorBlock927 (by decide) (by decide) (by decide) c928
  have floorBlock929 : Valid 15220742 (984024,15220741,2,262,-303) :=
    advanceBlock (width := 16384) floorBlock928 (by decide) (by decide) (by decide) c929
  have floorBlock930 : Valid 15237126 (985021,15237113,54,271,-303) :=
    advanceBlock (width := 16384) floorBlock929 (by decide) (by decide) (by decide) c930
  have floorBlock931 : Valid 15253510 (986023,15253501,2,263,-303) :=
    advanceBlock (width := 16384) floorBlock930 (by decide) (by decide) (by decide) c931
  have floorBlock932 : Valid 15269894 (987025,15269869,18,236,-303) :=
    advanceBlock (width := 16384) floorBlock931 (by decide) (by decide) (by decide) c932
  have floorBlock933 : Valid 15286278 (988020,15286267,6,252,-303) :=
    advanceBlock (width := 16384) floorBlock932 (by decide) (by decide) (by decide) c933
  have floorBlock934 : Valid 15302662 (989014,15302647,6,288,-303) :=
    advanceBlock (width := 16384) floorBlock933 (by decide) (by decide) (by decide) c934
  have floorBlock935 : Valid 15319046 (990007,15319043,6,319,-303) :=
    advanceBlock (width := 16384) floorBlock934 (by decide) (by decide) (by decide) c935
  have floorBlock936 : Valid 15335430 (990983,15335407,14,315,-303) :=
    advanceBlock (width := 16384) floorBlock935 (by decide) (by decide) (by decide) c936
  have floorBlock937 : Valid 15351814 (991987,15351797,4,303,-303) :=
    advanceBlock (width := 16384) floorBlock936 (by decide) (by decide) (by decide) c937
  have floorBlock938 : Valid 15368198 (992984,15368189,28,313,-303) :=
    advanceBlock (width := 16384) floorBlock937 (by decide) (by decide) (by decide) c938
  have floorBlock939 : Valid 15384582 (993929,15384581,10,326,-303) :=
    advanceBlock (width := 16384) floorBlock938 (by decide) (by decide) (by decide) c939
  have floorBlock940 : Valid 15400966 (994888,15400951,2,349,-303) :=
    advanceBlock (width := 16384) floorBlock939 (by decide) (by decide) (by decide) c940
  have floorBlock941 : Valid 15417350 (995872,15417343,24,369,-303) :=
    advanceBlock (width := 16384) floorBlock940 (by decide) (by decide) (by decide) c941
  have floorBlock942 : Valid 15433734 (996861,15433727,54,394,-303) :=
    advanceBlock (width := 16384) floorBlock941 (by decide) (by decide) (by decide) c942
  have floorBlock943 : Valid 15450118 (997826,15450107,6,380,-303) :=
    advanceBlock (width := 16384) floorBlock942 (by decide) (by decide) (by decide) c943
  have floorBlock944 : Valid 15466502 (998841,15466501,2,351,-303) :=
    advanceBlock (width := 16384) floorBlock943 (by decide) (by decide) (by decide) c944
  have floorBlock945 : Valid 15482886 (999821,15482861,10,338,-303) :=
    advanceBlock (width := 16384) floorBlock944 (by decide) (by decide) (by decide) c945
  have floorBlock946 : Valid 15485868 (1000000,15485867,4,343,-303) :=
    advanceBlock (width := 2982) floorBlock945 (by decide) (by decide) (by decide) c946
  exact floorBlock946



end
end

end OMA.GapFloor

theorem OMA.solution : OMA.R_OeisA92243_conjecture2_R1.H1 := by
  intro n hn
  exact OMA.GapFloor.Valid.bound OMA.GapFloor.floorBlock946 n hn
