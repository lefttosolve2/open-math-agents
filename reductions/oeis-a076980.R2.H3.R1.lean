import OMAReductions.R_oeis_a076980_R2

/-!
The common prime-core reduction of @MBimrose is checked for every pair whose
lower Leyland value is at most 10^18. The enumeration uses the fact that both
bases must be less than 60. The table contains 223 lower values and independently
checked Lucas certificates for its prime witnesses. Bertrand's postulate handles
higher pairs with v > 2u, leaving close pairs split by the parity of u.
-/

namespace OMA.R_oeis_a076980_R2_H3_R1

open OMA.S_oeis_a076980

private def cutoff : ℕ := 10 ^ 18

private def rawLeyland : List ℕ :=
  (List.range 58).flatMap fun x => (List.range 58).map fun y =>
    (x + 2) ^ (y + 2) + (y + 2) ^ (x + 2)

private def leylandValues : List ℕ := 3 :: rawLeyland.filter (fun n => decide (n ≤ cutoff))

private theorem listed {n : ℕ} (hn : IsLeyland n) (hb : n ≤ cutoff) : n ∈ leylandValues := by
  rcases hn with rfl | ⟨x, y, hx, hy, rfl⟩
  · exact List.mem_cons_self
  · have hcut : cutoff < 2 ^ 60 := by decide +kernel
    have h2x : 2 ≤ x := by omega
    have h2y : 2 ≤ y := by omega
    have hbx : x < 60 := by
      by_contra! h
      have hpow := (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans (Nat.pow_le_pow_left h2y x)
      omega
    have hby : y < 60 := by
      by_contra! h
      have hpow := (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans (Nat.pow_le_pow_left h2x y)
      omega
    have ex : x - 2 + 2 = x := by omega
    have ey : y - 2 + 2 = y := by omega
    apply List.mem_cons_of_mem
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨x - 2, List.mem_range.mpr (by omega), ?_⟩, decide_eq_true hb⟩
    exact List.mem_map.mpr ⟨y - 2, List.mem_range.mpr (by omega), by rw [ex, ey]⟩

-- The modular-power and Lucas arguments follow the checked A196778 finite certificate.
private def pm (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, e =>
    if e = 0 then 1 % m else
      let b := pm m a f (e / 2)
      if e % 2 = 1 then (b * b % m) * a % m else b * b % m

private theorem pm_spec (m a : ℕ) : ∀ f e, e < 2 ^ f → pm m a f e = a ^ e % m := by
  intro f
  induction f with
  | zero => intro e he; simp at he; subst e; simp [pm]
  | succ f ih =>
    intro e he
    simp only [pm]
    have h2 : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
    rw [ih _ h2]
    split_ifs with h0 h1
    · subst e; simp
    · rw [← Nat.mul_mod, Nat.mod_mul_mod, ← pow_add, ← pow_succ]
      congr 1; congr 1; omega
    · rw [← Nat.mul_mod, ← pow_add]
      congr 1; congr 1; omega

private structure Certificate where
  p : ℕ
  a : ℕ
  factors : List (ℕ × ℕ)

private def lucasTest (p a : ℕ) (xs : List (ℕ × ℕ)) : Bool :=
  decide (1 < p) && decide (p < 2 ^ 64) && (pm p a 64 (p - 1) == 1) &&
    ((xs.map fun x => x.1 ^ x.2).prod == p - 1) &&
    xs.all (fun x => pm p a 64 ((p - 1) / x.1) != 1)

private theorem cast_pow_eq_one {p : ℕ} (hp : 1 < p) (a e : ℕ) :
    (a : ZMod p) ^ e = 1 ↔ a ^ e % p = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]

private theorem certify (p a : ℕ) (xs : List (ℕ × ℕ)) (h : lucasTest p a xs = true)
    (hprime : ∀ q ∈ xs.map Prod.fst, q.Prime) : p.Prime := by
  simp only [lucasTest, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨hp, hpbound⟩, ha⟩, hprod⟩, hall⟩ := h
  apply lucas_primality p (a : ZMod p)
  · rw [cast_pow_eq_one hp, ← pm_spec p a 64 _ (by omega)]
    exact ha
  · intro q hq hqd
    rw [← hprod] at hqd
    obtain ⟨_, hy, hqy⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hxprime := hprime _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
    have he := (Nat.prime_dvd_prime_iff_eq hq hxprime).mp (hq.dvd_of_dvd_pow hqy)
    subst q
    rw [ne_eq, cast_pow_eq_one hp, ← pm_spec p a 64 _ ((Nat.div_le_self _ _).trans_lt (by omega))]
    exact hall x hx

private theorem contains_prime {known : List ℕ} {p : ℕ}
    (hk : ∀ q ∈ known, q.Prime) (h : known.contains p = true) : p.Prime :=
  hk p (List.contains_iff_mem.mp h)

private def certScan (known : List ℕ) : List Certificate → Bool
  | [] => true
  | c :: cs =>
      (lucasTest c.p c.a c.factors && c.factors.all (fun x => known.contains x.1)) &&
        certScan (c.p :: known) cs

private theorem certScan_sound {known : List ℕ} {cs : List Certificate}
    (hk : ∀ q ∈ known, q.Prime) (h : certScan known cs = true) :
    ∀ c ∈ cs, c.p.Prime := by
  induction cs generalizing known with
  | nil => simp
  | cons c cs ih =>
      change ((lucasTest c.p c.a c.factors && c.factors.all (fun x => known.contains x.1)) &&
        certScan (c.p :: known) cs) = true at h
      obtain ⟨hcur, hnext⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨hlucas, hfac⟩ := Bool.and_eq_true_iff.mp hcur
      have hc : c.p.Prime := certify c.p c.a c.factors hlucas (by
        intro q hq
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
        exact contains_prime hk (List.all_eq_true.mp hfac x hx))
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hmem
      · exact hc
      · exact ih (fun q hq => by
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hc
          · exact hk q hq) hnext d hmem

private theorem extendKnown {known : List ℕ} {cs : List Certificate}
    (hk : ∀ q ∈ known, q.Prime) (h : certScan known cs = true) :
    ∀ q ∈ cs.map Certificate.p ++ known, q.Prime := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
    exact certScan_sound hk h c hc
  · exact hk q hq

private def known0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 293, 307, 311, 313, 317, 331, 337, 349, 367, 373, 379, 383, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 463, 467, 479, 487, 491, 499, 503, 521, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 613, 617, 631, 641, 643, 647, 653, 659, 673, 691, 701, 727, 733, 743, 761, 773, 787, 823, 853, 857, 859, 877, 881, 947, 991, 1009, 1013, 1039, 1049, 1093, 1103, 1129, 1151, 1153, 1171, 1193, 1223, 1231, 1259, 1279, 1283, 1289, 1297, 1303, 1319, 1327, 1367, 1423, 1439, 1447, 1453, 1459, 1471, 1493, 1511, 1543, 1549, 1559, 1571, 1579, 1583, 1601, 1657, 1667, 1669, 1789, 1811, 1871, 1931, 1973, 2029, 2039, 2063, 2113, 2129, 2179, 2203, 2207, 2213, 2267, 2281, 2297, 2309, 2311, 2341, 2347, 2357, 2389, 2393, 2423, 2437, 2441, 2531, 2539, 2543, 2549, 2659, 2687, 2689, 2707, 2713, 2731, 2753, 2767, 2837, 2851, 2861, 2887, 2903, 2927, 2969, 3023, 3041, 3061, 3067, 3109, 3221, 3257, 3259, 3301, 3331, 3347, 3359, 3433, 3511, 3539, 3727, 3761, 3797, 3821, 3823, 3911, 3919, 3923, 3929, 4019, 4027, 4051]

private def smallPrimeTest (n : ℕ) : Bool :=
  (decide (2 ≤ n) && decide (n ≤ 4096)) &&
    (List.range 65).all (fun q => decide (q < 2) || decide (n < q * q) || n % q != 0)

set_option maxHeartbeats 2000000 in
private theorem known0_checked : known0.all smallPrimeTest = true := by
  decide +kernel

private theorem known0_prime : ∀ q ∈ known0, q.Prime := by
  intro p hp
  have ht := List.all_eq_true.mp known0_checked p hp
  obtain ⟨hbounds, htrial⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨hlo, hhi⟩ := Bool.and_eq_true_iff.mp hbounds
  refine Nat.prime_def_le_sqrt.mpr ⟨of_decide_eq_true hlo, ?_⟩
  intro q hq hq' hdiv
  have hsq : q * q ≤ p := (Nat.mul_self_le_mul_self hq').trans (Nat.sqrt_le p)
  have hlimit : p ≤ 4096 := of_decide_eq_true hhi
  have hq65 : q < 65 := by
    by_contra! h
    have hh := Nat.mul_self_le_mul_self h
    omega
  have htest := List.all_eq_true.mp htrial q (List.mem_range.mpr hq65)
  simp [show ¬ q < 2 by omega, show ¬ p < q * q by omega, Nat.mod_eq_zero_of_dvd hdiv] at htest

private def certs0 : List Certificate :=
  [⟨4127, 5, [(2, 1), (2063, 1)]⟩,
   ⟨4231, 3, [(2, 1), (3, 2), (5, 1), (47, 1)]⟩,
   ⟨4241, 3, [(2, 4), (5, 1), (53, 1)]⟩,
   ⟨4259, 2, [(2, 1), (2129, 1)]⟩,
   ⟨4271, 7, [(2, 1), (5, 1), (7, 1), (61, 1)]⟩,
   ⟨4463, 5, [(2, 1), (23, 1), (97, 1)]⟩,
   ⟨4523, 5, [(2, 1), (7, 1), (17, 1), (19, 1)]⟩,
   ⟨4549, 6, [(2, 2), (3, 1), (379, 1)]⟩,
   ⟨4567, 3, [(2, 1), (3, 1), (761, 1)]⟩,
   ⟨4813, 2, [(2, 2), (3, 1), (401, 1)]⟩,
   ⟨4903, 3, [(2, 1), (3, 1), (19, 1), (43, 1)]⟩,
   ⟨5059, 2, [(2, 1), (3, 2), (281, 1)]⟩,
   ⟨5153, 5, [(2, 5), (7, 1), (23, 1)]⟩,
   ⟨5393, 3, [(2, 4), (337, 1)]⟩,
   ⟨5521, 11, [(2, 4), (3, 1), (5, 1), (23, 1)]⟩,
   ⟨5591, 11, [(2, 1), (5, 1), (13, 1), (43, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs0_checked : certScan known0 certs0 = true := by decide +kernel

private def known1 : List ℕ := certs0.map Certificate.p ++ known0

private theorem known1_prime : ∀ q ∈ known1, q.Prime :=
  extendKnown known0_prime certs0_checked

private def certs1 : List Certificate :=
  [⟨5669, 3, [(2, 2), (13, 1), (109, 1)]⟩,
   ⟨5857, 7, [(2, 5), (3, 1), (61, 1)]⟩,
   ⟨5939, 2, [(2, 1), (2969, 1)]⟩,
   ⟨6007, 3, [(2, 1), (3, 1), (7, 1), (11, 1), (13, 1)]⟩,
   ⟨6131, 2, [(2, 1), (5, 1), (613, 1)]⟩,
   ⟨6163, 3, [(2, 1), (3, 1), (13, 1), (79, 1)]⟩,
   ⟨6173, 2, [(2, 2), (1543, 1)]⟩,
   ⟨6257, 3, [(2, 4), (17, 1), (23, 1)]⟩,
   ⟨6301, 10, [(2, 2), (3, 2), (5, 2), (7, 1)]⟩,
   ⟨6317, 2, [(2, 2), (1579, 1)]⟩,
   ⟨6323, 2, [(2, 1), (29, 1), (109, 1)]⟩,
   ⟨6343, 3, [(2, 1), (3, 1), (7, 1), (151, 1)]⟩,
   ⟨6581, 14, [(2, 2), (5, 1), (7, 1), (47, 1)]⟩,
   ⟨6619, 2, [(2, 1), (3, 1), (1103, 1)]⟩,
   ⟨6823, 3, [(2, 1), (3, 2), (379, 1)]⟩,
   ⟨6907, 2, [(2, 1), (3, 1), (1151, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs1_checked : certScan known1 certs1 = true := by decide +kernel

private def known2 : List ℕ := certs1.map Certificate.p ++ known1

private theorem known2_prime : ∀ q ∈ known2, q.Prime :=
  extendKnown known1_prime certs1_checked

private def certs2 : List Certificate :=
  [⟨7019, 2, [(2, 1), (11, 2), (29, 1)]⟩,
   ⟨7043, 2, [(2, 1), (7, 1), (503, 1)]⟩,
   ⟨7079, 7, [(2, 1), (3539, 1)]⟩,
   ⟨7297, 5, [(2, 7), (3, 1), (19, 1)]⟩,
   ⟨7451, 2, [(2, 1), (5, 2), (149, 1)]⟩,
   ⟨7459, 2, [(2, 1), (3, 1), (11, 1), (113, 1)]⟩,
   ⟨7481, 6, [(2, 3), (5, 1), (11, 1), (17, 1)]⟩,
   ⟨7573, 2, [(2, 2), (3, 1), (631, 1)]⟩,
   ⟨7723, 3, [(2, 1), (3, 3), (11, 1), (13, 1)]⟩,
   ⟨8059, 3, [(2, 1), (3, 1), (17, 1), (79, 1)]⟩,
   ⟨8219, 2, [(2, 1), (7, 1), (587, 1)]⟩,
   ⟨8231, 11, [(2, 1), (5, 1), (823, 1)]⟩,
   ⟨8243, 2, [(2, 1), (13, 1), (317, 1)]⟩,
   ⟨8297, 3, [(2, 3), (17, 1), (61, 1)]⟩,
   ⟨8363, 2, [(2, 1), (37, 1), (113, 1)]⟩,
   ⟨8377, 5, [(2, 3), (3, 1), (349, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs2_checked : certScan known2 certs2 = true := by decide +kernel

private def known3 : List ℕ := certs2.map Certificate.p ++ known2

private theorem known3_prime : ∀ q ∈ known3, q.Prime :=
  extendKnown known2_prime certs2_checked

private def certs3 : List Certificate :=
  [⟨8543, 5, [(2, 1), (4271, 1)]⟩,
   ⟨8597, 2, [(2, 2), (7, 1), (307, 1)]⟩,
   ⟨8627, 2, [(2, 1), (19, 1), (227, 1)]⟩,
   ⟨8737, 5, [(2, 5), (3, 1), (7, 1), (13, 1)]⟩,
   ⟨8753, 3, [(2, 4), (547, 1)]⟩,
   ⟨8779, 11, [(2, 1), (3, 1), (7, 1), (11, 1), (19, 1)]⟩,
   ⟨9011, 2, [(2, 1), (5, 1), (17, 1), (53, 1)]⟩,
   ⟨9029, 2, [(2, 2), (37, 1), (61, 1)]⟩,
   ⟨9041, 3, [(2, 4), (5, 1), (113, 1)]⟩,
   ⟨9133, 6, [(2, 2), (3, 1), (761, 1)]⟩,
   ⟨9157, 6, [(2, 2), (3, 1), (7, 1), (109, 1)]⟩,
   ⟨9283, 2, [(2, 1), (3, 1), (7, 1), (13, 1), (17, 1)]⟩,
   ⟨9521, 3, [(2, 4), (5, 1), (7, 1), (17, 1)]⟩,
   ⟨10313, 3, [(2, 3), (1289, 1)]⟩,
   ⟨11261, 2, [(2, 2), (5, 1), (563, 1)]⟩,
   ⟨11393, 3, [(2, 7), (89, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs3_checked : certScan known3 certs3 = true := by decide +kernel

private def known4 : List ℕ := certs3.map Certificate.p ++ known3

private theorem known4_prime : ∀ q ∈ known4, q.Prime :=
  extendKnown known3_prime certs3_checked

private def certs4 : List Certificate :=
  [⟨11497, 7, [(2, 3), (3, 1), (479, 1)]⟩,
   ⟨11633, 3, [(2, 4), (727, 1)]⟩,
   ⟨11717, 2, [(2, 2), (29, 1), (101, 1)]⟩,
   ⟨11719, 6, [(2, 1), (3, 3), (7, 1), (31, 1)]⟩,
   ⟨11839, 3, [(2, 1), (3, 1), (1973, 1)]⟩,
   ⟨12041, 3, [(2, 3), (5, 1), (7, 1), (43, 1)]⟩,
   ⟨12379, 2, [(2, 1), (3, 1), (2063, 1)]⟩,
   ⟨12589, 2, [(2, 2), (3, 1), (1049, 1)]⟩,
   ⟨12689, 3, [(2, 4), (13, 1), (61, 1)]⟩,
   ⟨13163, 2, [(2, 1), (6581, 1)]⟩,
   ⟨13367, 5, [(2, 1), (41, 1), (163, 1)]⟩,
   ⟨13781, 7, [(2, 2), (5, 1), (13, 1), (53, 1)]⟩,
   ⟨13963, 3, [(2, 1), (3, 1), (13, 1), (179, 1)]⟩,
   ⟨14087, 5, [(2, 1), (7043, 1)]⟩,
   ⟨14533, 2, [(2, 2), (3, 1), (7, 1), (173, 1)]⟩,
   ⟨14591, 11, [(2, 1), (5, 1), (1459, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs4_checked : certScan known4 certs4 = true := by decide +kernel

private def known5 : List ℕ := certs4.map Certificate.p ++ known4

private theorem known5_prime : ∀ q ∈ known5, q.Prime :=
  extendKnown known4_prime certs4_checked

private def certs5 : List Certificate :=
  [⟨15161, 3, [(2, 3), (5, 1), (379, 1)]⟩,
   ⟨15583, 5, [(2, 1), (3, 1), (7, 2), (53, 1)]⟩,
   ⟨15787, 2, [(2, 1), (3, 2), (877, 1)]⟩,
   ⟨16487, 5, [(2, 1), (8243, 1)]⟩,
   ⟨16603, 2, [(2, 1), (3, 1), (2767, 1)]⟩,
   ⟨17033, 3, [(2, 3), (2129, 1)]⟩,
   ⟨17077, 2, [(2, 2), (3, 1), (1423, 1)]⟩,
   ⟨17209, 14, [(2, 3), (3, 2), (239, 1)]⟩,
   ⟨17417, 3, [(2, 3), (7, 1), (311, 1)]⟩,
   ⟨17791, 3, [(2, 1), (3, 1), (5, 1), (593, 1)]⟩,
   ⟨18041, 3, [(2, 3), (5, 1), (11, 1), (41, 1)]⟩,
   ⟨18097, 5, [(2, 4), (3, 1), (13, 1), (29, 1)]⟩,
   ⟨18353, 3, [(2, 4), (31, 1), (37, 1)]⟩,
   ⟨18617, 3, [(2, 3), (13, 1), (179, 1)]⟩,
   ⟨18787, 2, [(2, 1), (3, 1), (31, 1), (101, 1)]⟩,
   ⟨19073, 3, [(2, 7), (149, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs5_checked : certScan known5 certs5 = true := by decide +kernel

private def known6 : List ℕ := certs5.map Certificate.p ++ known5

private theorem known6_prime : ∀ q ∈ known6, q.Prime :=
  extendKnown known5_prime certs5_checked

private def certs6 : List Certificate :=
  [⟨19709, 2, [(2, 2), (13, 1), (379, 1)]⟩,
   ⟨20233, 5, [(2, 3), (3, 2), (281, 1)]⟩,
   ⟨20261, 2, [(2, 2), (5, 1), (1013, 1)]⟩,
   ⟨20369, 3, [(2, 4), (19, 1), (67, 1)]⟩,
   ⟨20431, 3, [(2, 1), (3, 2), (5, 1), (227, 1)]⟩,
   ⟨20627, 2, [(2, 1), (10313, 1)]⟩,
   ⟨21491, 2, [(2, 1), (5, 1), (7, 1), (307, 1)]⟩,
   ⟨21713, 3, [(2, 4), (23, 1), (59, 1)]⟩,
   ⟨21751, 3, [(2, 1), (3, 1), (5, 3), (29, 1)]⟩,
   ⟨22279, 3, [(2, 1), (3, 1), (47, 1), (79, 1)]⟩,
   ⟨22541, 3, [(2, 2), (5, 1), (7, 2), (23, 1)]⟩,
   ⟨22567, 3, [(2, 1), (3, 1), (3761, 1)]⟩,
   ⟨22783, 3, [(2, 1), (3, 1), (3797, 1)]⟩,
   ⟨23417, 3, [(2, 3), (2927, 1)]⟩,
   ⟨24029, 2, [(2, 2), (6007, 1)]⟩,
   ⟨25579, 2, [(2, 1), (3, 2), (7, 2), (29, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs6_checked : certScan known6 certs6 = true := by decide +kernel

private def known7 : List ℕ := certs6.map Certificate.p ++ known6

private theorem known7_prime : ∀ q ∈ known7, q.Prime :=
  extendKnown known6_prime certs6_checked

private def certs7 : List Certificate :=
  [⟨26731, 3, [(2, 1), (3, 5), (5, 1), (11, 1)]⟩,
   ⟨26891, 6, [(2, 1), (5, 1), (2689, 1)]⟩,
   ⟨27739, 3, [(2, 1), (3, 2), (23, 1), (67, 1)]⟩,
   ⟨27893, 2, [(2, 2), (19, 1), (367, 1)]⟩,
   ⟨28393, 15, [(2, 3), (3, 1), (7, 1), (13, 2)]⟩,
   ⟨28921, 11, [(2, 3), (3, 1), (5, 1), (241, 1)]⟩,
   ⟨29443, 2, [(2, 1), (3, 1), (7, 1), (701, 1)]⟩,
   ⟨30211, 2, [(2, 1), (3, 1), (5, 1), (19, 1), (53, 1)]⟩,
   ⟨30323, 2, [(2, 1), (15161, 1)]⟩,
   ⟨30469, 2, [(2, 2), (3, 1), (2539, 1)]⟩,
   ⟨31181, 2, [(2, 2), (5, 1), (1559, 1)]⟩,
   ⟨32159, 7, [(2, 1), (7, 1), (2297, 1)]⟩,
   ⟨32801, 3, [(2, 5), (5, 2), (41, 1)]⟩,
   ⟨32999, 7, [(2, 1), (7, 1), (2357, 1)]⟩,
   ⟨33311, 11, [(2, 1), (5, 1), (3331, 1)]⟩,
   ⟨33547, 2, [(2, 1), (3, 1), (5591, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs7_checked : certScan known7 certs7 = true := by decide +kernel

private def known8 : List ℕ := certs7.map Certificate.p ++ known7

private theorem known8_prime : ∀ q ∈ known8, q.Prime :=
  extendKnown known7_prime certs7_checked

private def certs8 : List Certificate :=
  [⟨33589, 2, [(2, 2), (3, 3), (311, 1)]⟩,
   ⟨34469, 10, [(2, 2), (7, 1), (1231, 1)]⟩,
   ⟨35111, 13, [(2, 1), (5, 1), (3511, 1)]⟩,
   ⟨38053, 5, [(2, 2), (3, 2), (7, 1), (151, 1)]⟩,
   ⟨38653, 2, [(2, 2), (3, 1), (3221, 1)]⟩,
   ⟨39041, 3, [(2, 7), (5, 1), (61, 1)]⟩,
   ⟨40129, 7, [(2, 6), (3, 1), (11, 1), (19, 1)]⟩,
   ⟨40739, 2, [(2, 1), (20369, 1)]⟩,
   ⟨41887, 3, [(2, 1), (3, 2), (13, 1), (179, 1)]⟩,
   ⟨42157, 2, [(2, 2), (3, 2), (1171, 1)]⟩,
   ⟨43427, 2, [(2, 1), (21713, 1)]⟩,
   ⟨45083, 2, [(2, 1), (22541, 1)]⟩,
   ⟨45841, 7, [(2, 4), (3, 1), (5, 1), (191, 1)]⟩,
   ⟨48953, 3, [(2, 3), (29, 1), (211, 1)]⟩,
   ⟨49711, 7, [(2, 1), (3, 1), (5, 1), (1657, 1)]⟩,
   ⟨49783, 3, [(2, 1), (3, 1), (8297, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs8_checked : certScan known8 certs8 = true := by decide +kernel

private def known9 : List ℕ := certs8.map Certificate.p ++ known8

private theorem known9_prime : ∀ q ∈ known9, q.Prime :=
  extendKnown known8_prime certs8_checked

private def certs9 : List Certificate :=
  [⟨55807, 3, [(2, 1), (3, 1), (71, 1), (131, 1)]⟩,
   ⟨56489, 3, [(2, 3), (23, 1), (307, 1)]⟩,
   ⟨57097, 7, [(2, 3), (3, 2), (13, 1), (61, 1)]⟩,
   ⟨57881, 3, [(2, 3), (5, 1), (1447, 1)]⟩,
   ⟨60077, 2, [(2, 2), (23, 1), (653, 1)]⟩,
   ⟨63149, 2, [(2, 2), (15787, 1)]⟩,
   ⟨63347, 2, [(2, 1), (19, 1), (1667, 1)]⟩,
   ⟨64489, 7, [(2, 3), (3, 1), (2687, 1)]⟩,
   ⟨64849, 13, [(2, 4), (3, 1), (7, 1), (193, 1)]⟩,
   ⟨65617, 13, [(2, 4), (3, 1), (1367, 1)]⟩,
   ⟨65699, 2, [(2, 1), (107, 1), (307, 1)]⟩,
   ⟨65809, 11, [(2, 4), (3, 2), (457, 1)]⟩,
   ⟨65827, 2, [(2, 1), (3, 3), (23, 1), (53, 1)]⟩,
   ⟨69653, 2, [(2, 2), (11, 1), (1583, 1)]⟩,
   ⟨74177, 3, [(2, 6), (19, 1), (61, 1)]⟩,
   ⟨75527, 5, [(2, 1), (11, 1), (3433, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs9_checked : certScan known9 certs9 = true := by decide +kernel

private def known10 : List ℕ := certs9.map Certificate.p ++ known9

private theorem known10_prime : ∀ q ∈ known10, q.Prime :=
  extendKnown known9_prime certs9_checked

private def certs10 : List Certificate :=
  [⟨76421, 3, [(2, 2), (5, 1), (3821, 1)]⟩,
   ⟨80231, 7, [(2, 1), (5, 1), (71, 1), (113, 1)]⟩,
   ⟨83071, 14, [(2, 1), (3, 2), (5, 1), (13, 1), (71, 1)]⟩,
   ⟨87547, 2, [(2, 1), (3, 1), (14591, 1)]⟩,
   ⟨89113, 7, [(2, 3), (3, 1), (47, 1), (79, 1)]⟩,
   ⟨93319, 3, [(2, 1), (3, 1), (103, 1), (151, 1)]⟩,
   ⟨94933, 2, [(2, 2), (3, 4), (293, 1)]⟩,
   ⟨97927, 3, [(2, 1), (3, 1), (19, 1), (859, 1)]⟩,
   ⟨98573, 2, [(2, 2), (19, 1), (1297, 1)]⟩,
   ⟨99397, 2, [(2, 2), (3, 2), (11, 1), (251, 1)]⟩,
   ⟨100213, 2, [(2, 2), (3, 1), (7, 1), (1193, 1)]⟩,
   ⟨100549, 2, [(2, 2), (3, 3), (7, 2), (19, 1)]⟩,
   ⟨101513, 3, [(2, 3), (12689, 1)]⟩,
   ⟨102317, 2, [(2, 2), (25579, 1)]⟩,
   ⟨109121, 3, [(2, 6), (5, 1), (11, 1), (31, 1)]⟩,
   ⟨110119, 3, [(2, 1), (3, 1), (18353, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs10_checked : certScan known10 certs10 = true := by decide +kernel

private def known11 : List ℕ := certs10.map Certificate.p ++ known10

private theorem known11_prime : ∀ q ∈ known11, q.Prime :=
  extendKnown known10_prime certs10_checked

private def certs11 : List Certificate :=
  [⟨117529, 7, [(2, 3), (3, 1), (59, 1), (83, 1)]⟩,
   ⟨126719, 13, [(2, 1), (17, 1), (3727, 1)]⟩,
   ⟨130517, 2, [(2, 2), (67, 1), (487, 1)]⟩,
   ⟨131363, 2, [(2, 1), (7, 1), (11, 1), (853, 1)]⟩,
   ⟨134873, 3, [(2, 3), (23, 1), (733, 1)]⟩,
   ⟨152843, 2, [(2, 1), (76421, 1)]⟩,
   ⟨155609, 6, [(2, 3), (53, 1), (367, 1)]⟩,
   ⟨157901, 2, [(2, 2), (5, 2), (1579, 1)]⟩,
   ⟨173249, 3, [(2, 6), (2707, 1)]⟩,
   ⟨177011, 2, [(2, 1), (5, 1), (31, 1), (571, 1)]⟩,
   ⟨178481, 3, [(2, 4), (5, 1), (23, 1), (97, 1)]⟩,
   ⟨197147, 2, [(2, 1), (98573, 1)]⟩,
   ⟨197381, 2, [(2, 2), (5, 1), (71, 1), (139, 1)]⟩,
   ⟨200041, 11, [(2, 3), (3, 1), (5, 1), (1667, 1)]⟩,
   ⟨200183, 5, [(2, 1), (101, 1), (991, 1)]⟩,
   ⟨201049, 11, [(2, 3), (3, 1), (8377, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs11_checked : certScan known11 certs11 = true := by decide +kernel

private def known12 : List ℕ := certs11.map Certificate.p ++ known11

private theorem known12_prime : ∀ q ∈ known12, q.Prime :=
  extendKnown known11_prime certs11_checked

private def certs12 : List Certificate :=
  [⟨216493, 2, [(2, 2), (3, 1), (18041, 1)]⟩,
   ⟨218987, 2, [(2, 1), (223, 1), (491, 1)]⟩,
   ⟨222791, 7, [(2, 1), (5, 1), (22279, 1)]⟩,
   ⟨225683, 2, [(2, 1), (19, 1), (5939, 1)]⟩,
   ⟨234161, 3, [(2, 4), (5, 1), (2927, 1)]⟩,
   ⟨238019, 2, [(2, 1), (11, 1), (31, 1), (349, 1)]⟩,
   ⟨253493, 2, [(2, 2), (127, 1), (499, 1)]⟩,
   ⟨262469, 2, [(2, 2), (65617, 1)]⟩,
   ⟨268721, 3, [(2, 4), (5, 1), (3359, 1)]⟩,
   ⟨286609, 13, [(2, 4), (3, 1), (7, 1), (853, 1)]⟩,
   ⟨288929, 3, [(2, 5), (9029, 1)]⟩,
   ⟨312401, 3, [(2, 4), (5, 2), (11, 1), (71, 1)]⟩,
   ⟨315803, 2, [(2, 1), (157901, 1)]⟩,
   ⟨315851, 2, [(2, 1), (5, 2), (6317, 1)]⟩,
   ⟨323419, 3, [(2, 1), (3, 1), (19, 1), (2837, 1)]⟩,
   ⟨335021, 2, [(2, 2), (5, 1), (7, 1), (2393, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs12_checked : certScan known12 certs12 = true := by decide +kernel

private def known13 : List ℕ := certs12.map Certificate.p ++ known12

private theorem known13_prime : ∀ q ∈ known13, q.Prime :=
  extendKnown known12_prime certs12_checked

private def certs13 : List Certificate :=
  [⟨335213, 2, [(2, 2), (181, 1), (463, 1)]⟩,
   ⟨344189, 2, [(2, 2), (13, 1), (6619, 1)]⟩,
   ⟨345923, 2, [(2, 1), (257, 1), (673, 1)]⟩,
   ⟨347287, 6, [(2, 1), (3, 1), (57881, 1)]⟩,
   ⟨349043, 2, [(2, 1), (61, 1), (2861, 1)]⟩,
   ⟨351749, 2, [(2, 2), (47, 1), (1871, 1)]⟩,
   ⟨397589, 2, [(2, 2), (99397, 1)]⟩,
   ⟨398339, 2, [(2, 1), (151, 1), (1319, 1)]⟩,
   ⟨399131, 2, [(2, 1), (5, 1), (167, 1), (239, 1)]⟩,
   ⟨423403, 5, [(2, 1), (3, 1), (7, 1), (17, 1), (593, 1)]⟩,
   ⟨425317, 6, [(2, 2), (3, 1), (23, 2), (67, 1)]⟩,
   ⟨468323, 2, [(2, 1), (234161, 1)]⟩,
   ⟨524669, 3, [(2, 2), (29, 1), (4523, 1)]⟩,
   ⟨533177, 3, [(2, 3), (7, 1), (9521, 1)]⟩,
   ⟨536717, 2, [(2, 2), (109, 1), (1231, 1)]⟩,
   ⟨612113, 3, [(2, 4), (67, 1), (571, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs13_checked : certScan known13 certs13 = true := by decide +kernel

private def known14 : List ℕ := certs13.map Certificate.p ++ known13

private theorem known14_prime : ∀ q ∈ known14, q.Prime :=
  extendKnown known13_prime certs13_checked

private def certs14 : List Certificate :=
  [⟨620413, 2, [(2, 2), (3, 1), (13, 1), (41, 1), (97, 1)]⟩,
   ⟨624803, 2, [(2, 1), (312401, 1)]⟩,
   ⟨633427, 3, [(2, 1), (3, 1), (193, 1), (547, 1)]⟩,
   ⟨640247, 5, [(2, 1), (157, 1), (2039, 1)]⟩,
   ⟨692771, 2, [(2, 1), (5, 1), (13, 1), (73, 2)]⟩,
   ⟨703499, 2, [(2, 1), (351749, 1)]⟩,
   ⟨798263, 5, [(2, 1), (399131, 1)]⟩,
   ⟨808267, 2, [(2, 1), (3, 1), (23, 1), (5857, 1)]⟩,
   ⟨845909, 2, [(2, 2), (7, 1), (30211, 1)]⟩,
   ⟨868459, 7, [(2, 1), (3, 1), (53, 1), (2731, 1)]⟩,
   ⟨936647, 5, [(2, 1), (468323, 1)]⟩,
   ⟨944161, 19, [(2, 5), (3, 1), (5, 1), (7, 1), (281, 1)]⟩,
   ⟨975433, 5, [(2, 3), (3, 1), (97, 1), (419, 1)]⟩,
   ⟨998839, 3, [(2, 1), (3, 3), (53, 1), (349, 1)]⟩,
   ⟨1041221, 2, [(2, 2), (5, 1), (79, 1), (659, 1)]⟩,
   ⟨1048991, 11, [(2, 1), (5, 1), (19, 1), (5521, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs14_checked : certScan known14 certs14 = true := by decide +kernel

private def known15 : List ℕ := certs14.map Certificate.p ++ known14

private theorem known15_prime : ∀ q ∈ known15, q.Prime :=
  extendKnown known14_prime certs14_checked

private def certs15 : List Certificate :=
  [⟨1058591, 14, [(2, 1), (5, 1), (13, 1), (17, 1), (479, 1)]⟩,
   ⟨1105427, 2, [(2, 1), (7, 1), (23, 1), (3433, 1)]⟩,
   ⟨1191719, 7, [(2, 1), (11, 1), (19, 1), (2851, 1)]⟩,
   ⟨1265041, 11, [(2, 4), (3, 2), (5, 1), (7, 1), (251, 1)]⟩,
   ⟨1381979, 6, [(2, 1), (13, 1), (23, 1), (2311, 1)]⟩,
   ⟨1389149, 2, [(2, 2), (347287, 1)]⟩,
   ⟨1441849, 11, [(2, 3), (3, 1), (60077, 1)]⟩,
   ⟨1576777, 10, [(2, 3), (3, 1), (65699, 1)]⟩,
   ⟨1596527, 5, [(2, 1), (798263, 1)]⟩,
   ⟨1627309, 2, [(2, 2), (3, 2), (17, 1), (2659, 1)]⟩,
   ⟨1647097, 35, [(2, 3), (3, 1), (11, 1), (17, 1), (367, 1)]⟩,
   ⟨1701269, 2, [(2, 2), (425317, 1)]⟩,
   ⟨1782329, 3, [(2, 3), (222791, 1)]⟩,
   ⟨1789597, 2, [(2, 2), (3, 2), (49711, 1)]⟩,
   ⟨1941763, 2, [(2, 1), (3, 1), (19, 1), (17033, 1)]⟩,
   ⟨2012189, 2, [(2, 2), (17, 1), (127, 1), (233, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs15_checked : certScan known15 certs15 = true := by decide +kernel

private def known16 : List ℕ := certs15.map Certificate.p ++ known15

private theorem known16_prime : ∀ q ∈ known16, q.Prime :=
  extendKnown known15_prime certs15_checked

private def certs16 : List Certificate :=
  [⟨2097611, 2, [(2, 1), (5, 1), (47, 1), (4463, 1)]⟩,
   ⟨2101129, 17, [(2, 3), (3, 1), (87547, 1)]⟩,
   ⟨2115077, 2, [(2, 2), (617, 1), (857, 1)]⟩,
   ⟨2150567, 5, [(2, 1), (11, 1), (67, 1), (1459, 1)]⟩,
   ⟨2247389, 2, [(2, 2), (11, 1), (13, 1), (3929, 1)]⟩,
   ⟨2273443, 19, [(2, 1), (3, 1), (149, 1), (2543, 1)]⟩,
   ⟨2317327, 3, [(2, 1), (3, 1), (11, 1), (35111, 1)]⟩,
   ⟨2326633, 10, [(2, 3), (3, 1), (7, 1), (11, 1), (1259, 1)]⟩,
   ⟨2427961, 11, [(2, 3), (3, 1), (5, 1), (20233, 1)]⟩,
   ⟨2549597, 2, [(2, 2), (7, 1), (23, 1), (37, 1), (107, 1)]⟩,
   ⟨2562629, 2, [(2, 2), (43, 1), (47, 1), (317, 1)]⟩,
   ⟨2572529, 3, [(2, 4), (7, 1), (103, 1), (223, 1)]⟩,
   ⟨2722729, 19, [(2, 3), (3, 1), (41, 1), (2767, 1)]⟩,
   ⟨3475421, 2, [(2, 2), (5, 1), (13, 1), (13367, 1)]⟩,
   ⟨3612659, 2, [(2, 1), (7, 1), (83, 1), (3109, 1)]⟩,
   ⟨3824497, 5, [(2, 4), (3, 4), (13, 1), (227, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs16_checked : certScan known16 certs16 = true := by decide +kernel

private def known17 : List ℕ := certs16.map Certificate.p ++ known16

private theorem known17_prime : ∀ q ∈ known17, q.Prime :=
  extendKnown known16_prime certs16_checked

private def certs17 : List Certificate :=
  [⟨3938731, 10, [(2, 1), (3, 1), (5, 1), (17, 1), (7723, 1)]⟩,
   ⟨3942941, 2, [(2, 2), (5, 1), (197147, 1)]⟩,
   ⟨4031089, 7, [(2, 4), (3, 1), (137, 1), (613, 1)]⟩,
   ⟨4194793, 13, [(2, 3), (3, 2), (7, 2), (29, 1), (41, 1)]⟩,
   ⟨4208947, 7, [(2, 1), (3, 1), (7, 1), (100213, 1)]⟩,
   ⟨4351027, 2, [(2, 1), (3, 1), (83, 1), (8737, 1)]⟩,
   ⟨4785733, 2, [(2, 2), (3, 2), (7, 2), (2713, 1)]⟩,
   ⟨4834897, 5, [(2, 4), (3, 1), (11, 1), (9157, 1)]⟩,
   ⟨5324833, 10, [(2, 5), (3, 3), (6163, 1)]⟩,
   ⟨5344139, 2, [(2, 1), (1601, 1), (1669, 1)]⟩,
   ⟨6048659, 2, [(2, 1), (7, 2), (11, 1), (31, 1), (181, 1)]⟩,
   ⟨6150961, 21, [(2, 4), (3, 2), (5, 1), (8543, 1)]⟩,
   ⟨6216029, 2, [(2, 2), (7, 1), (13, 1), (17077, 1)]⟩,
   ⟨6950843, 2, [(2, 1), (3475421, 1)]⟩,
   ⟨7243111, 3, [(2, 1), (3, 2), (5, 1), (7, 1), (11497, 1)]⟩,
   ⟨7482157, 2, [(2, 2), (3, 1), (11, 2), (5153, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs17_checked : certScan known17 certs17 = true := by decide +kernel

private def known18 : List ℕ := certs17.map Certificate.p ++ known17

private theorem known18_prime : ∀ q ∈ known18, q.Prime :=
  extendKnown known17_prime certs17_checked

private def certs18 : List Certificate :=
  [⟨7861957, 2, [(2, 2), (3, 1), (17, 2), (2267, 1)]⟩,
   ⟨7906541, 2, [(2, 2), (5, 1), (53, 1), (7459, 1)]⟩,
   ⟨7966781, 2, [(2, 2), (5, 1), (398339, 1)]⟩,
   ⟨8389141, 2, [(2, 2), (3, 1), (5, 1), (89, 1), (1571, 1)]⟩,
   ⟨9000703, 3, [(2, 1), (3, 2), (673, 1), (743, 1)]⟩,
   ⟨9673351, 3, [(2, 1), (3, 1), (5, 2), (64489, 1)]⟩,
   ⟨9865633, 11, [(2, 5), (3, 1), (7, 1), (53, 1), (277, 1)]⟩,
   ⟨10609153, 5, [(2, 9), (3, 1), (6907, 1)]⟩,
   ⟨10669537, 5, [(2, 5), (3, 3), (53, 1), (233, 1)]⟩,
   ⟨10850989, 11, [(2, 2), (3, 1), (29, 1), (31181, 1)]⟩,
   ⟨11986069, 10, [(2, 2), (3, 1), (998839, 1)]⟩,
   ⟨12111217, 11, [(2, 4), (3, 1), (13, 2), (1493, 1)]⟩,
   ⟨12690463, 3, [(2, 1), (3, 1), (2115077, 1)]⟩,
   ⟨13339531, 15, [(2, 1), (3, 2), (5, 1), (103, 1), (1439, 1)]⟩,
   ⟨13398617, 3, [(2, 3), (7, 1), (11, 1), (21751, 1)]⟩,
   ⟨13855421, 2, [(2, 2), (5, 1), (692771, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs18_checked : certScan known18 certs18 = true := by decide +kernel

private def known19 : List ℕ := certs18.map Certificate.p ++ known18

private theorem known19_prime : ∀ q ∈ known19, q.Prime :=
  extendKnown known18_prime certs18_checked

private def certs19 : List Certificate :=
  [⟨13896989, 2, [(2, 2), (7, 4), (1447, 1)]⟩,
   ⟨13954643, 2, [(2, 1), (13, 1), (536717, 1)]⟩,
   ⟨14352307, 2, [(2, 1), (3, 1), (139, 1), (17209, 1)]⟩,
   ⟨15014863, 3, [(2, 1), (3, 3), (101, 1), (2753, 1)]⟩,
   ⟨15263431, 7, [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (5591, 1)]⟩,
   ⟨16777807, 3, [(2, 1), (3, 1), (61, 1), (45841, 1)]⟩,
   ⟨16797953, 3, [(2, 8), (65617, 1)]⟩,
   ⟨17663263, 13, [(2, 1), (3, 1), (29, 1), (101513, 1)]⟩,
   ⟨18318101, 10, [(2, 2), (5, 2), (83, 1), (2207, 1)]⟩,
   ⟨21701689, 19, [(2, 3), (3, 1), (103, 1), (8779, 1)]⟩,
   ⟨22022309, 3, [(2, 2), (7, 1), (11, 1), (127, 1), (563, 1)]⟩,
   ⟨23216041, 33, [(2, 3), (3, 2), (5, 1), (64489, 1)]⟩,
   ⟨23245283, 2, [(2, 1), (419, 1), (27739, 1)]⟩,
   ⟨24048229, 10, [(2, 2), (3, 1), (659, 1), (3041, 1)]⟩,
   ⟨24248011, 2, [(2, 1), (3, 1), (5, 1), (808267, 1)]⟩,
   ⟨27737789, 3, [(2, 2), (13, 1), (59, 1), (9041, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs19_checked : certScan known19 certs19 = true := by decide +kernel

private def known20 : List ℕ := certs19.map Certificate.p ++ known19

private theorem known20_prime : ∀ q ∈ known20, q.Prime :=
  extendKnown known19_prime certs19_checked

private def certs20 : List Certificate :=
  [⟨29033171, 2, [(2, 1), (5, 1), (43, 1), (251, 1), (269, 1)]⟩,
   ⟨30578029, 2, [(2, 2), (3, 1), (13, 1), (31, 1), (6323, 1)]⟩,
   ⟨33554467, 2, [(2, 1), (3, 3), (11, 1), (56489, 1)]⟩,
   ⟨33554771, 2, [(2, 1), (5, 1), (17, 1), (197381, 1)]⟩,
   ⟨33555061, 6, [(2, 2), (3, 4), (5, 1), (7, 1), (11, 1), (269, 1)]⟩,
   ⟨35538557, 2, [(2, 2), (293, 1), (30323, 1)]⟩,
   ⟨43050859, 2, [(2, 1), (3, 1), (109, 1), (65827, 1)]⟩,
   ⟨43351909, 6, [(2, 2), (3, 1), (3612659, 1)]⟩,
   ⟨43459133, 2, [(2, 2), (83, 1), (223, 1), (587, 1)]⟩,
   ⟨44739313, 5, [(2, 4), (3, 1), (521, 1), (1789, 1)]⟩,
   ⟨44745647, 5, [(2, 1), (11, 1), (19, 1), (167, 1), (641, 1)]⟩,
   ⟨45136601, 7, [(2, 3), (5, 2), (225683, 1)]⟩,
   ⟨48989177, 3, [(2, 3), (31, 1), (251, 1), (787, 1)]⟩,
   ⟨52058927, 5, [(2, 1), (37, 1), (703499, 1)]⟩,
   ⟨59964731, 2, [(2, 1), (5, 1), (7, 2), (53, 1), (2309, 1)]⟩,
   ⟨61466183, 5, [(2, 1), (1279, 1), (24029, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs20_checked : certScan known20 certs20 = true := by decide +kernel

private def known21 : List ℕ := certs20.map Certificate.p ++ known20

private theorem known21_prime : ∀ q ∈ known21, q.Prime :=
  extendKnown known20_prime certs20_checked

private def certs21 : List Certificate :=
  [⟨67109543, 5, [(2, 1), (33554771, 1)]⟩,
   ⟨67137449, 3, [(2, 3), (7, 3), (43, 1), (569, 1)]⟩,
   ⟨69519811, 2, [(2, 1), (3, 1), (5, 1), (2317327, 1)]⟩,
   ⟨71720641, 14, [(2, 6), (3, 4), (5, 1), (2767, 1)]⟩,
   ⟨72667303, 6, [(2, 1), (3, 1), (12111217, 1)]⟩,
   ⟨73575457, 10, [(2, 5), (3, 1), (17, 1), (45083, 1)]⟩,
   ⟨78211681, 13, [(2, 5), (3, 1), (5, 1), (127, 1), (1283, 1)]⟩,
   ⟨98211593, 3, [(2, 3), (101, 1), (197, 1), (617, 1)]⟩,
   ⟨101974363, 2, [(2, 1), (3, 1), (7, 1), (2427961, 1)]⟩,
   ⟨103512979, 2, [(2, 1), (3, 4), (73, 1), (8753, 1)]⟩,
   ⟨115099717, 2, [(2, 2), (3, 1), (421, 1), (22783, 1)]⟩,
   ⟨126059603, 2, [(2, 1), (3823, 1), (16487, 1)]⟩,
   ⟨129145097, 3, [(2, 3), (37, 1), (47, 1), (9283, 1)]⟩,
   ⟨134218459, 7, [(2, 1), (3, 4), (11, 1), (109, 1), (691, 1)]⟩,
   ⟨145488067, 2, [(2, 1), (3, 1), (24248011, 1)]⟩,
   ⟨149690623, 6, [(2, 1), (3, 1), (79, 1), (315803, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs21_checked : certScan known21 certs21 = true := by decide +kernel

private def known22 : List ℕ := certs21.map Certificate.p ++ known21

private theorem known22_prime : ∀ q ∈ known22, q.Prime :=
  extendKnown known21_prime certs21_checked

private def certs22 : List Certificate :=
  [⟨152634311, 7, [(2, 1), (5, 1), (15263431, 1)]⟩,
   ⟨159441943, 5, [(2, 1), (3, 1), (11, 2), (29, 1), (7573, 1)]⟩,
   ⟨160506193, 15, [(2, 4), (3, 1), (7, 1), (11, 1), (43427, 1)]⟩,
   ⟨177264463, 3, [(2, 1), (3, 1), (1549, 1), (19073, 1)]⟩,
   ⟨178959701, 2, [(2, 2), (5, 2), (1789597, 1)]⟩,
   ⟨188822201, 3, [(2, 3), (5, 2), (7, 1), (134873, 1)]⟩,
   ⟨209932759, 6, [(2, 1), (3, 2), (7, 2), (238019, 1)]⟩,
   ⟨244389493, 2, [(2, 2), (3, 2), (31, 1), (218987, 1)]⟩,
   ⟨256954931, 2, [(2, 1), (5, 1), (4051, 1), (6343, 1)]⟩,
   ⟨259646713, 5, [(2, 3), (3, 1), (13, 1), (17, 1), (48953, 1)]⟩,
   ⟨264337153, 5, [(2, 8), (3, 1), (344189, 1)]⟩,
   ⟨266140997, 2, [(2, 2), (11, 1), (6048659, 1)]⟩,
   ⟨268436249, 3, [(2, 3), (97, 1), (345923, 1)]⟩,
   ⟨268473883, 2, [(2, 1), (3, 1), (44745647, 1)]⟩,
   ⟨271487287, 5, [(2, 1), (3, 2), (7, 1), (97, 2), (229, 1)]⟩,
   ⟨290023681, 7, [(2, 8), (3, 1), (5, 1), (75527, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs22_checked : certScan known22 certs22 = true := by decide +kernel

private def known23 : List ℕ := certs22.map Certificate.p ++ known22

private theorem known23_prime : ∀ q ∈ known23, q.Prime :=
  extendKnown known22_prime certs22_checked

private def certs23 : List Certificate :=
  [⟨292475251, 12, [(2, 1), (3, 2), (5, 3), (43, 1), (3023, 1)]⟩,
   ⟨306023903, 5, [(2, 1), (17, 1), (9000703, 1)]⟩,
   ⟨357919403, 2, [(2, 1), (178959701, 1)]⟩,
   ⟨364568629, 7, [(2, 2), (3, 1), (29, 1), (313, 1), (3347, 1)]⟩,
   ⟨379054121, 3, [(2, 3), (5, 1), (2423, 1), (3911, 1)]⟩,
   ⟨385832719, 3, [(2, 1), (3, 2), (2347, 1), (9133, 1)]⟩,
   ⟨387426323, 2, [(2, 1), (229, 1), (845909, 1)]⟩,
   ⟨401654849, 3, [(2, 6), (7, 1), (31, 1), (28921, 1)]⟩,
   ⟨428978311, 3, [(2, 1), (3, 1), (5, 1), (31, 1), (101, 1), (4567, 1)]⟩,
   ⟨529123237, 5, [(2, 2), (3, 1), (37, 1), (1191719, 1)]⟩,
   ⟨536871757, 2, [(2, 2), (3, 1), (44739313, 1)]⟩,
   ⟨603651463, 3, [(2, 1), (3, 1), (1129, 1), (89113, 1)]⟩,
   ⟨624125279, 7, [(2, 1), (7, 1), (601, 1), (74177, 1)]⟩,
   ⟨701409487, 5, [(2, 1), (3, 1), (29, 1), (4031089, 1)]⟩,
   ⟨774841019, 2, [(2, 1), (7, 2), (7906541, 1)]⟩,
   ⟨953816203, 7, [(2, 1), (3, 3), (17663263, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs23_checked : certScan known23 certs23 = true := by decide +kernel

private def known24 : List ℕ := certs23.map Certificate.p ++ known23

private theorem known24_prime : ∀ q ∈ known24, q.Prime :=
  extendKnown known23_prime certs23_checked

private def certs24 : List Certificate :=
  [⟨1033157731, 7, [(2, 1), (3, 1), (5, 1), (11, 1), (173, 1), (18097, 1)]⟩,
   ⟨1063529303, 5, [(2, 1), (11, 1), (439, 1), (110119, 1)]⟩,
   ⟨1073742731, 2, [(2, 1), (5, 1), (47, 1), (701, 1), (3259, 1)]⟩,
   ⟨1073792479, 6, [(2, 1), (3, 1), (11, 2), (73, 1), (20261, 1)]⟩,
   ⟨1131169327, 5, [(2, 1), (3, 1), (7, 1), (541, 1), (49783, 1)]⟩,
   ⟨1162268329, 7, [(2, 3), (3, 1), (13, 1), (41, 1), (43, 1), (2113, 1)]⟩,
   ⟨1173741839, 7, [(2, 1), (149, 1), (3938731, 1)]⟩,
   ⟨1221074489, 3, [(2, 3), (152634311, 1)]⟩,
   ⟨1548896341, 2, [(2, 2), (3, 1), (5, 1), (19, 1), (443, 1), (3067, 1)]⟩,
   ⟨1693301749, 2, [(2, 2), (3, 1), (11719, 1), (12041, 1)]⟩,
   ⟨1996813981, 11, [(2, 2), (3, 2), (5, 1), (7, 1), (41, 1), (38653, 1)]⟩,
   ⟨2147484611, 2, [(2, 1), (5, 1), (641, 1), (335021, 1)]⟩,
   ⟨2179768333, 2, [(2, 2), (3, 1), (7, 2), (269, 1), (13781, 1)]⟩,
   ⟨2714872871, 7, [(2, 1), (5, 1), (271487287, 1)]⟩,
   ⟨2736021331, 3, [(2, 1), (3, 2), (5, 1), (7, 2), (620413, 1)]⟩,
   ⟨2886229033, 10, [(2, 3), (3, 1), (73, 2), (22567, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs24_checked : certScan known24 certs24 = true := by decide +kernel

private def known25 : List ℕ := certs24.map Certificate.p ++ known24

private theorem known25_prime : ∀ q ∈ known25, q.Prime :=
  extendKnown known24_prime certs24_checked

private def certs25 : List Certificate :=
  [⟨2974759771, 2, [(2, 1), (3, 1), (5, 1), (6823, 1), (14533, 1)]⟩,
   ⟨3174739423, 3, [(2, 1), (3, 1), (529123237, 1)]⟩,
   ⟨3486792451, 3, [(2, 1), (3, 1), (5, 2), (23245283, 1)]⟩,
   ⟨3973372883, 2, [(2, 1), (29, 1), (107, 1), (640247, 1)]⟩,
   ⟨4294968329, 3, [(2, 3), (7, 1), (97, 1), (761, 1), (1039, 1)]⟩,
   ⟨4295032837, 2, [(2, 2), (3, 1), (357919403, 1)]⟩,
   ⟨4486784417, 3, [(2, 5), (29, 1), (4834897, 1)]⟩,
   ⟨4983549323, 2, [(2, 1), (103, 1), (3919, 1), (6173, 1)]⟩,
   ⟨6104053453, 2, [(2, 2), (3, 1), (7, 1), (72667303, 1)]⟩,
   ⟨6381175819, 2, [(2, 1), (3, 1), (1063529303, 1)]⟩,
   ⟨8442201601, 13, [(2, 9), (3, 2), (5, 2), (7, 1), (19, 2), (29, 1)]⟩,
   ⟨8589935171, 2, [(2, 1), (5, 1), (37, 1), (23216041, 1)]⟩,
   ⟨8589935689, 7, [(2, 3), (3, 1), (37, 1), (9673351, 1)]⟩,
   ⟨8804293501, 2, [(2, 2), (3, 1), (5, 3), (337, 1), (17417, 1)]⟩,
   ⟨10113357887, 5, [(2, 1), (19, 1), (266140997, 1)]⟩,
   ⟨10460362483, 3, [(2, 1), (3, 2), (2903, 1), (200183, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs25_checked : certScan known25 certs25 = true := by decide +kernel

private def known26 : List ℕ := certs25.map Certificate.p ++ known25

private theorem known26_prime : ∀ q ∈ known26, q.Prime :=
  extendKnown known25_prime certs25_checked

private def certs26 : List Certificate :=
  [⟨13065520841, 3, [(2, 3), (5, 1), (41, 1), (7966781, 1)]⟩,
   ⟨13877119049, 3, [(2, 3), (13, 1), (2113, 1), (63149, 1)]⟩,
   ⟨14096302931, 2, [(2, 1), (5, 1), (17, 1), (103, 1), (263, 1), (3061, 1)]⟩,
   ⟨17179870343, 5, [(2, 1), (8589935171, 1)]⟩,
   ⟨17179952711, 11, [(2, 1), (5, 1), (130517, 1), (13163, 1)]⟩,
   ⟨17848558627, 2, [(2, 1), (3, 1), (2974759771, 1)]⟩,
   ⟨20000000089, 19, [(2, 3), (3, 3), (67, 1), (1381979, 1)]⟩,
   ⟨22906492309, 2, [(2, 2), (3, 3), (7, 1), (17, 1), (1782329, 1)]⟩,
   ⟨22906492369, 7, [(2, 4), (3, 1), (11393, 1), (41887, 1)]⟩,
   ⟨25218733219, 2, [(2, 1), (3, 1), (7, 1), (157, 1), (3824497, 1)]⟩,
   ⟨25524703277, 2, [(2, 2), (6381175819, 1)]⟩,
   ⟨29901295939, 2, [(2, 1), (3, 1), (4983549323, 1)]⟩,
   ⟨30518337533, 2, [(2, 2), (109, 1), (3257, 1), (21491, 1)]⟩,
   ⟨31381070291, 2, [(2, 1), (5, 1), (31, 1), (149, 1), (307, 1), (2213, 1)]⟩,
   ⟨32083596317, 2, [(2, 2), (631, 1), (1811, 1), (7019, 1)]⟩,
   ⟨32821243057, 10, [(2, 4), (3, 2), (7, 1), (31, 1), (431, 1), (2437, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs26_checked : certScan known26 certs26 = true := by decide +kernel

private def known27 : List ℕ := certs26.map Certificate.p ++ known26

private theorem known27_prime : ∀ q ∈ known27, q.Prime :=
  extendKnown known26_prime certs26_checked

private def certs27 : List Certificate :=
  [⟨33739007317, 2, [(2, 2), (3, 1), (7, 1), (401654849, 1)]⟩,
   ⟨34359739651, 10, [(2, 1), (3, 3), (5, 2), (19, 1), (223, 1), (6007, 1)]⟩,
   ⟨42086569489, 11, [(2, 4), (3, 1), (26731, 1), (32801, 1)]⟩,
   ⟨55934561027, 2, [(2, 1), (41, 1), (173, 1), (3942941, 1)]⟩,
   ⟨68719478059, 3, [(2, 1), (3, 6), (7, 1), (11, 1), (612113, 1)]⟩,
   ⟨68719581727, 5, [(2, 1), (3, 1), (191, 1), (59964731, 1)]⟩,
   ⟨69149458507, 2, [(2, 1), (3, 1), (43, 1), (4231, 1), (63347, 1)]⟩,
   ⟨73478015629, 2, [(2, 2), (3, 1), (457, 1), (13398617, 1)]⟩,
   ⟨78371693633, 3, [(2, 6), (197, 1), (6216029, 1)]⟩,
   ⟨94143191011, 2, [(2, 1), (3, 1), (5, 1), (11, 1), (19, 1), (15014863, 1)]⟩,
   ⟨96951758977, 5, [(2, 7), (3, 5), (31, 1), (100549, 1)]⟩,
   ⟨125937424621, 2, [(2, 2), (3, 4), (5, 1), (7, 1), (199, 1), (55807, 1)]⟩,
   ⟨131284972229, 2, [(2, 2), (32821243057, 1)]⟩,
   ⟨137438954867, 2, [(2, 1), (431, 1), (159441943, 1)]⟩,
   ⟨152588939221, 2, [(2, 2), (3, 2), (5, 1), (61, 1), (13896989, 1)]⟩,
   ⟨188136960173, 2, [(2, 2), (7, 1), (33589, 1), (200041, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs27_checked : certScan known27 certs27 = true := by decide +kernel

private def known28 : List ℕ := certs27.map Certificate.p ++ known27

private theorem known28_prime : ∀ q ∈ known28, q.Prime :=
  extendKnown known27_prime certs27_checked

private def certs28 : List Certificate :=
  [⟨253574202041, 3, [(2, 3), (5, 1), (155609, 1), (40739, 1)]⟩,
   ⟨255529305571, 10, [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (43, 1), (2572529, 1)]⟩,
   ⟨274877908429, 2, [(2, 2), (3, 1), (22906492369, 1)]⟩,
   ⟨274878037279, 6, [(2, 1), (3, 2), (13, 3), (6950843, 1)]⟩,
   ⟨282429550309, 2, [(2, 2), (3, 1), (61, 1), (385832719, 1)]⟩,
   ⟨287589316837, 5, [(2, 2), (3, 1), (14087, 1), (1701269, 1)]⟩,
   ⟨379542497881, 19, [(2, 3), (3, 1), (5, 1), (7, 1), (13, 1), (5669, 1), (6131, 1)]⟩,
   ⟨470196375223, 3, [(2, 1), (3, 1), (7, 1), (8059, 1), (1389149, 1)]⟩,
   ⟨549755815417, 11, [(2, 3), (3, 1), (22906492309, 1)]⟩,
   ⟨550571544613, 5, [(2, 2), (3, 2), (23, 1), (101, 1), (191, 1), (34469, 1)]⟩,
   ⟨559520596099, 2, [(2, 1), (3, 2), (43, 1), (47, 1), (2441, 1), (6301, 1)]⟩,
   ⟨564222786077, 2, [(2, 2), (2029, 1), (69519811, 1)]⟩,
   ⟨570623341439, 7, [(2, 1), (43, 1), (64849, 1), (102317, 1)]⟩,
   ⟨678328486361, 3, [(2, 3), (5, 1), (7, 1), (1153, 1), (2101129, 1)]⟩,
   ⟨762940872997, 2, [(2, 2), (3, 1), (2887, 1), (22022309, 1)]⟩,
   ⟨847288625077, 2, [(2, 2), (3, 4), (241, 1), (10850989, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs28_checked : certScan known28 certs28 = true := by decide +kernel

private def known29 : List ℕ := certs28.map Certificate.p ++ known28

private theorem known29_prime : ∀ q ∈ known29, q.Prime :=
  extendKnown known28_prime certs28_checked

private def certs29 : List Certificate :=
  [⟨911245118743, 5, [(2, 1), (3, 2), (7, 2), (1033157731, 1)]⟩,
   ⟨1061917364227, 2, [(2, 1), (3, 1), (31, 2), (151, 1), (521, 1), (2341, 1)]⟩,
   ⟨1099511629409, 3, [(2, 5), (467, 1), (73575457, 1)]⟩,
   ⟨1099511787823, 7, [(2, 1), (3, 1), (7, 2), (37, 1), (47, 1), (2150567, 1)]⟩,
   ⟨1276235163851, 2, [(2, 1), (5, 2), (25524703277, 1)]⟩,
   ⟨2106947194091, 2, [(2, 1), (5, 1), (73, 1), (2886229033, 1)]⟩,
   ⟨2199023257237, 2, [(2, 2), (3, 1), (13, 1), (14096302931, 1)]⟩,
   ⟨2541865845973, 6, [(2, 2), (3, 1), (1009, 1), (209932759, 1)]⟩,
   ⟨2552470327703, 5, [(2, 1), (1276235163851, 1)]⟩,
   ⟨2821126684697, 3, [(2, 3), (1871, 1), (3301, 1), (57097, 1)]⟩,
   ⟨3814699155199, 3, [(2, 1), (3, 1), (31, 1), (599, 1), (877, 1), (39041, 1)]⟩,
   ⟨3837375901531, 3, [(2, 1), (3, 4), (5, 1), (197, 1), (24048229, 1)]⟩,
   ⟨3881436747431, 17, [(2, 1), (5, 1), (11, 1), (27893, 1), (1265041, 1)]⟩,
   ⟨4013809511749, 6, [(2, 2), (3, 1), (1093, 1), (306023903, 1)]⟩,
   ⟨4147864790171, 6, [(2, 1), (5, 1), (2851, 1), (145488067, 1)]⟩,
   ⟨4213894388183, 5, [(2, 1), (2106947194091, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs29_checked : certScan known29 certs29 = true := by decide +kernel

private def known30 : List ℕ := certs29.map Certificate.p ++ known29

private theorem known30_prime : ∀ q ∈ known30, q.Prime :=
  extendKnown known29_prime certs29_checked

private def certs30 : List Certificate :=
  [⟨4398046512901, 6, [(2, 2), (3, 1), (5, 2), (97, 1), (433, 1), (349043, 1)]⟩,
   ⟨4398046705693, 6, [(2, 2), (3, 2), (647, 1), (188822201, 1)]⟩,
   ⟨4399522300249, 11, [(2, 3), (3, 1), (67, 1), (2736021331, 1)]⟩,
   ⟨4747732369319, 7, [(2, 1), (67, 1), (2539, 1), (13954643, 1)]⟩,
   ⟨5176551295829, 2, [(2, 2), (11, 2), (109, 1), (1223, 1), (80231, 1)]⟩,
   ⟨7036874445751, 3, [(2, 1), (3, 1), (5, 3), (4127, 1), (2273443, 1)]⟩,
   ⟨7580126139323, 2, [(2, 1), (11, 1), (1327, 1), (259646713, 1)]⟩,
   ⟨7625597504677, 2, [(2, 2), (3, 1), (71, 2), (126059603, 1)]⟩,
   ⟨7818749355787, 2, [(2, 1), (3, 1), (12589, 1), (103512979, 1)]⟩,
   ⟨8796093024067, 2, [(2, 1), (3, 1), (29, 1), (53, 1), (953816203, 1)]⟩,
   ⟨10137858491857, 5, [(2, 4), (3, 1), (17, 1), (47, 1), (264337153, 1)]⟩,
   ⟨16926683582311, 6, [(2, 1), (3, 1), (5, 1), (564222786077, 1)]⟩,
   ⟨17592186046403, 2, [(2, 1), (11, 1), (19, 1), (42086569489, 1)]⟩,
   ⟨17592186278687, 5, [(2, 1), (67, 1), (131284972229, 1)]⟩,
   ⟨17832200896513, 19, [(2, 25), (3, 12)]⟩,
   ⟨19073488804247, 5, [(2, 1), (41, 1), (2281, 1), (101974363, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs30_checked : certScan known30 certs30 = true := by decide +kernel

private def known31 : List ℕ := certs30.map Certificate.p ++ known30

private theorem known31_prime : ∀ q ∈ known31, q.Prime :=
  extendKnown known30_prime certs30_checked

private def certs31 : List Certificate :=
  [⟨20191673772817, 5, [(2, 4), (3, 1), (7, 1), (13, 1), (17, 1), (61, 1), (157, 1), (28393, 1)]⟩,
   ⟨21995605167799, 6, [(2, 1), (3, 1), (383, 1), (4259, 1), (2247389, 1)]⟩,
   ⟨22876792476919, 3, [(2, 1), (3, 1), (83, 1), (8627, 1), (5324833, 1)]⟩,
   ⟨22897453501807, 6, [(2, 1), (3, 1), (13, 1), (17, 1), (19, 1), (59, 1), (479, 1), (32159, 1)]⟩,
   ⟨33114805727099, 2, [(2, 1), (557, 1), (26891, 1), (1105427, 1)]⟩,
   ⟨33233199005101, 6, [(2, 2), (3, 1), (5, 2), (2549, 1), (43459133, 1)]⟩,
   ⟨35184372090863, 5, [(2, 1), (152843, 1), (115099717, 1)]⟩,
   ⟨35184908959751, 11, [(2, 1), (5, 3), (11, 1), (29, 1), (47, 1), (113, 1), (83071, 1)]⟩,
   ⟨35186934979463, 7, [(2, 1), (7, 1), (4027, 1), (624125279, 1)]⟩,
   ⟨36314872538033, 5, [(2, 4), (11, 1), (61, 1), (467, 1), (7243111, 1)]⟩,
   ⟨38373759015311, 11, [(2, 1), (5, 1), (3837375901531, 1)]⟩,
   ⟨46912496123203, 2, [(2, 1), (3, 1), (20627, 1), (379054121, 1)]⟩,
   ⟨61917232434049, 14, [(2, 7), (3, 2), (89, 1), (383, 1), (1576777, 1)]⟩,
   ⟨65442944121647, 5, [(2, 1), (7, 1), (13, 1), (29, 1), (47, 1), (787, 1), (335213, 1)]⟩,
   ⟨68630377389389, 2, [(2, 2), (936647, 1), (18318101, 1)]⟩,
   ⟨70368744179819, 2, [(2, 1), (7, 1), (11717, 1), (428978311, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs31_checked : certScan known31 certs31 = true := by decide +kernel

private def known32 : List ℕ := certs31.map Certificate.p ++ known31

private theorem known32_prime : ∀ q ∈ known32, q.Prime :=
  extendKnown known31_prime certs31_checked

private def certs32 : List Certificate :=
  [⟨70368744457511, 11, [(2, 1), (5, 1), (7036874445751, 1)]⟩,
   ⟨77209174539221, 3, [(2, 2), (5, 1), (23, 1), (107, 1), (12379, 1), (126719, 1)]⟩,
   ⟨83342495930231, 17, [(2, 1), (5, 1), (149, 1), (55934561027, 1)]⟩,
   ⟨95367434840707, 2, [(2, 1), (3, 1), (7, 1), (37, 1), (277, 1), (773, 1), (286609, 1)]⟩,
   ⟨100289254655003, 2, [(2, 1), (7, 1), (137, 2), (2203, 1), (173249, 1)]⟩,
   ⟨101559990680783, 5, [(2, 1), (975433, 1), (52058927, 1)]⟩,
   ⟨124641765025511, 17, [(2, 1), (5, 1), (643, 1), (18617, 1), (1041221, 1)]⟩,
   ⟨130291290501571, 2, [(2, 1), (3, 3), (5, 1), (11, 1), (1511, 1), (29033171, 1)]⟩,
   ⟨140737488357547, 3, [(2, 1), (3, 4), (17, 1), (277, 1), (11839, 1), (15583, 1)]⟩,
   ⟨166684991860463, 5, [(2, 1), (83342495930231, 1)]⟩,
   ⟨205891132121651, 2, [(2, 1), (5, 2), (571, 1), (216493, 1), (33311, 1)]⟩,
   ⟨205929575454049, 7, [(2, 5), (3, 1), (10669537, 1), (201049, 1)]⟩,
   ⟨232630924325903, 5, [(2, 1), (19, 1), (29, 1), (83, 1), (409, 1), (1367, 1), (4549, 1)]⟩,
   ⟨247668929736197, 2, [(2, 2), (61917232434049, 1)]⟩,
   ⟨252833663290981, 6, [(2, 2), (3, 1), (5, 1), (4213894388183, 1)]⟩,
   ⟨281474976713003, 2, [(2, 1), (47, 1), (97927, 1), (30578029, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs32_checked : certScan known32 certs32 = true := by decide +kernel

private def known33 : List ℕ := certs32.map Certificate.p ++ known32

private theorem known33_prime : ∀ q ∈ known33, q.Prime :=
  extendKnown known32_prime certs32_checked

private def certs33 : List Certificate :=
  [⟨281474977042547, 5, [(2, 1), (7, 1), (17, 1), (151, 1), (4813, 1), (1627309, 1)]⟩,
   ⟨281479271678009, 3, [(2, 3), (35184908959751, 1)]⟩,
   ⟨354526907935687, 3, [(2, 1), (3, 1), (2722729, 1), (21701689, 1)]⟩,
   ⟨383799398752921, 11, [(2, 3), (3, 1), (5, 1), (17, 1), (188136960173, 1)]⟩,
   ⟨476837162287243, 2, [(2, 1), (3, 1), (17, 1), (624803, 1), (7482157, 1)]⟩,
   ⟨496705373396437, 2, [(2, 2), (3, 1), (4903, 1), (8442201601, 1)]⟩,
   ⟨562949953423717, 2, [(2, 2), (3, 1), (9011, 1), (8219, 1), (633427, 1)]⟩,
   ⟨605750213184511, 6, [(2, 1), (3, 1), (5, 1), (20191673772817, 1)]⟩,
   ⟨609359787056381, 2, [(2, 2), (5, 1), (23, 2), (29, 1), (101, 1), (2389, 1), (8231, 1)]⟩,
   ⟨617673396313769, 3, [(2, 3), (77209174539221, 1)]⟩,
   ⟨747850590153067, 2, [(2, 1), (3, 1), (124641765025511, 1)]⟩,
   ⟨1000576650390637, 2, [(2, 2), (3, 1), (11, 1), (7580126139323, 1)]⟩,
   ⟨1125899906845127, 5, [(2, 1), (7, 1), (19, 1), (41, 1), (7451, 1), (13855421, 1)]⟩,
   ⟨1125899906956873, 5, [(2, 3), (3, 1), (46912496123203, 1)]⟩,
   ⟨1125899907233329, 13, [(2, 4), (3, 2), (7818749355787, 1)]⟩,
   ⟨1340612376924167, 5, [(2, 1), (167, 1), (4013809511749, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs33_checked : certScan known33 certs33 = true := by decide +kernel

private def known34 : List ℕ := certs33.map Certificate.p ++ known33

private theorem known34_prime : ∀ q ∈ known34, q.Prime :=
  extendKnown known33_prime certs33_checked

private def certs34 : List Certificate :=
  [⟨1389766978298977, 7, [(2, 5), (3, 1), (61, 1), (17791, 1), (13339531, 1)]⟩,
   ⟨1628414210130497, 3, [(2, 6), (449, 1), (577, 1), (98211593, 1)]⟩,
   ⟨1853020188884653, 5, [(2, 2), (3, 1), (4813, 1), (32083596317, 1)]⟩,
   ⟨1853088908328641, 6, [(2, 6), (5, 1), (41, 1), (487, 1), (290023681, 1)]⟩,
   ⟨2251799813687873, 5, [(2, 6), (7, 2), (71, 1), (10113357887, 1)]⟩,
   ⟨2251806789442733, 2, [(2, 2), (17, 1), (33114805727099, 1)]⟩,
   ⟨2384185796169299, 2, [(2, 1), (11, 1), (11261, 1), (30469, 1), (315851, 1)]⟩,
   ⟨2980232240378623, 3, [(2, 1), (3, 1), (496705373396437, 1)]⟩,
   ⟨3656158504062997, 2, [(2, 2), (3, 1), (19, 1), (67, 1), (167, 1), (233, 1), (6150961, 1)]⟩,
   ⟨4185897925275049, 17, [(2, 3), (3, 1), (288929, 1), (603651463, 1)]⟩,
   ⟨4503599627373211, 2, [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (38053, 1), (43351909, 1)]⟩,
   ⟨4503599627827493, 2, [(2, 2), (1125899906956873, 1)]⟩,
   ⟨4731091158953441, 3, [(2, 5), (5, 1), (42157, 1), (701409487, 1)]⟩,
   ⟨5559060566591473, 5, [(2, 4), (3, 1), (29, 1), (1471, 1), (2714872871, 1)]⟩,
   ⟨7450580597167969, 11, [(2, 5), (3, 1), (13, 1), (313, 1), (7481, 1), (2549597, 1)]⟩,
   ⟨9007199254743871, 3, [(2, 1), (3, 1), (5, 1), (19, 1), (41, 1), (97, 1), (3973372883, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs34_checked : certScan known34 certs34 = true := by decide +kernel

private def known35 : List ℕ := certs34.map Certificate.p ++ known34

private theorem known35_prime : ∀ q ∈ known35, q.Prime :=
  extendKnown known34_prime certs34_checked

private def certs35 : List Certificate :=
  [⟨9007199255006759, 7, [(2, 1), (13, 1), (109121, 1), (3174739423, 1)]⟩,
   ⟨10001099511627781, 2, [(2, 2), (3, 1), (5, 1), (166684991860463, 1)]⟩,
   ⟨11398896079244893, 2, [(2, 2), (3, 2), (31, 1), (787, 1), (40129, 1), (323419, 1)]⟩,
   ⟨11920928961514493, 2, [(2, 2), (2980232240378623, 1)]⟩,
   ⟨15536767912477033, 5, [(2, 3), (3, 1), (13, 1), (89, 1), (559520596099, 1)]⟩,
   ⟨16677181699705903, 5, [(2, 1), (3, 1), (78211681, 1), (35538557, 1)]⟩,
   ⟨16677300287543081, 3, [(2, 3), (5, 1), (43, 1), (3923, 1), (13963, 1), (177011, 1)]⟩,
   ⟨18014398509484921, 13, [(2, 3), (3, 1), (5, 1), (29, 1), (5176551295829, 1)]⟩,
   ⟨18014398510013519, 11, [(2, 1), (9007199255006759, 1)]⟩,
   ⟨18014409529442567, 5, [(2, 1), (41, 1), (269, 1), (29443, 1), (27737789, 1)]⟩,
   ⟨21936950726143997, 2, [(2, 2), (881, 1), (4019, 1), (1548896341, 1)]⟩,
   ⟨22224013651116083, 2, [(2, 1), (13, 1), (11633, 1), (73478015629, 1)]⟩,
   ⟨36028797018967073, 3, [(2, 5), (23, 1), (83, 1), (2326633, 1), (253493, 1)]⟩,
   ⟨45967322049616579, 2, [(2, 1), (3, 1), (13, 1), (19709, 1), (29901295939, 1)]⟩,
   ⟨48038396025285871, 14, [(2, 1), (3, 1), (5, 1), (29, 1), (4351027, 1), (12690463, 1)]⟩,
   ⟨50031545099042603, 2, [(2, 1), (37, 1), (163, 1), (4147864790171, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs35_checked : certScan known35 certs35 = true := by decide +kernel

private def known36 : List ℕ := certs35.map Certificate.p ++ known35

private theorem known36_prime : ∀ q ∈ known36, q.Prime :=
  extendKnown known35_prime certs35_checked

private def certs36 : List Certificate :=
  [⟨53132088082450151, 11, [(2, 1), (5, 2), (29, 1), (1453, 1), (25218733219, 1)]⟩,
   ⟨59604644783353379, 2, [(2, 1), (117529, 1), (253574202041, 1)]⟩,
   ⟨72057594037931083, 2, [(2, 1), (3, 2), (7, 1), (179, 2), (17848558627, 1)]⟩,
   ⟨72057594038542613, 2, [(2, 2), (47, 1), (5344139, 1), (71720641, 1)]⟩,
   ⟨79792267577612053, 2, [(2, 2), (3, 1), (7297, 1), (911245118743, 1)]⟩,
   ⟨100002015993900467, 2, [(2, 1), (1303, 1), (38373759015311, 1)]⟩,
   ⟨131621703955647041, 3, [(2, 6), (5, 1), (2562629, 1), (160506193, 1)]⟩,
   ⟨144115188075859171, 10, [(2, 1), (3, 1), (5, 1), (19, 1), (252833663290981, 1)]⟩,
   ⟨144115205059419049, 23, [(2, 3), (3, 2), (7, 1), (13, 1), (21995605167799, 1)]⟩,
   ⟨150094635297045787, 2, [(2, 1), (3, 2), (59, 1), (944161, 1), (149690623, 1)]⟩,
   ⟨150094833656289517, 2, [(2, 2), (3, 3), (1389766978298977, 1)]⟩,
   ⟨184761021583202963, 2, [(2, 1), (373, 1), (247668929736197, 1)]⟩,
   ⟨185165733871747157, 2, [(2, 2), (11, 1), (43, 1), (383, 1), (255529305571, 1)]⟩,
   ⟨288230376151715227, 3, [(2, 1), (3, 1), (48038396025285871, 1)]⟩,
   ⟨288230376152419037, 2, [(2, 2), (7, 2), (868459, 1), (1693301749, 1)]⟩,
   ⟨298023223886718761, 11, [(2, 3), (5, 1), (7450580597167969, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs36_checked : certScan known36 certs36 = true := by decide +kernel

private def known37 : List ℕ := certs36.map Certificate.p ++ known36

private theorem known37_prime : ∀ q ∈ known37, q.Prime :=
  extendKnown known36_prime certs36_checked

private def certs37 : List Certificate :=
  [⟨450283905891048067, 3, [(2, 1), (3, 1), (23, 1), (8597, 1), (379542497881, 1)]⟩,
   ⟨505481300395601429, 2, [(2, 2), (1931, 1), (65442944121647, 1)]⟩,
   ⟨558545865884372573, 2, [(2, 2), (97, 1), (167, 1), (33547, 1), (256954931, 1)]⟩,
   ⟨576460752303427063, 3, [(2, 1), (3, 1), (271, 1), (354526907935687, 1)]⟩,
   ⟨669920208810550339, 10, [(2, 1), (3, 1), (109, 1), (179, 1), (5059, 1), (1131169327, 1)]⟩,
   ⟨789730223201638753, 7, [(2, 5), (3, 1), (11, 1), (747850590153067, 1)]⟩,
   ⟨875787780761718757, 5, [(2, 2), (3, 1), (41, 1), (103, 1), (1441849, 1), (11986069, 1)]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem certs37_checked : certScan known37 certs37 = true := by decide +kernel

private def known38 : List ℕ := certs37.map Certificate.p ++ known37

private theorem known38_prime : ∀ q ∈ known38, q.Prime :=
  extendKnown known37_prime certs37_checked

private def pairs0 : List (ℕ × ℕ) :=
  [(3, 5),
   (8, 11),
   (17, 19),
   (32, 37),
   (54, 59),
   (57, 59),
   (100, 101),
   (145, 149),
   (177, 179),
   (320, 331),
   (368, 373),
   (512, 521),
   (593, 599),
   (945, 947),
   (1124, 1129),
   (1649, 1657)]

private def pairs1 : List (ℕ × ℕ) :=
  [(2169, 2179),
   (2530, 2531),
   (4240, 4241),
   (5392, 5393),
   (6250, 6257),
   (7073, 7079),
   (8361, 8363),
   (16580, 16603),
   (18785, 18787),
   (20412, 20431),
   (23401, 23417),
   (32993, 32999),
   (60049, 60077),
   (65792, 65809),
   (69632, 69653),
   (93312, 93319)]

private def pairs2 : List (ℕ × ℕ) :=
  [(94932, 94933),
   (131361, 131363),
   (178478, 178481),
   (262468, 262469),
   (268705, 268721),
   (397585, 397589),
   (423393, 423403),
   (524649, 524669),
   (533169, 533177),
   (1048976, 1048991),
   (1058576, 1058591),
   (1596520, 1596527),
   (1647086, 1647097),
   (1941760, 1941763),
   (2012174, 2012189),
   (2097593, 2097611)]

private def pairs3 : List (ℕ × ℕ) :=
  [(4194788, 4194793),
   (4208945, 4208947),
   (4785713, 4785733),
   (7861953, 7861957),
   (8389137, 8389141),
   (9865625, 9865633),
   (10609137, 10609153),
   (14352282, 14352307),
   (16777792, 16777807),
   (16797952, 16797953),
   (33554432, 33554467),
   (33555057, 33555061),
   (43050817, 43050859),
   (45136576, 45136601),
   (48989176, 48989177),
   (61466176, 61466183)]

private def pairs4 : List (ℕ × ℕ) :=
  [(67109540, 67109543),
   (67137425, 67137449),
   (129145076, 129145097),
   (134218457, 134218459),
   (177264449, 177264463),
   (244389457, 244389493),
   (268436240, 268436249),
   (268473872, 268473883),
   (292475249, 292475251),
   (364568617, 364568629),
   (387426321, 387426323),
   (536871753, 536871757),
   (774840978, 774841019),
   (1073742724, 1073742731),
   (1073792449, 1073792479),
   (1162268326, 1162268329)]

private def pairs5 : List (ℕ × ℕ) :=
  [(1173741824, 1173741839),
   (1221074418, 1221074489),
   (1996813914, 1996813981),
   (2147484609, 2147484611),
   (2179768320, 2179768333),
   (3486792401, 3486792451),
   (4294968320, 4294968329),
   (4295032832, 4295032837),
   (4486784401, 4486784417),
   (6104053449, 6104053453),
   (8589935681, 8589935689),
   (8804293473, 8804293501),
   (10460362464, 10460362483),
   (13065520825, 13065520841),
   (13877119009, 13877119049),
   (17179870340, 17179870343)]

private def pairs6 : List (ℕ × ℕ) :=
  [(17179952705, 17179952711),
   (20000000000, 20000000089),
   (30518337500, 30518337533),
   (31381070257, 31381070291),
   (33739007300, 33739007317),
   (34359739593, 34359739651),
   (68719478032, 68719478059),
   (68719581712, 68719581727),
   (69149458432, 69149458507),
   (78371693632, 78371693633),
   (94143190994, 94143191011),
   (96951758924, 96951758977),
   (125937424601, 125937424621),
   (137438954841, 137438954867),
   (152588939201, 152588939221),
   (274877908388, 274877908429)]

private def pairs7 : List (ℕ × ℕ) :=
  [(274878037265, 274878037279),
   (282429550305, 282429550309),
   (287589316833, 287589316837),
   (470196375201, 470196375223),
   (549755815409, 549755815417),
   (550571544609, 550571544613),
   (570623341222, 570623341439),
   (678328486353, 678328486361),
   (762940872982, 762940872997),
   (847288625068, 847288625077),
   (1061917364224, 1061917364227),
   (1099511629376, 1099511629409),
   (1099511787776, 1099511787823),
   (2199023257233, 2199023257237),
   (2541865845905, 2541865845973),
   (2552470327702, 2552470327703)]

private def pairs8 : List (ℕ × ℕ) :=
  [(2821126684672, 2821126684697),
   (3814699155193, 3814699155199),
   (3881436747409, 3881436747431),
   (4398046512868, 4398046512901),
   (4398046705585, 4398046705693),
   (4399522300160, 4399522300249),
   (4747732369318, 4747732369319),
   (7625597504670, 7625597504677),
   (8796093024057, 8796093024067),
   (10137858491849, 10137858491857),
   (16926683582305, 16926683582311),
   (17592186046352, 17592186046403),
   (17592186278672, 17592186278687),
   (17832200896512, 17832200896513),
   (19073488804224, 19073488804247),
   (22876792476913, 22876792476919)]

private def pairs9 : List (ℕ × ℕ) :=
  [(22897453501745, 22897453501807),
   (33233199005057, 33233199005101),
   (35184372090857, 35184372090863),
   (35186934979457, 35186934979463),
   (36314872537968, 36314872538033),
   (68630377389272, 68630377389389),
   (70368744179780, 70368744179819),
   (70368744457505, 70368744457511),
   (95367434840625, 95367434840707),
   (100289254654976, 100289254655003),
   (101559990680640, 101559990680783),
   (130291290501553, 130291290501571),
   (140737488357537, 140737488357547),
   (205891132121649, 205891132121651),
   (205929575454024, 205929575454049),
   (232630924325880, 232630924325903)]

private def pairs10 : List (ℕ × ℕ) :=
  [(281474976712960, 281474976713003),
   (281474977042432, 281474977042547),
   (281479271677952, 281479271678009),
   (383799398752905, 383799398752921),
   (476837162287226, 476837162287243),
   (562949953423713, 562949953423717),
   (605750213184506, 605750213184511),
   (609359787056377, 609359787056381),
   (617673396313738, 617673396313769),
   (1000576650390625, 1000576650390637),
   (1125899906845124, 1125899906845127),
   (1125899907233249, 1125899907233329),
   (1340612376924160, 1340612376924167),
   (1628414210130481, 1628414210130497),
   (1853020188884609, 1853020188884653),
   (1853088908328577, 1853088908328641)]

private def pairs11 : List (ℕ × ℕ) :=
  [(2251799813687849, 2251799813687873),
   (2251806789442689, 2251806789442733),
   (2384185796169257, 2384185796169299),
   (3656158504062976, 3656158504062997),
   (4185897925275026, 4185897925275049),
   (4503599627373200, 4503599627373211),
   (4503599627827472, 4503599627827493),
   (4731091158953433, 4731091158953441),
   (5559060566591460, 5559060566591473),
   (9007199254743801, 9007199254743871),
   (10001099511627776, 10001099511627781),
   (11398896079244882, 11398896079244893),
   (11920928961514468, 11920928961514493),
   (15536767912476993, 15536767912477033),
   (16677181699705873, 16677181699705903),
   (16677300287543066, 16677300287543081)]

private def pairs12 : List (ℕ × ℕ) :=
  [(18014398509484900, 18014398509484921),
   (18014398510013425, 18014398510013519),
   (18014409529442560, 18014409529442567),
   (21936950726143977, 21936950726143997),
   (22224013651116032, 22224013651116083),
   (36028797018966993, 36028797018967073),
   (45967322049616577, 45967322049616579),
   (50031545099042582, 50031545099042603),
   (53132088082450132, 53132088082450151),
   (59604644783353249, 59604644783353379),
   (72057594037931072, 72057594037931083),
   (72057594038542592, 72057594038542613),
   (79792267577612001, 79792267577612053),
   (100002015993900449, 100002015993900467),
   (131621703955647040, 131621703955647041),
   (144115188075859121, 144115188075859171)]

private def pairs13 : List (ℕ × ℕ) :=
  [(144115205059418913, 144115205059419049),
   (150094635297045777, 150094635297045787),
   (150094833656289489, 150094833656289517),
   (184761021583202849, 184761021583202963),
   (185165733871747072, 185165733871747157),
   (288230376151715108, 288230376151715227),
   (288230376152419025, 288230376152419037),
   (298023223886718750, 298023223886718761),
   (450283905891048016, 450283905891048067),
   (505481300395601404, 505481300395601429),
   (558545865884372548, 558545865884372573),
   (576460752303426969, 576460752303427063),
   (669920208810550337, 669920208810550339),
   (789730223201638705, 789730223201638753),
   (875787780761718750, 875787780761718757)]

private def pairs : List (ℕ × ℕ) :=
  pairs0 ++ pairs1 ++ pairs2 ++ pairs3 ++ pairs4 ++ pairs5 ++ pairs6 ++ pairs7 ++ pairs8 ++ pairs9 ++ pairs10 ++ pairs11 ++ pairs12 ++ pairs13

private def lowerValues : List ℕ := pairs.map Prod.fst

private def checkPair (r : ℕ × ℕ) : Bool :=
  (decide (r.1 < r.2 ∧ r.2 ≤ cutoff) && known38.contains r.2) &&
    lowerValues.all (fun v => decide (v ≤ r.1 ∨ (r.1 = 54 ∧ v = 57) ∨ r.2 < v))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem pairs0_checked : pairs0.all checkPair = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem pairs1_checked : pairs1.all checkPair = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem pairs2_checked : pairs2.all checkPair = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem pairs3_checked : pairs3.all checkPair = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem pairs4_checked : pairs4.all checkPair = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem pairs5_checked : pairs5.all checkPair = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem pairs6_checked : pairs6.all checkPair = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem pairs7_checked : pairs7.all checkPair = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem pairs8_checked : pairs8.all checkPair = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem pairs9_checked : pairs9.all checkPair = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem pairs10_checked : pairs10.all checkPair = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem pairs11_checked : pairs11.all checkPair = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem pairs12_checked : pairs12.all checkPair = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem pairs13_checked : pairs13.all checkPair = true := by decide +kernel

private theorem checked_pairs : pairs.all checkPair = true := by
  simp only [pairs, List.all_append, pairs0_checked, pairs1_checked, pairs2_checked, pairs3_checked, pairs4_checked, pairs5_checked, pairs6_checked, pairs7_checked, pairs8_checked, pairs9_checked, pairs10_checked, pairs11_checked, pairs12_checked, pairs13_checked, Bool.and_self]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem checked_coverage : leylandValues.all lowerValues.contains = true := by
  decide +kernel

private theorem small_lower {u v : ℕ} (hu : IsLeyland u) (hv : IsLeyland v) (huv : u < v)
    (he : ¬ (u = 54 ∧ v = 57)) (hb : u ≤ cutoff) : ∃ p : ℕ, u < p ∧ p < v ∧ p.Prime := by
  have hcov := List.contains_iff_mem.mp (List.all_eq_true.mp checked_coverage u (listed hu hb))
  obtain ⟨⟨w, p⟩, hmem, rfl⟩ := List.mem_map.mp hcov
  have hcheck := List.all_eq_true.mp checked_pairs (w, p) hmem
  obtain ⟨hfirst, hgap⟩ := Bool.and_eq_true_iff.mp hcheck
  obtain ⟨hrel, hprime⟩ := Bool.and_eq_true_iff.mp hfirst
  obtain ⟨hlt, hle⟩ : w < p ∧ p ≤ cutoff := of_decide_eq_true hrel
  have hp := contains_prime known38_prime hprime
  refine ⟨p, hlt, ?_, hp⟩
  by_cases hvb : v ≤ cutoff
  · have hv' := List.contains_iff_mem.mp (List.all_eq_true.mp checked_coverage v (listed hv hvb))
    have h : v ≤ w ∨ (w = 54 ∧ v = 57) ∨ p < v :=
      of_decide_eq_true (List.all_eq_true.mp hgap v hv')
    exact h.resolve_left (by omega) |>.resolve_left he
  · omega

/-- The even-lower-endpoint case after the finite and Bertrand bounds. -/
def H1 : Prop := ∀ u v : ℕ, 10 ^ 18 < u → u % 2 = 0 → IsLeyland u → IsLeyland v →
  u < v → v ≤ 2 * u → ∃ p : ℕ, u < p ∧ p < v ∧ p.Prime

/-- The odd-lower-endpoint case after the finite and Bertrand bounds. -/
def H2 : Prop := ∀ u v : ℕ, 10 ^ 18 < u → u % 2 = 1 → IsLeyland u → IsLeyland v →
  u < v → v ≤ 2 * u → ∃ p : ℕ, u < p ∧ p < v ∧ p.Prime

theorem main : H1 → H2 → OMA.R_oeis_a076980_R2.H3 := by
  intro evenCase oddCase u v hu hv huv he
  by_cases hb : u ≤ cutoff
  · exact small_lower hu hv huv he hb
  · by_cases hfar : 2 * u < v
    · obtain ⟨p, hp, hlu, hpu⟩ := Nat.exists_prime_lt_and_le_two_mul u (by omega)
      exact ⟨p, hlu, hpu.trans_lt hfar, hp⟩
    · have hu' : 10 ^ 18 < u := Nat.lt_of_not_ge hb
      by_cases parity : u % 2 = 0
      · exact evenCase u v hu' parity hu hv huv (by omega)
      · exact oddCase u v hu' (by omega) hu hv huv (by omega)

end OMA.R_oeis_a076980_R2_H3_R1
