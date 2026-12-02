import OMAReductions.R_oeis_a000215_R2_H4_R1_H2_R1

-- Proof of step oeis-a000215.R2.H4.R1.H2.R1.H1: x = 24 p^k fails Hasler's test for p = 5, 7, 19.
-- Credit: @thepigeonslastflight (fleet worker 2).
-- Method, for k >= 2: x - 1 divides 2^(24 p p^(k-1)) - 1, so some divisor d of 2^(24 p) - 1 divides x - 1
-- with d = x - 1 = -1 mod p^2 (small_divisor_sq from the reduction R2.H4.R1). With the prime
-- factors q of 2^(24 p) - 1 and the class of k modulo ord_q(p), the kernel checks that no product of
-- allowed q is -1 mod p^2 (family_sq). Large factors are certified prime by Lucas' test (pratt).
-- k = 1 is checked directly.

namespace F2TwentyFour
open OMA.R_oeis_a000215_R2_H4_R1

/-- Modular power in two chunks, so that each kernel `Nat.pow` has a small exponent. -/
lemma pm_chunk (a b c d m q r s u v : ℕ) (hm : b * c + d = m) (h1 : a ^ b % q = r)
    (h2 : r ^ c % q = s) (h3 : a ^ d % q = u) (h4 : s * u % q = v) : a ^ m % q = v := by
  subst hm
  rw [← h1, ← Nat.pow_mod] at h2
  rw [pow_add, pow_mul, Nat.mul_mod, h2, h3, h4]

/-- Lucas primality with the factorisation of n - 1 given as a list of primes. -/
lemma pratt (n a : ℕ) (L : List ℕ) (h1 : 1 < n) (hL : ∀ q ∈ L, q.Prime) (hprod : L.prod = n - 1)
    (ha : a ^ (n - 1) % n = 1) (hd : ∀ q ∈ L, a ^ ((n - 1) / q) % n ≠ 1) : n.Prime := by
  apply lucas_primality n (a : ZMod n)
  · have h : ((a ^ (n - 1) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
      rw [ZMod.natCast_eq_natCast_iff', ha, Nat.mod_eq_of_lt h1]
    simpa using h
  · intro q hq hqd h
    apply hd q (prime_mem_of_dvd hq L hL (by rw [hprod]; exact hqd))
    have h' : ((a ^ ((n - 1) / q) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by simpa using h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt h1] at h'
    exact h'

/-- A divisor of a product of primes is the product of a sublist. -/
lemma dvd_prod_sublist {α : Type*} (f : α → ℕ) : ∀ (T : List α), (∀ t ∈ T, (f t).Prime) →
    ∀ d, d ∣ (T.map f).prod → ∃ S : List α, S.Sublist T ∧ (S.map f).prod = d
  | [], _, d, h => ⟨[], List.Sublist.slnil, by simp at h; simp [h]⟩
  | t :: T, hT, d, h => by
    rw [List.map_cons, List.prod_cons] at h
    obtain ⟨d1, d2, h1, h2, rfl⟩ := Nat.dvd_mul.mp h
    obtain ⟨S, hS, hp⟩ := dvd_prod_sublist f T (fun s hs => hT s (List.mem_cons_of_mem _ hs)) d2 h2
    rcases (Nat.dvd_prime (hT t (by simp))).mp h1 with rfl | rfl
    · exact ⟨S, hS.cons t, by rw [hp, one_mul]⟩
    · exact ⟨t :: S, hS.cons_cons t, by rw [List.map_cons, List.prod_cons, hp]⟩

/-- If q ∣ c p^k - 1, z = p^m and w = c^m mod q, and z^g = 1 mod q, then w z^(k mod g) = 1 mod q. -/
lemma class_dvd (c p k q m g z w : ℕ) (hz : p ^ m % q = z) (hw : c ^ m % q = w)
    (hzg : z ^ g % q = 1 % q) (hpos : 0 < c * p ^ k) (h : q ∣ c * p ^ k - 1) :
    w * z ^ (k % g) % q = 1 % q := by
  have m1 : c * p ^ k ≡ 1 [MOD q] := ((Nat.modEq_iff_dvd' hpos).mpr h).symm
  have m2 : c ^ m * (p ^ m) ^ k ≡ 1 [MOD q] := by
    have := m1.pow m
    rwa [one_pow, mul_pow, ← pow_mul, mul_comm k m, pow_mul] at this
  have hz' : p ^ m ≡ z [MOD q] := by unfold Nat.ModEq; rw [← hz, Nat.mod_mod]
  have hw' : c ^ m ≡ w [MOD q] := by unfold Nat.ModEq; rw [← hw, Nat.mod_mod]
  have m3 : w * z ^ k ≡ 1 [MOD q] := (hw'.mul (hz'.pow k)).symm.trans m2
  exact (((pow_period z k g q hzg).mul_left w).symm.trans m3)

/-- The family x = 24 p^k with k ≥ 2, by the mod p^2 refinement. Every divisor d of x - 1 that
    divides 2^(24p) - 1 and is congruent to x - 1 mod p^2 is the product of a sublist of the
    prime factors q of 2^(24p) - 1 (other than p). Each entry (q, m, g, z, w) of `T` says
    z = p^m, w = 24^m mod q, z^g = 1 mod q, so q ∣ x - 1 forces w z^(k mod g) = 1 mod q.
    `cert` checks that for each k mod L no product of allowed primes is -1 mod p^2. -/
theorem family_sq (p k L e : ℕ) (T : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (hp : p.Prime) (hk : 2 ≤ k)
    (hL : 0 < L) (hN : p ^ e * (T.map Prod.fst).prod = 2 ^ (24 * p) - 1)
    (hprime : ∀ t ∈ T, t.1.Prime)
    (hfacts : ∀ t ∈ T, p ^ t.2.1 % t.1 = t.2.2.2.1 ∧ 24 ^ t.2.1 % t.1 = t.2.2.2.2 ∧
      t.2.2.2.1 ^ t.2.2.1 % t.1 = 1 % t.1 ∧ t.2.2.1 ∣ L)
    (cert : ∀ r < L, ∀ S ∈ ((T.filter (fun t => t.2.2.2.2 * t.2.2.2.1 ^ (r % t.2.2.1) % t.1 ==
      1 % t.1)).map Prod.fst).sublists, S.prod % p ^ 2 ≠ p ^ 2 - 1) :
    ¬ ((24 * p ^ k) ^ 4 - 1 ∣ 2 ^ (24 * p ^ k) - 1) := by
  intro test
  have xpos : 0 < 24 * p ^ k := Nat.mul_pos (by norm_num) (Nat.pow_pos hp.pos)
  have px : p ∣ 24 * p ^ k := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) 24
  have np : ¬ p ∣ 24 * p ^ k - 1 := by
    intro h
    have h1 : p ∣ (24 * p ^ k - 1) + 1 := by rwa [Nat.sub_add_cancel xpos]
    exact hp.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right h).mp h1))
  have x1 : 24 * p ^ k - 1 ∣ 2 ^ (24 * p ^ k) - 1 :=
    (Nat.sub_one_dvd_pow_sub_one _ 4).trans test
  have p2x : p ^ 2 ∣ 24 * p ^ k := dvd_mul_of_dvd_right (pow_dvd_pow p hk) 24
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hx : 24 * p ^ (j + 1) = 24 * p * p ^ j := by ring
  have x1' : 24 * p ^ (j + 1) - 1 ∣ 2 ^ (24 * p * p ^ j) - 1 := by rw [← hx]; exact x1
  obtain ⟨d, hd, dx, cong⟩ := small_divisor_sq 24 p j _ (by norm_num) hp np x1'
  have dmod : d % p ^ 2 = p ^ 2 - 1 := by
    have c1 : (24 * p ^ (j + 1) - 1) % p ^ 2 = d % p ^ 2 := cong
    rw [← c1]
    obtain ⟨y, hy⟩ := p2x
    rw [hy]
    have hP : 0 < p ^ 2 := Nat.pow_pos hp.pos
    rcases y with _ | y
    · rw [mul_zero] at hy; omega
    · have e1 : p ^ 2 * (y + 1) - 1 = (p ^ 2 - 1) + p ^ 2 * y := by
        rw [Nat.mul_succ]
        generalize p ^ 2 * y = Y
        generalize p ^ 2 = P at hP ⊢
        omega
      rw [e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have npd : ¬ p ∣ d := fun h => np (h.trans dx)
  have hdN : d ∣ (T.map Prod.fst).prod := by
    have cop : d.Coprime (p ^ e) :=
      Nat.Coprime.pow_right e (((hp.coprime_iff_not_dvd).mpr npd).symm)
    rw [← hN] at hd
    exact cop.dvd_of_dvd_mul_left hd
  obtain ⟨S, hS, hSp⟩ := dvd_prod_sublist Prod.fst T hprime d hdN
  have hall : ∀ t ∈ S, (t.2.2.2.2 * t.2.2.2.1 ^ ((j + 1) % L % t.2.2.1) % t.1 == 1 % t.1) = true := by
    intro t ht
    obtain ⟨hz, hw, hzg, hgL⟩ := hfacts t (hS.subset ht)
    have tdvd : t.1 ∣ d := by
      rw [← hSp]; exact List.dvd_prod (List.mem_map_of_mem ht)
    have cl := class_dvd 24 p (j + 1) t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 hz hw hzg xpos
      (tdvd.trans dx)
    rw [Nat.mod_mod_of_dvd _ hgL]
    simpa using cl
  have hf := hS.filter (fun t : ℕ × ℕ × ℕ × ℕ × ℕ =>
    t.2.2.2.2 * t.2.2.2.1 ^ ((j + 1) % L % t.2.2.1) % t.1 == 1 % t.1)
  rw [List.filter_eq_self.mpr hall] at hf
  exact cert ((j + 1) % L) (Nat.mod_lt _ hL) (S.map Prod.fst)
    (List.mem_sublists.mpr (hf.map Prod.fst)) (by rw [hSp]; exact dmod)

/-- `family_sq`'s `hfacts` from facts about the five components, so that each fact is checked in
    literal form (the kernel never evaluates `p ^ m` for a projected tuple). -/
lemma hfacts_of (p L : ℕ) (T : List (ℕ × ℕ × ℕ × ℕ × ℕ))
    (h : ∀ q m g z w : ℕ, (q, m, g, z, w) ∈ T →
      p ^ m % q = z ∧ 24 ^ m % q = w ∧ z ^ g % q = 1 % q ∧ g ∣ L) :
    ∀ t ∈ T, p ^ t.2.1 % t.1 = t.2.2.2.1 ∧ 24 ^ t.2.1 % t.1 = t.2.2.2.2 ∧
      t.2.2.2.1 ^ t.2.2.1 % t.1 = 1 % t.1 ∧ t.2.2.1 ∣ L := by
  rintro ⟨q, m, g, z, w⟩ ht
  exact h q m g z w ht

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- No x = 24 * 5^k passes the test (mod 25 refinement for k >= 2). -/
theorem twentyfour_five_fails (k : ℕ) (hk : k ≠ 0) :
    ¬ ((24 * 5 ^ k) ^ 4 - 1 ∣ 2 ^ (24 * 5 ^ k) - 1) := by
  rcases Nat.lt_or_ge k 2 with h | h
  · obtain rfl : k = 1 := by omega
    decide +kernel
  refine family_sq 5 k 4 2 ([(3, 1, 2, 2, 0), (3, 1, 2, 2, 0), (7, 3, 2, 6, 6), (11, 5, 1, 1, 10), (13, 4, 1, 1, 3), (17, 4, 4, 13, 4), (31, 3, 1, 1, 29), (41, 20, 1, 1, 40), (61, 30, 1, 1, 60), (151, 75, 1, 1, 150), (241, 40, 1, 1, 15), (331, 165, 1, 1, 1), (1321, 165, 4, 1064, 1064), (61681, 15420, 1, 1, 61680)] ++
      [(4562284561, 190095190, 1, 1, 3488542737)]) (by norm_num) h (by norm_num)
      (by decide +kernel) ?_ ?_ (by decide +kernel)
  · rw [List.forall_mem_append]
    refine ⟨?_, ?_⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl
      · show Nat.Prime 4562284561
        refine pratt 4562284561 11 [2, 2, 2, 2, 3, 5, 17, 19, 229, 257] (by norm_num) ?_ (by norm_num) (pm_chunk 11 67544 67545 25080 (4562284561 - 1) 4562284561 3060645728 3222300151 2484365775 1 (by norm_num) (by decide +kernel)
          (by decide +kernel : 3060645728 ^ (67545) % 4562284561 = 3222300151)
          (by decide +kernel) (by decide +kernel)) ?_
        · intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
        · intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rw [(pm_chunk 11 47761 47761 29159 ((4562284561 - 1) / 2) 4562284561 4012508254 1870717251 593379230 4562284560 (by norm_num) (by decide +kernel)
          (by decide +kernel : 4012508254 ^ (47761) % 4562284561 = 1870717251)
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 11 47761 47761 29159 ((4562284561 - 1) / 2) 4562284561 4012508254 1870717251 593379230 4562284560 (by norm_num) (by decide +kernel)
          (by decide +kernel : 4012508254 ^ (47761) % 4562284561 = 1870717251)
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 11 47761 47761 29159 ((4562284561 - 1) / 2) 4562284561 4012508254 1870717251 593379230 4562284560 (by norm_num) (by decide +kernel)
          (by decide +kernel : 4012508254 ^ (47761) % 4562284561 = 1870717251)
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 11 47761 47761 29159 ((4562284561 - 1) / 2) 4562284561 4012508254 1870717251 593379230 4562284560 (by norm_num) (by decide +kernel)
          (by decide +kernel : 4012508254 ^ (47761) % 4562284561 = 1870717251)
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 11 38996 38997 34508 ((4562284561 - 1) / 3) 4562284561 2113355395 44368637 3895978678 1048575 (by norm_num) (by decide +kernel)
          (by decide +kernel : 2113355395 ^ (38997) % 4562284561 = 44368637)
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 11 30206 30207 24270 ((4562284561 - 1) / 5) 4562284561 50069645 2434158402 2777838174 16777216 (by norm_num) (by decide +kernel)
          (by decide +kernel : 50069645 ^ (30207) % 4562284561 = 2434158402)
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 11 16381 16382 16138 ((4562284561 - 1) / 17) 4562284561 3033012148 2559781036 1772354932 3671326187 (by norm_num) (by decide +kernel)
          (by decide +kernel : 3033012148 ^ (16382) % 4562284561 = 2559781036)
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 11 15495 15496 9720 ((4562284561 - 1) / 19) 4562284561 3934612812 3911980472 705630814 288204359 (by norm_num) (by decide +kernel)
          (by decide +kernel : 3934612812 ^ (15496) % 4562284561 = 3911980472)
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 11 4463 4463 4271 ((4562284561 - 1) / 229) 4562284561 2674797041 2080098252 2929273064 524024722 (by norm_num) (by decide +kernel)
          (by decide +kernel : 2674797041 ^ (4463) % 4562284561 = 2080098252)
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 11 4213 4213 2711 ((4562284561 - 1) / 257) 4562284561 2537049255 2476475649 3748644930 1791435887 (by norm_num) (by decide +kernel)
          (by decide +kernel : 2537049255 ^ (4213) % 4562284561 = 2476475649)
          (by decide +kernel) (by decide +kernel))]; decide
  · rw [List.forall_mem_append]
    refine ⟨by decide +kernel, hfacts_of 5 4 _ (fun q m g z w ht => ?_)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ht
    rcases ht with ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨(pm_chunk 5 13787 13788 34 (190095190) 4562284561 3640896077 1387357182 44483940 1 (by norm_num) (by decide +kernel)
          (by decide +kernel : 3640896077 ^ (13788) % 4562284561 = 1387357182)
          (by decide +kernel) (by decide +kernel)),
        (pm_chunk 24 13787 13788 34 (190095190) 4562284561 212226858 4287331162 232171206 3488542737 (by norm_num) (by decide +kernel)
          (by decide +kernel : 212226858 ^ (13788) % 4562284561 = 4287331162)
          (by decide +kernel) (by decide +kernel)),
        by decide +kernel, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- No x = 24 * 7^k passes the test (mod 49 refinement for k >= 2). -/
theorem twentyfour_seven_fails (k : ℕ) (hk : k ≠ 0) :
    ¬ ((24 * 7 ^ k) ^ 4 - 1 ∣ 2 ^ (24 * 7 ^ k) - 1) := by
  rcases Nat.lt_or_ge k 2 with h | h
  · obtain rfl : k = 1 := by omega
    decide +kernel
  refine family_sq 7 k 2 2 ([(3, 1, 1, 1, 0), (3, 1, 1, 1, 0), (5, 2, 2, 4, 1), (13, 6, 2, 12, 12), (17, 8, 2, 16, 16), (29, 7, 1, 1, 1), (43, 6, 1, 1, 11), (113, 14, 1, 1, 95), (127, 63, 2, 126, 126), (241, 120, 2, 240, 1), (337, 56, 1, 1, 128), (1429, 357, 1, 1, 809), (3361, 168, 1, 1, 3161), (5419, 1806, 1, 1, 5291), (14449, 516, 1, 1, 14385)] ++
      [(15790321, 2631720, 1, 1, 1197351), (88959882481, 22239970620, 2, 88959882480, 1)]) (by norm_num) h (by norm_num)
      (by decide +kernel) ?_ ?_ (by decide +kernel)
  · rw [List.forall_mem_append]
    refine ⟨?_, ?_⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · show Nat.Prime 15790321
        norm_num
      · show Nat.Prime 88959882481
        refine pratt 88959882481 26 [2, 2, 2, 2, 3, 5, 7, 67, 790333] (by norm_num) ?_ (by norm_num) (pm_chunk 26 298261 298261 258359 (88959882481 - 1) 88959882481 75174142567 9048116970 4375580069 1 (by norm_num) (by decide +kernel)
          (pm_chunk 75174142567 546 546 145 (298261) 88959882481 23198463226 84958537011 6799224397 9048116970 (by norm_num) (by decide +kernel)
          (by decide +kernel : 23198463226 ^ (546) % 88959882481 = 84958537011)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel)) ?_
        · intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
        · intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rw [(pm_chunk 26 210902 210903 76734 ((88959882481 - 1) / 2) 88959882481 41703894831 73727364388 34484703920 88959882480 (by norm_num) (by decide +kernel)
          (by decide +kernel : 41703894831 ^ (210903) % 88959882481 = 73727364388)
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 26 210902 210903 76734 ((88959882481 - 1) / 2) 88959882481 41703894831 73727364388 34484703920 88959882480 (by norm_num) (by decide +kernel)
          (by decide +kernel : 41703894831 ^ (210903) % 88959882481 = 73727364388)
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 26 210902 210903 76734 ((88959882481 - 1) / 2) 88959882481 41703894831 73727364388 34484703920 88959882480 (by norm_num) (by decide +kernel)
          (by decide +kernel : 41703894831 ^ (210903) % 88959882481 = 73727364388)
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 26 210902 210903 76734 ((88959882481 - 1) / 2) 88959882481 41703894831 73727364388 34484703920 88959882480 (by norm_num) (by decide +kernel)
          (by decide +kernel : 41703894831 ^ (210903) % 88959882481 = 73727364388)
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 26 172201 172201 109759 ((88959882481 - 1) / 3) 88959882481 19697382248 67687117987 72073018768 88691447025 (by norm_num) (by decide +kernel)
          (by decide +kernel : 19697382248 ^ (172201) % 88959882481 = 67687117987)
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 26 133386 133387 18114 ((88959882481 - 1) / 5) 88959882481 57230190959 13663138709 72404467427 4365718218 (by norm_num) (by decide +kernel)
          (by decide +kernel : 57230190959 ^ (133387) % 88959882481 = 13663138709)
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 26 112732 112732 50816 ((88959882481 - 1) / 7) 88959882481 39058388583 64612771969 12455895001 88959878385 (by norm_num) (by decide +kernel)
          (by decide +kernel : 39058388583 ^ (112732) % 88959882481 = 64612771969)
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 26 36438 36438 31596 ((88959882481 - 1) / 67) 88959882481 10094919565 37668228956 27395559956 9737304079 (by norm_num) (by decide +kernel)
          (by decide +kernel : 10094919565 ^ (36438) % 88959882481 = 37668228956)
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(by decide +kernel : 26 ^ ((88959882481 - 1) / 790333) % 88959882481 = 28184765586)]; decide
  · rw [List.forall_mem_append]
    refine ⟨by decide +kernel, hfacts_of 7 2 _ (fun q m g z w ht => ?_)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ht
    rcases ht with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨(by decide +kernel : 7 ^ (2631720) % 15790321 = 1),
        (pm_chunk 24 1622 1622 836 (2631720) 15790321 3511833 10956484 15401658 1197351 (by norm_num) (by decide +kernel)
          (by decide +kernel : 3511833 ^ (1622) % 15790321 = 10956484)
          (by decide +kernel) (by decide +kernel)),
        by decide +kernel, by decide⟩
    · exact ⟨(pm_chunk 7 149130 149131 64590 (22239970620) 88959882481 75016164332 11788666818 33608168173 88959882480 (by norm_num) (by decide +kernel)
          (by decide +kernel : 75016164332 ^ (149131) % 88959882481 = 11788666818)
          (by decide +kernel) (by decide +kernel)),
        (pm_chunk 24 149130 149131 64590 (22239970620) 88959882481 48891712443 80824124662 43706283213 1 (by norm_num) (by decide +kernel)
          (by decide +kernel : 48891712443 ^ (149131) % 88959882481 = 80824124662)
          (by decide +kernel) (by decide +kernel)),
        by decide +kernel, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- No x = 24 * 19^k passes the test (mod 361 refinement for k >= 2). -/
theorem twentyfour_nineteen_fails (k : ℕ) (hk : k ≠ 0) :
    ¬ ((24 * 19 ^ k) ^ 4 - 1 ∣ 2 ^ (24 * 19 ^ k) - 1) := by
  rcases Nat.lt_or_ge k 2 with h | h
  · obtain rfl : k = 1 := by omega
    decide +kernel
  refine family_sq 19 k 4 0 ([(3, 1, 1, 1, 0), (3, 1, 1, 1, 0), (5, 1, 2, 4, 4), (7, 3, 2, 6, 6), (13, 3, 4, 8, 5), (17, 8, 1, 1, 16), (229, 57, 1, 1, 107), (241, 48, 1, 1, 87), (457, 57, 2, 456, 1), (571, 285, 2, 570, 1), (1217, 76, 1, 1, 480), (32377, 4047, 4, 10982, 21395), (90289, 22572, 1, 1, 90288), (131101, 10925, 1, 1, 116), (148961, 10640, 1, 1, 6806), (160969, 26828, 1, 1, 159907), (174763, 9198, 1, 1, 174251), (524287, 262143, 2, 524286, 524286), (525313, 87552, 1, 1, 406216), (1212847, 606423, 2, 1212846, 1212846)] ++
      [(160465489, 20058186, 4, 127439358, 33026131), (9036489073, 1129561134, 4, 7811365540, 9036489072), (275415303169, 1700094464, 1, 1, 144199154709), (24517014940753, 3064626867594, 4, 24242137033809, 24242137033809), (29034057164920993379000074993, 2419504763743416114916672916, 1, 1, 75557863725914323419135)]) (by norm_num) h (by norm_num)
      (by decide +kernel) ?_ ?_ (by decide +kernel)
  · rw [List.forall_mem_append]
    refine ⟨?_, ?_⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · show Nat.Prime 160465489
        refine pratt 160465489 17 [2, 2, 2, 2, 3, 19, 175949] (by norm_num) ?_ (by norm_num) (pm_chunk 17 12667 12667 12599 (160465489 - 1) 160465489 11456855 104228779 30635490 1 (by norm_num) (by decide +kernel)
          (by decide +kernel : 11456855 ^ (12667) % 160465489 = 104228779)
          (by decide +kernel) (by decide +kernel)) ?_
        · intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
        · intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rw [(pm_chunk 17 8957 8957 4895 ((160465489 - 1) / 2) 160465489 54273852 92793041 73550904 160465488 (by norm_num) (by decide +kernel)
          (by decide +kernel : 54273852 ^ (8957) % 160465489 = 92793041)
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 17 8957 8957 4895 ((160465489 - 1) / 2) 160465489 54273852 92793041 73550904 160465488 (by norm_num) (by decide +kernel)
          (by decide +kernel : 54273852 ^ (8957) % 160465489 = 92793041)
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 17 8957 8957 4895 ((160465489 - 1) / 2) 160465489 54273852 92793041 73550904 160465488 (by norm_num) (by decide +kernel)
          (by decide +kernel : 54273852 ^ (8957) % 160465489 = 92793041)
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 17 8957 8957 4895 ((160465489 - 1) / 2) 160465489 54273852 92793041 73550904 160465488 (by norm_num) (by decide +kernel)
          (by decide +kernel : 54273852 ^ (8957) % 160465489 = 92793041)
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 17 7313 7314 1214 ((160465489 - 1) / 3) 160465489 114380837 85152527 25906847 159941201 (by norm_num) (by decide +kernel)
          (by decide +kernel : 114380837 ^ (7314) % 160465489 = 85152527)
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 17 2906 2906 716 ((160465489 - 1) / 19) 160465489 150983888 123786865 31918552 40247444 (by norm_num) (by decide +kernel)
          (by decide +kernel : 150983888 ^ (2906) % 160465489 = 123786865)
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(by decide +kernel : 17 ^ ((160465489 - 1) / 175949) % 160465489 = 62510582)]; decide
      · show Nat.Prime 9036489073
        refine pratt 9036489073 10 [2, 2, 2, 2, 3, 13, 19, 762187] (by norm_num) ?_ (by norm_num) (pm_chunk 10 95060 95060 85472 (9036489073 - 1) 9036489073 8516225424 7176848842 4723831297 1 (by norm_num) (by decide +kernel)
          (by decide +kernel : 8516225424 ^ (95060) % 9036489073 = 7176848842)
          (by decide +kernel) (by decide +kernel)) ?_
        · intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
        · intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rw [(pm_chunk 10 67217 67218 52230 ((9036489073 - 1) / 2) 9036489073 2444057787 3889199150 5568366634 9036489072 (by norm_num) (by decide +kernel)
          (by decide +kernel : 2444057787 ^ (67218) % 9036489073 = 3889199150)
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 10 67217 67218 52230 ((9036489073 - 1) / 2) 9036489073 2444057787 3889199150 5568366634 9036489072 (by norm_num) (by decide +kernel)
          (by decide +kernel : 2444057787 ^ (67218) % 9036489073 = 3889199150)
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 10 67217 67218 52230 ((9036489073 - 1) / 2) 9036489073 2444057787 3889199150 5568366634 9036489072 (by norm_num) (by decide +kernel)
          (by decide +kernel : 2444057787 ^ (67218) % 9036489073 = 3889199150)
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 10 67217 67218 52230 ((9036489073 - 1) / 2) 9036489073 2444057787 3889199150 5568366634 9036489072 (by norm_num) (by decide +kernel)
          (by decide +kernel : 2444057787 ^ (67218) % 9036489073 = 3889199150)
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 10 54883 54883 19335 ((9036489073 - 1) / 3) 9036489073 7414971299 7319759162 635384276 364340438 (by norm_num) (by decide +kernel)
          (by decide +kernel : 7414971299 ^ (54883) % 9036489073 = 7319759162)
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 10 26365 26365 1319 ((9036489073 - 1) / 13) 9036489073 6292186919 3747338100 5121236317 2923178098 (by norm_num) (by decide +kernel)
          (by decide +kernel : 6292186919 ^ (26365) % 9036489073 = 3747338100)
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 10 21808 21808 15824 ((9036489073 - 1) / 19) 9036489073 3309911661 3315683545 5022038367 5621391368 (by norm_num) (by decide +kernel)
          (by decide +kernel : 3309911661 ^ (21808) % 9036489073 = 3315683545)
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(by decide +kernel : 10 ^ ((9036489073 - 1) / 762187) % 9036489073 = 4633477002)]; decide
      · show Nat.Prime 275415303169
        refine pratt 275415303169 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 19, 174763] (by norm_num) ?_ (by norm_num) (pm_chunk 7 524800 524800 263168 (275415303169 - 1) 275415303169 264241072632 269984091523 113844052230 1 (by norm_num) (by decide +kernel)
          (pm_chunk 264241072632 724 724 624 (524800) 275415303169 125932098609 195389327723 222181444612 269984091523 (by norm_num) (by decide +kernel)
          (by decide +kernel : 125932098609 ^ (724) % 275415303169 = 195389327723)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel)) ?_
        · intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
        · intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rw [(pm_chunk 7 371089 371090 234574 ((275415303169 - 1) / 2) 275415303169 204222348963 40971572553 119914171475 275415303168 (by norm_num) (by decide +kernel)
          (pm_chunk 204222348963 609 609 209 (371090) 275415303169 195092536446 163457065472 35738973559 40971572553 (by norm_num) (by decide +kernel)
          (by decide +kernel : 195092536446 ^ (609) % 275415303169 = 163457065472)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 7 371089 371090 234574 ((275415303169 - 1) / 2) 275415303169 204222348963 40971572553 119914171475 275415303168 (by norm_num) (by decide +kernel)
          (pm_chunk 204222348963 609 609 209 (371090) 275415303169 195092536446 163457065472 35738973559 40971572553 (by norm_num) (by decide +kernel)
          (by decide +kernel : 195092536446 ^ (609) % 275415303169 = 163457065472)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 7 371089 371090 234574 ((275415303169 - 1) / 2) 275415303169 204222348963 40971572553 119914171475 275415303168 (by norm_num) (by decide +kernel)
          (pm_chunk 204222348963 609 609 209 (371090) 275415303169 195092536446 163457065472 35738973559 40971572553 (by norm_num) (by decide +kernel)
          (by decide +kernel : 195092536446 ^ (609) % 275415303169 = 163457065472)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 7 371089 371090 234574 ((275415303169 - 1) / 2) 275415303169 204222348963 40971572553 119914171475 275415303168 (by norm_num) (by decide +kernel)
          (pm_chunk 204222348963 609 609 209 (371090) 275415303169 195092536446 163457065472 35738973559 40971572553 (by norm_num) (by decide +kernel)
          (by decide +kernel : 195092536446 ^ (609) % 275415303169 = 163457065472)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 7 371089 371090 234574 ((275415303169 - 1) / 2) 275415303169 204222348963 40971572553 119914171475 275415303168 (by norm_num) (by decide +kernel)
          (pm_chunk 204222348963 609 609 209 (371090) 275415303169 195092536446 163457065472 35738973559 40971572553 (by norm_num) (by decide +kernel)
          (by decide +kernel : 195092536446 ^ (609) % 275415303169 = 163457065472)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 7 371089 371090 234574 ((275415303169 - 1) / 2) 275415303169 204222348963 40971572553 119914171475 275415303168 (by norm_num) (by decide +kernel)
          (pm_chunk 204222348963 609 609 209 (371090) 275415303169 195092536446 163457065472 35738973559 40971572553 (by norm_num) (by decide +kernel)
          (by decide +kernel : 195092536446 ^ (609) % 275415303169 = 163457065472)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 7 371089 371090 234574 ((275415303169 - 1) / 2) 275415303169 204222348963 40971572553 119914171475 275415303168 (by norm_num) (by decide +kernel)
          (pm_chunk 204222348963 609 609 209 (371090) 275415303169 195092536446 163457065472 35738973559 40971572553 (by norm_num) (by decide +kernel)
          (by decide +kernel : 195092536446 ^ (609) % 275415303169 = 163457065472)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 7 371089 371090 234574 ((275415303169 - 1) / 2) 275415303169 204222348963 40971572553 119914171475 275415303168 (by norm_num) (by decide +kernel)
          (pm_chunk 204222348963 609 609 209 (371090) 275415303169 195092536446 163457065472 35738973559 40971572553 (by norm_num) (by decide +kernel)
          (by decide +kernel : 195092536446 ^ (609) % 275415303169 = 163457065472)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 7 371089 371090 234574 ((275415303169 - 1) / 2) 275415303169 204222348963 40971572553 119914171475 275415303168 (by norm_num) (by decide +kernel)
          (pm_chunk 204222348963 609 609 209 (371090) 275415303169 195092536446 163457065472 35738973559 40971572553 (by norm_num) (by decide +kernel)
          (by decide +kernel : 195092536446 ^ (609) % 275415303169 = 163457065472)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 7 371089 371090 234574 ((275415303169 - 1) / 2) 275415303169 204222348963 40971572553 119914171475 275415303168 (by norm_num) (by decide +kernel)
          (pm_chunk 204222348963 609 609 209 (371090) 275415303169 195092536446 163457065472 35738973559 40971572553 (by norm_num) (by decide +kernel)
          (by decide +kernel : 195092536446 ^ (609) % 275415303169 = 163457065472)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 7 302993 302994 40014 ((275415303169 - 1) / 3) 275415303169 63908526143 206187428410 248349437436 274877906943 (by norm_num) (by decide +kernel)
          (pm_chunk 63908526143 550 550 494 (302994) 275415303169 57909403556 236726071226 272700342048 206187428410 (by norm_num) (by decide +kernel)
          (by decide +kernel : 57909403556 ^ (550) % 275415303169 = 236726071226)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 7 302993 302994 40014 ((275415303169 - 1) / 3) 275415303169 63908526143 206187428410 248349437436 274877906943 (by norm_num) (by decide +kernel)
          (pm_chunk 63908526143 550 550 494 (302994) 275415303169 57909403556 236726071226 272700342048 206187428410 (by norm_num) (by decide +kernel)
          (by decide +kernel : 57909403556 ^ (550) % 275415303169 = 236726071226)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 7 302993 302994 40014 ((275415303169 - 1) / 3) 275415303169 63908526143 206187428410 248349437436 274877906943 (by norm_num) (by decide +kernel)
          (pm_chunk 63908526143 550 550 494 (302994) 275415303169 57909403556 236726071226 272700342048 206187428410 (by norm_num) (by decide +kernel)
          (by decide +kernel : 57909403556 ^ (550) % 275415303169 = 236726071226)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 7 302993 302994 40014 ((275415303169 - 1) / 3) 275415303169 63908526143 206187428410 248349437436 274877906943 (by norm_num) (by decide +kernel)
          (pm_chunk 63908526143 550 550 494 (302994) 275415303169 57909403556 236726071226 272700342048 206187428410 (by norm_num) (by decide +kernel)
          (by decide +kernel : 57909403556 ^ (550) % 275415303169 = 236726071226)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 7 120397 120397 104663 ((275415303169 - 1) / 19) 275415303169 12103897585 142025076647 241360446919 34393325632 (by norm_num) (by decide +kernel)
          (by decide +kernel : 12103897585 ^ (120397) % 275415303169 = 142025076647)
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(by decide +kernel : 7 ^ ((275415303169 - 1) / 174763) % 275415303169 = 163925434272)]; decide
      · show Nat.Prime 24517014940753
        refine pratt 24517014940753 15 [2, 2, 2, 2, 3, 17, 19, 2309, 684857] (by norm_num) ?_ (by norm_num) (pm_chunk 15 1048576 23381247 486480 (24517014940753 - 1) 24517014940753 18560974905534 7604844024131 7452978184253 1 (by norm_num) (by decide +kernel)
          (pm_chunk 18560974905534 4835 4835 4022 (23381247) 24517014940753 10676167958688 9850614836832 21734975123164 7604844024131 (by norm_num) (by decide +kernel)
          (by decide +kernel : 10676167958688 ^ (4835) % 24517014940753 = 9850614836832)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel)) ?_
        · intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
        · intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rw [(pm_chunk 15 1048576 11690623 767528 ((24517014940753 - 1) / 2) 24517014940753 18560974905534 296546770354 21812324303743 24517014940752 (by norm_num) (by decide +kernel)
          (pm_chunk 18560974905534 3419 3419 1062 (11690623) 24517014940753 12961601726823 15313633700612 18192670755641 296546770354 (by norm_num) (by decide +kernel)
          (by decide +kernel : 12961601726823 ^ (3419) % 24517014940753 = 15313633700612)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 15 1048576 11690623 767528 ((24517014940753 - 1) / 2) 24517014940753 18560974905534 296546770354 21812324303743 24517014940752 (by norm_num) (by decide +kernel)
          (pm_chunk 18560974905534 3419 3419 1062 (11690623) 24517014940753 12961601726823 15313633700612 18192670755641 296546770354 (by norm_num) (by decide +kernel)
          (by decide +kernel : 12961601726823 ^ (3419) % 24517014940753 = 15313633700612)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 15 1048576 11690623 767528 ((24517014940753 - 1) / 2) 24517014940753 18560974905534 296546770354 21812324303743 24517014940752 (by norm_num) (by decide +kernel)
          (pm_chunk 18560974905534 3419 3419 1062 (11690623) 24517014940753 12961601726823 15313633700612 18192670755641 296546770354 (by norm_num) (by decide +kernel)
          (by decide +kernel : 12961601726823 ^ (3419) % 24517014940753 = 15313633700612)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 15 1048576 11690623 767528 ((24517014940753 - 1) / 2) 24517014940753 18560974905534 296546770354 21812324303743 24517014940752 (by norm_num) (by decide +kernel)
          (pm_chunk 18560974905534 3419 3419 1062 (11690623) 24517014940753 12961601726823 15313633700612 18192670755641 296546770354 (by norm_num) (by decide +kernel)
          (by decide +kernel : 12961601726823 ^ (3419) % 24517014940753 = 15313633700612)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 15 1048576 7793749 162160 ((24517014940753 - 1) / 3) 24517014940753 18560974905534 12423677661985 4055073458808 12720463733448 (by norm_num) (by decide +kernel)
          (pm_chunk 18560974905534 2791 2792 1277 (7793749) 24517014940753 23106168921757 21642902294614 19664405192933 12423677661985 (by norm_num) (by decide +kernel)
          (by decide +kernel : 23106168921757 ^ (2792) % 24517014940753 = 21642902294614)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 15 1048576 1375367 522064 ((24517014940753 - 1) / 17) 24517014940753 18560974905534 13434342161663 6434642689817 3343716312210 (by norm_num) (by decide +kernel)
          (pm_chunk 18560974905534 1172 1173 611 (1375367) 24517014940753 16704494643869 9450294278480 9878949320020 13434342161663 (by norm_num) (by decide +kernel)
          (by decide +kernel : 16704494643869 ^ (1173) % 24517014940753 = 9450294278480)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 15 1048576 1230591 1018992 ((24517014940753 - 1) / 19) 24517014940753 18560974905534 14190213986419 15938042814491 256 (by norm_num) (by decide +kernel)
          (pm_chunk 18560974905534 1109 1109 710 (1230591) 24517014940753 12234489726507 21103172954958 10262366771234 14190213986419 (by norm_num) (by decide +kernel)
          (by decide +kernel : 12234489726507 ^ (1109) % 24517014940753 = 21103172954958)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 15 103043 103044 60036 ((24517014940753 - 1) / 2309) 24517014940753 689493032043 19696147321338 12761061350637 3585959404971 (by norm_num) (by decide +kernel)
          (by decide +kernel : 689493032043 ^ (103044) % 24517014940753 = 19696147321338)
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 15 5983 5983 2447 ((24517014940753 - 1) / 684857) 24517014940753 4792868832553 1728004628045 653912814412 22401471120913 (by norm_num) (by decide +kernel)
          (by decide +kernel : 4792868832553 ^ (5983) % 24517014940753 = 1728004628045)
          (by decide +kernel) (by decide +kernel))]; decide
      · show Nat.Prime 29034057164920993379000074993
        refine pratt 29034057164920993379000074993 10 [2, 2, 2, 2, 3, 19, 19, 709, 277789, 13438013, 633086353] (by norm_num) ?_ (by norm_num) (pm_chunk 10 1048576 27689034619256013278007 606960 (29034057164920993379000074993 - 1) 29034057164920993379000074993 4838538712201526873379575517 23183883276198829312187784669 14968559878550108719079408240 1 (by norm_num) (by decide +kernel)
          (pm_chunk 4838538712201526873379575517 45590 607348862014828104 16647 (27689034619256013278007) 29034057164920993379000074993 17066113036299923902955575112 12614147021757180167992261783 26280716033447641252531070564 23183883276198829312187784669 (by norm_num) (by decide +kernel)
          (pm_chunk 17066113036299923902955575112 44620 13611583639955 36004 (607348862014828104) 29034057164920993379000074993 28983267522357829574769581799 12544650256790822757983561120 15640361982206904148843203677 12614147021757180167992261783 (by norm_num) (by decide +kernel)
          (pm_chunk 28983267522357829574769581799 44150 308303140 8955 (13611583639955) 29034057164920993379000074993 19358261777459678127807720758 11811106468986987412040157236 2842932747453352686898595551 12544650256790822757983561120 (by norm_num) (by decide +kernel)
          (pm_chunk 19358261777459678127807720758 17558 17559 2218 (308303140) 29034057164920993379000074993 18879551005166166342573551884 24298096534021983305887235572 20309854791765671969612949288 11811106468986987412040157236 (by norm_num) (by decide +kernel)
          (by decide +kernel : 18879551005166166342573551884 ^ (17559) % 29034057164920993379000074993 = 24298096534021983305887235572)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel)) ?_
        · intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · refine pratt 633086353 5 [2, 2, 2, 2, 3, 3, 271, 16223] (by norm_num) ?_ (by norm_num) (pm_chunk 5 25161 25161 10431 (633086353 - 1) 633086353 176013083 414540797 390504134 1 (by norm_num) (by decide +kernel)
          (by decide +kernel : 176013083 ^ (25161) % 633086353 = 414540797)
          (by decide +kernel) (by decide +kernel)) ?_
            · intro r hr
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · norm_num
              · norm_num
              · norm_num
              · norm_num
              · norm_num
              · norm_num
              · norm_num
              · norm_num
            · intro r hr
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · rw [(pm_chunk 5 17791 17792 5704 ((633086353 - 1) / 2) 633086353 114552221 281547410 113641242 633086352 (by norm_num) (by decide +kernel)
          (by decide +kernel : 114552221 ^ (17792) % 633086353 = 281547410)
          (by decide +kernel) (by decide +kernel))]; decide
              · rw [(pm_chunk 5 17791 17792 5704 ((633086353 - 1) / 2) 633086353 114552221 281547410 113641242 633086352 (by norm_num) (by decide +kernel)
          (by decide +kernel : 114552221 ^ (17792) % 633086353 = 281547410)
          (by decide +kernel) (by decide +kernel))]; decide
              · rw [(pm_chunk 5 17791 17792 5704 ((633086353 - 1) / 2) 633086353 114552221 281547410 113641242 633086352 (by norm_num) (by decide +kernel)
          (by decide +kernel : 114552221 ^ (17792) % 633086353 = 281547410)
          (by decide +kernel) (by decide +kernel))]; decide
              · rw [(pm_chunk 5 17791 17792 5704 ((633086353 - 1) / 2) 633086353 114552221 281547410 113641242 633086352 (by norm_num) (by decide +kernel)
          (by decide +kernel : 114552221 ^ (17792) % 633086353 = 281547410)
          (by decide +kernel) (by decide +kernel))]; decide
              · rw [(pm_chunk 5 14526 14527 9582 ((633086353 - 1) / 3) 633086353 422054605 37654300 237744158 14222671 (by norm_num) (by decide +kernel)
          (by decide +kernel : 422054605 ^ (14527) % 633086353 = 37654300)
          (by decide +kernel) (by decide +kernel))]; decide
              · rw [(pm_chunk 5 14526 14527 9582 ((633086353 - 1) / 3) 633086353 422054605 37654300 237744158 14222671 (by norm_num) (by decide +kernel)
          (by decide +kernel : 422054605 ^ (14527) % 633086353 = 37654300)
          (by decide +kernel) (by decide +kernel))]; decide
              · rw [(by decide +kernel : 5 ^ ((633086353 - 1) / 271) % 633086353 = 538478930)]; decide
              · rw [(by decide +kernel : 5 ^ ((633086353 - 1) / 16223) % 633086353 = 328898934)]; decide
        · intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rw [(pm_chunk 10 1048576 13844517309628006639003 827768 ((29034057164920993379000074993 - 1) / 2) 29034057164920993379000074993 4838538712201526873379575517 2876561556616125636942863617 9692534681628096414649912503 29034057164920993379000074992 (by norm_num) (by decide +kernel)
          (pm_chunk 4838538712201526873379575517 45590 303674431007414052 8323 (13844517309628006639003) 29034057164920993379000074993 17066113036299923902955575112 3370573072320855570025733041 1036022254169394863145392777 2876561556616125636942863617 (by norm_num) (by decide +kernel)
          (pm_chunk 17066113036299923902955575112 44620 6805791819977 40312 (303674431007414052) 29034057164920993379000074993 28983267522357829574769581799 12437929092289630000520899146 475885664788745764102063287 3370573072320855570025733041 (by norm_num) (by decide +kernel)
          (pm_chunk 28983267522357829574769581799 44150 154151570 4477 (6805791819977) 29034057164920993379000074993 19358261777459678127807720758 27658868334641389325886345790 21745491696811872898511556726 12437929092289630000520899146 (by norm_num) (by decide +kernel)
          (pm_chunk 19358261777459678127807720758 12415 12416 6930 (154151570) 29034057164920993379000074993 17090671830294552340095809640 25921188213664420682031376599 28680305652125807082698516883 27658868334641389325886345790 (by norm_num) (by decide +kernel)
          (by decide +kernel : 17090671830294552340095809640 ^ (12416) % 29034057164920993379000074993 = 25921188213664420682031376599)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 10 1048576 13844517309628006639003 827768 ((29034057164920993379000074993 - 1) / 2) 29034057164920993379000074993 4838538712201526873379575517 2876561556616125636942863617 9692534681628096414649912503 29034057164920993379000074992 (by norm_num) (by decide +kernel)
          (pm_chunk 4838538712201526873379575517 45590 303674431007414052 8323 (13844517309628006639003) 29034057164920993379000074993 17066113036299923902955575112 3370573072320855570025733041 1036022254169394863145392777 2876561556616125636942863617 (by norm_num) (by decide +kernel)
          (pm_chunk 17066113036299923902955575112 44620 6805791819977 40312 (303674431007414052) 29034057164920993379000074993 28983267522357829574769581799 12437929092289630000520899146 475885664788745764102063287 3370573072320855570025733041 (by norm_num) (by decide +kernel)
          (pm_chunk 28983267522357829574769581799 44150 154151570 4477 (6805791819977) 29034057164920993379000074993 19358261777459678127807720758 27658868334641389325886345790 21745491696811872898511556726 12437929092289630000520899146 (by norm_num) (by decide +kernel)
          (pm_chunk 19358261777459678127807720758 12415 12416 6930 (154151570) 29034057164920993379000074993 17090671830294552340095809640 25921188213664420682031376599 28680305652125807082698516883 27658868334641389325886345790 (by norm_num) (by decide +kernel)
          (by decide +kernel : 17090671830294552340095809640 ^ (12416) % 29034057164920993379000074993 = 25921188213664420682031376599)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 10 1048576 13844517309628006639003 827768 ((29034057164920993379000074993 - 1) / 2) 29034057164920993379000074993 4838538712201526873379575517 2876561556616125636942863617 9692534681628096414649912503 29034057164920993379000074992 (by norm_num) (by decide +kernel)
          (pm_chunk 4838538712201526873379575517 45590 303674431007414052 8323 (13844517309628006639003) 29034057164920993379000074993 17066113036299923902955575112 3370573072320855570025733041 1036022254169394863145392777 2876561556616125636942863617 (by norm_num) (by decide +kernel)
          (pm_chunk 17066113036299923902955575112 44620 6805791819977 40312 (303674431007414052) 29034057164920993379000074993 28983267522357829574769581799 12437929092289630000520899146 475885664788745764102063287 3370573072320855570025733041 (by norm_num) (by decide +kernel)
          (pm_chunk 28983267522357829574769581799 44150 154151570 4477 (6805791819977) 29034057164920993379000074993 19358261777459678127807720758 27658868334641389325886345790 21745491696811872898511556726 12437929092289630000520899146 (by norm_num) (by decide +kernel)
          (pm_chunk 19358261777459678127807720758 12415 12416 6930 (154151570) 29034057164920993379000074993 17090671830294552340095809640 25921188213664420682031376599 28680305652125807082698516883 27658868334641389325886345790 (by norm_num) (by decide +kernel)
          (by decide +kernel : 17090671830294552340095809640 ^ (12416) % 29034057164920993379000074993 = 25921188213664420682031376599)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 10 1048576 13844517309628006639003 827768 ((29034057164920993379000074993 - 1) / 2) 29034057164920993379000074993 4838538712201526873379575517 2876561556616125636942863617 9692534681628096414649912503 29034057164920993379000074992 (by norm_num) (by decide +kernel)
          (pm_chunk 4838538712201526873379575517 45590 303674431007414052 8323 (13844517309628006639003) 29034057164920993379000074993 17066113036299923902955575112 3370573072320855570025733041 1036022254169394863145392777 2876561556616125636942863617 (by norm_num) (by decide +kernel)
          (pm_chunk 17066113036299923902955575112 44620 6805791819977 40312 (303674431007414052) 29034057164920993379000074993 28983267522357829574769581799 12437929092289630000520899146 475885664788745764102063287 3370573072320855570025733041 (by norm_num) (by decide +kernel)
          (pm_chunk 28983267522357829574769581799 44150 154151570 4477 (6805791819977) 29034057164920993379000074993 19358261777459678127807720758 27658868334641389325886345790 21745491696811872898511556726 12437929092289630000520899146 (by norm_num) (by decide +kernel)
          (pm_chunk 19358261777459678127807720758 12415 12416 6930 (154151570) 29034057164920993379000074993 17090671830294552340095809640 25921188213664420682031376599 28680305652125807082698516883 27658868334641389325886345790 (by norm_num) (by decide +kernel)
          (by decide +kernel : 17090671830294552340095809640 ^ (12416) % 29034057164920993379000074993 = 25921188213664420682031376599)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 10 1048576 9229678206418671092669 202320 ((29034057164920993379000074993 - 1) / 3) 29034057164920993379000074993 4838538712201526873379575517 28581583672236570547925210653 6415663332308258137779036354 75557863725914323419135 (by norm_num) (by decide +kernel)
          (pm_chunk 4838538712201526873379575517 45590 202449620671609368 5549 (9229678206418671092669) 29034057164920993379000074993 17066113036299923902955575112 12774721831567314648120661004 28890307879298558863271461678 28581583672236570547925210653 (by norm_num) (by decide +kernel)
          (pm_chunk 17066113036299923902955575112 44620 4537194546651 41748 (202449620671609368) 29034057164920993379000074993 28983267522357829574769581799 25501882977652876378905833924 20559288676830217729134042344 12774721831567314648120661004 (by norm_num) (by decide +kernel)
          (pm_chunk 28983267522357829574769581799 44150 102767713 17701 (4537194546651) 29034057164920993379000074993 19358261777459678127807720758 952684658951954777054085988 10553345654574072198840741534 25501882977652876378905833924 (by norm_num) (by decide +kernel)
          (pm_chunk 19358261777459678127807720758 10137 10137 8944 (102767713) 29034057164920993379000074993 15644098676215375897402043111 10821467451526568379048893575 25922783017712050659961897021 952684658951954777054085988 (by norm_num) (by decide +kernel)
          (by decide +kernel : 15644098676215375897402043111 ^ (10137) % 29034057164920993379000074993 = 10821467451526568379048893575)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 10 1048576 1457317611539790172526 749392 ((29034057164920993379000074993 - 1) / 19) 29034057164920993379000074993 4838538712201526873379575517 7661860133487110772016958484 20556644859595348536243415106 25469452184577168294128383440 (by norm_num) (by decide +kernel)
          (pm_chunk 4838538712201526873379575517 45590 31965729579727794 44066 (1457317611539790172526) 29034057164920993379000074993 17066113036299923902955575112 15002201541352538008775838211 18082027057664568605501753309 7661860133487110772016958484 (by norm_num) (by decide +kernel)
          (pm_chunk 17066113036299923902955575112 44620 716399138945 1894 (31965729579727794) 29034057164920993379000074993 28983267522357829574769581799 22261640872511513752873951594 1278041735227445183243724730 15002201541352538008775838211 (by norm_num) (by decide +kernel)
          (pm_chunk 28983267522357829574769581799 44150 16226481 2795 (716399138945) 29034057164920993379000074993 19358261777459678127807720758 20593947031469558349044063134 26722744363345035328447562207 22261640872511513752873951594 (by norm_num) (by decide +kernel)
          (pm_chunk 19358261777459678127807720758 4028 4028 1697 (16226481) 29034057164920993379000074993 19821044617116958206314988041 2274182507290316529194176625 13211162184280213180844583994 20593947031469558349044063134 (by norm_num) (by decide +kernel)
          (by decide +kernel : 19821044617116958206314988041 ^ (4028) % 29034057164920993379000074993 = 2274182507290316529194176625)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 10 1048576 1457317611539790172526 749392 ((29034057164920993379000074993 - 1) / 19) 29034057164920993379000074993 4838538712201526873379575517 7661860133487110772016958484 20556644859595348536243415106 25469452184577168294128383440 (by norm_num) (by decide +kernel)
          (pm_chunk 4838538712201526873379575517 45590 31965729579727794 44066 (1457317611539790172526) 29034057164920993379000074993 17066113036299923902955575112 15002201541352538008775838211 18082027057664568605501753309 7661860133487110772016958484 (by norm_num) (by decide +kernel)
          (pm_chunk 17066113036299923902955575112 44620 716399138945 1894 (31965729579727794) 29034057164920993379000074993 28983267522357829574769581799 22261640872511513752873951594 1278041735227445183243724730 15002201541352538008775838211 (by norm_num) (by decide +kernel)
          (pm_chunk 28983267522357829574769581799 44150 16226481 2795 (716399138945) 29034057164920993379000074993 19358261777459678127807720758 20593947031469558349044063134 26722744363345035328447562207 22261640872511513752873951594 (by norm_num) (by decide +kernel)
          (pm_chunk 19358261777459678127807720758 4028 4028 1697 (16226481) 29034057164920993379000074993 19821044617116958206314988041 2274182507290316529194176625 13211162184280213180844583994 20593947031469558349044063134 (by norm_num) (by decide +kernel)
          (by decide +kernel : 19821044617116958206314988041 ^ (4028) % 29034057164920993379000074993 = 2274182507290316529194176625)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 10 1048576 39053645443238382620 632368 ((29034057164920993379000074993 - 1) / 709) 29034057164920993379000074993 4838538712201526873379575517 19187732631788546338408339333 26805483800090842288246607956 5052691197126744673794850634 (by norm_num) (by decide +kernel)
          (pm_chunk 4838538712201526873379575517 45590 856627449950392 11340 (39053645443238382620) 29034057164920993379000074993 17066113036299923902955575112 17361207986225498656910412511 7154255665672100848861463778 19187732631788546338408339333 (by norm_num) (by decide +kernel)
          (pm_chunk 17066113036299923902955575112 44620 19198284400 22392 (856627449950392) 29034057164920993379000074993 28983267522357829574769581799 12637204302327590536205995925 1863098630155117374030919180 17361207986225498656910412511 (by norm_num) (by decide +kernel)
          (pm_chunk 28983267522357829574769581799 44150 434842 10100 (19198284400) 29034057164920993379000074993 19358261777459678127807720758 18160690013768209565370191141 14016837297631861181693180546 12637204302327590536205995925 (by norm_num) (by decide +kernel)
          (pm_chunk 19358261777459678127807720758 659 659 561 (434842) 29034057164920993379000074993 27899483691422294963271665909 12993520818348722690064649054 1649159920438451998468640761 18160690013768209565370191141 (by norm_num) (by decide +kernel)
          (by decide +kernel : 27899483691422294963271665909 ^ (659) % 29034057164920993379000074993 = 12993520818348722690064649054)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 10 1048576 99676497698814615 723888 ((29034057164920993379000074993 - 1) / 277789) 29034057164920993379000074993 4838538712201526873379575517 28615250635587793310389321308 23071318781212045047100991380 15703119226932387622554874673 (by norm_num) (by decide +kernel)
          (pm_chunk 4838538712201526873379575517 45590 2186367574003 17845 (99676497698814615) 29034057164920993379000074993 17066113036299923902955575112 17324569666439801365735367639 5379426997290604293152806204 28615250635587793310389321308 (by norm_num) (by decide +kernel)
          (pm_chunk 17066113036299923902955575112 44620 48999721 22983 (2186367574003) 29034057164920993379000074993 28983267522357829574769581799 9482917049421816803111862156 11236528838918676741073014724 17324569666439801365735367639 (by norm_num) (by decide +kernel)
          (pm_chunk 28983267522357829574769581799 6999 7000 6721 (48999721) 29034057164920993379000074993 12035474049597439407518677443 16860925383792211909171376138 12410908786836821432114768012 9482917049421816803111862156 (by norm_num) (by decide +kernel)
          (by decide +kernel : 12035474049597439407518677443 ^ (7000) % 29034057164920993379000074993 = 16860925383792211909171376138)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 10 1048576 2060500657296284 314800 ((29034057164920993379000074993 - 1) / 13438013) 29034057164920993379000074993 4838538712201526873379575517 14096394414243957879913839389 14650909088277204358711103885 27446786868029991184625947911 (by norm_num) (by decide +kernel)
          (pm_chunk 4838538712201526873379575517 45590 45196329398 41464 (2060500657296284) 29034057164920993379000074993 17066113036299923902955575112 12445489729303030682669887195 21349641230899049823945391920 14096394414243957879913839389 (by norm_num) (by decide +kernel)
          (pm_chunk 17066113036299923902955575112 44620 1012916 17478 (45196329398) 29034057164920993379000074993 28983267522357829574769581799 24686329518107578994647151309 26160448789819095964843926469 12445489729303030682669887195 (by norm_num) (by decide +kernel)
          (pm_chunk 28983267522357829574769581799 1006 1006 880 (1012916) 29034057164920993379000074993 3129044868321839238798609138 18529948471694800311325630979 13633214997837840249801663896 24686329518107578994647151309 (by norm_num) (by decide +kernel)
          (by decide +kernel : 3129044868321839238798609138 ^ (1006) % 29034057164920993379000074993 = 18529948471694800311325630979)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))]; decide
          · rw [(pm_chunk 10 1048576 43736584255917 498672 ((29034057164920993379000074993 - 1) / 633086353) 29034057164920993379000074993 4838538712201526873379575517 4175250389201349999947205496 14661592688827061695873222593 3747174278395253702018380767 (by norm_num) (by decide +kernel)
          (pm_chunk 4838538712201526873379575517 45590 959346002 24737 (43736584255917) 29034057164920993379000074993 17066113036299923902955575112 7721506174695415168679851195 15708146084839114699893348209 4175250389201349999947205496 (by norm_num) (by decide +kernel)
          (pm_chunk 17066113036299923902955575112 30973 30973 19273 (959346002) 29034057164920993379000074993 20643109842786721175829434795 26850024881107360171591051861 10956218107130852344158617727 7721506174695415168679851195 (by norm_num) (by decide +kernel)
          (by decide +kernel : 20643109842786721175829434795 ^ (30973) % 29034057164920993379000074993 = 26850024881107360171591051861)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))]; decide
  · rw [List.forall_mem_append]
    refine ⟨by decide +kernel, hfacts_of 19 4 _ (fun q m g z w ht => ?_)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ht
    rcases ht with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨(pm_chunk 19 4478 4479 1224 (20058186) 160465489 26707328 145555015 58561253 127439358 (by norm_num) (by decide +kernel)
          (by decide +kernel : 26707328 ^ (4479) % 160465489 = 145555015)
          (by decide +kernel) (by decide +kernel)),
        (pm_chunk 24 4478 4479 1224 (20058186) 160465489 137774818 52922237 158252909 33026131 (by norm_num) (by decide +kernel)
          (by decide +kernel : 137774818 ^ (4479) % 160465489 = 52922237)
          (by decide +kernel) (by decide +kernel)),
        by decide +kernel, by decide⟩
    · exact ⟨(pm_chunk 19 33608 33609 29862 (1129561134) 9036489073 4020970115 6233204813 8166048088 7811365540 (by norm_num) (by decide +kernel)
          (by decide +kernel : 4020970115 ^ (33609) % 9036489073 = 6233204813)
          (by decide +kernel) (by decide +kernel)),
        (pm_chunk 24 33608 33609 29862 (1129561134) 9036489073 6003755777 3916675542 8588834563 9036489072 (by norm_num) (by decide +kernel)
          (by decide +kernel : 6003755777 ^ (33609) % 9036489073 = 3916675542)
          (by decide +kernel) (by decide +kernel)),
        by decide +kernel, by decide⟩
    · exact ⟨(pm_chunk 19 41232 41232 16640 (1700094464) 275415303169 260711187519 84150163277 145530054658 1 (by norm_num) (by decide +kernel)
          (by decide +kernel : 260711187519 ^ (41232) % 275415303169 = 84150163277)
          (by decide +kernel) (by decide +kernel)),
        (pm_chunk 24 41232 41232 16640 (1700094464) 275415303169 39738719080 125037528352 199731059167 144199154709 (by norm_num) (by decide +kernel)
          (by decide +kernel : 39738719080 ^ (41232) % 275415303169 = 125037528352)
          (by decide +kernel) (by decide +kernel)),
        by decide +kernel, by decide⟩
    · exact ⟨(pm_chunk 19 838860 3653323 335814 (3064626867594) 24517014940753 17013675136286 21371011552949 12184497176048 24242137033809 (by norm_num) (by decide +kernel)
          (pm_chunk 17013675136286 1911 1911 1402 (3653323) 24517014940753 6527696445829 6137615629959 14376955194731 21371011552949 (by norm_num) (by decide +kernel)
          (by decide +kernel : 6527696445829 ^ (1911) % 24517014940753 = 6137615629959)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel)),
        (pm_chunk 24 838860 3653323 335814 (3064626867594) 24517014940753 12144671858565 7277748204414 20278701188953 24242137033809 (by norm_num) (by decide +kernel)
          (pm_chunk 12144671858565 1911 1911 1402 (3653323) 24517014940753 9066078135212 1047457955233 12463532065221 7277748204414 (by norm_num) (by decide +kernel)
          (by decide +kernel : 9066078135212 ^ (1911) % 24517014940753 = 1047457955233)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel)),
        by decide +kernel, by decide⟩
    · exact ⟨(pm_chunk 19 838860 2884277190166912375028 684836 (2419504763743416114916672916) 29034057164920993379000074993 6400013304582100101911767671 4218043075987429692635558008 6667679093322557214564011430 1 (by norm_num) (by decide +kernel)
          (pm_chunk 6400013304582100101911767671 45100 63952931045829542 30828 (2884277190166912375028) 29034057164920993379000074993 16619721872038694614629462547 15957467546297841922753301950 10442980534103177476319950081 4218043075987429692635558008 (by norm_num) (by decide +kernel)
          (pm_chunk 16619721872038694614629462547 44620 1433279494527 34802 (63952931045829542) 29034057164920993379000074993 19682085479390761984901283923 5739106829656441110168559520 1666770380363499962786333786 15957467546297841922753301950 (by norm_num) (by decide +kernel)
          (pm_chunk 19682085479390761984901283923 44620 32121907 4187 (1433279494527) 29034057164920993379000074993 10223849966287322601834246340 12204652553692873680756896450 19637339762043872695770335223 5739106829656441110168559520 (by norm_num) (by decide +kernel)
          (pm_chunk 10223849966287322601834246340 5667 5668 1351 (32121907) 29034057164920993379000074993 9629711071823165605327769257 17109249370620333364099390778 24225697728359024350995727253 12204652553692873680756896450 (by norm_num) (by decide +kernel)
          (by decide +kernel : 9629711071823165605327769257 ^ (5668) % 29034057164920993379000074993 = 17109249370620333364099390778)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel)),
        (pm_chunk 24 838860 2884277190166912375028 684836 (2419504763743416114916672916) 29034057164920993379000074993 17078845763701153819482940396 10391693452607571173329409523 4026968174325411726937995639 75557863725914323419135 (by norm_num) (by decide +kernel)
          (pm_chunk 17078845763701153819482940396 44620 64640905203202877 3288 (2884277190166912375028) 29034057164920993379000074993 28521393285609756829887216722 6665003242026234699673903520 19905616394018722629480571925 10391693452607571173329409523 (by norm_num) (by decide +kernel)
          (pm_chunk 28521393285609756829887216722 44150 1464120163152 42077 (64640905203202877) 29034057164920993379000074993 13466221997562968893701698341 2777666090855242613541350330 6111256081621342705345379815 6665003242026234699673903520 (by norm_num) (by decide +kernel)
          (pm_chunk 13466221997562968893701698341 44620 32813091 42732 (1464120163152) 29034057164920993379000074993 6408874569714964552704933731 10134290341090390679242866133 3546386340918048936612511432 2777666090855242613541350330 (by norm_num) (by decide +kernel)
          (pm_chunk 6408874569714964552704933731 5728 5728 3107 (32813091) 29034057164920993379000074993 99879961527825609986784762 18064911065958937688809886456 23676886806966207183472867446 10134290341090390679242866133 (by norm_num) (by decide +kernel)
          (by decide +kernel : 99879961527825609986784762 ^ (5728) % 29034057164920993379000074993 = 18064911065958937688809886456)
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (by decide +kernel)),
        by decide +kernel, by decide⟩


end F2TwentyFour

theorem OMA.solution : OMA.R_oeis_a000215_R2_H4_R1_H2_R1.H1 := by
  rintro p k (rfl | rfl | rfl) hk
  · exact F2TwentyFour.twentyfour_five_fails k hk
  · exact F2TwentyFour.twentyfour_seven_fails k hk
  · exact F2TwentyFour.twentyfour_nineteen_fails k hk
