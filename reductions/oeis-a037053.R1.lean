import OMAStatements.S_oeis_a037053

-- Reduction oeis-a037053.R1 of A037053
-- Credit: @para1lel
-- The OEIS b-file supplies short witnesses. Every prime and zero count is checked in Lean.

namespace OMA.R_oeis_a037053_R1

open OMA.S_oeis_a037053

private theorem digits_length (p : ℕ) :
    (Nat.digits 10 p).length = (Nat.digits 10 p).count 0 + nonzeroDigits p := by
  have heq : (fun d : ℕ => d == 0) = fun d => decide (d = 0) := by
    funext d
    by_cases h : d = 0 <;> simp [h]
  simpa [nonzeroDigits, List.count_eq_countP, List.countP_eq_length_filter, heq] using
    (List.length_eq_length_filter_add (l := Nat.digits 10 p) (fun d => decide (d = 0)))

private theorem short_prime {n p q : ℕ} (hp : IsLeastPrimeWithNZeros n p)
    (hq : q.Prime) (hz : (Nat.digits 10 q).count 0 = n) (hbound : q < 10 ^ (n + 3)) :
    nonzeroDigits p ≤ 3 := by
  have hle : p ≤ q := by
    by_contra! h
    exact hp.2.2 q h hq hz
  have hpbound := hle.trans_lt hbound
  have hpow := Nat.base_pow_length_digits_le 10 p (by decide) hp.1.ne_zero
  have hlt : 10 ^ (Nat.digits 10 p).length < 10 ^ (n + 4) := by
    refine hpow.trans_lt ?_
    rw [show n + 4 = (n + 3) + 1 by omega, pow_succ, Nat.mul_comm (10 ^ (n + 3)) 10]
    exact Nat.mul_lt_mul_of_pos_left hpbound (show 0 < 10 by decide)
  have hlen : (Nat.digits 10 p).length < n + 4 := by
    by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 10) h)) hlt
  rw [digits_length, hp.2.1] at hlen
  omega

private def powMod (n a e : ℕ) : ℕ :=
  if e = 0 then 1 % n else
    let r := powMod n a (e / 2)
    (r * r * (if e % 2 = 0 then 1 else a)) % n
termination_by e
decreasing_by omega

private theorem powMod_eq (n a e : ℕ) : powMod n a e = a ^ e % n := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [powMod]
    split
    · rename_i h
      subst e
      rfl
    · rw [ih (e / 2) (by omega)]
      have hb : (if e % 2 = 0 then 1 else a) = a ^ (e % 2) := by
        rcases (show e % 2 = 0 ∨ e % 2 = 1 by omega) with hz | ho
        · simp [hz]
        · simp [ho]
      rw [hb]
      let u := a ^ (e / 2)
      change (u % n * (u % n) * a ^ (e % 2)) % n = a ^ e % n
      rw [← Nat.mod_mul_mod (u % n * (u % n)), ← Nat.mul_mod, Nat.mod_mul_mod]
      dsimp [u]
      rw [← pow_add, ← pow_add, show e / 2 + e / 2 + e % 2 = e by omega]

private theorem powMod_eq_one {p a e : ℕ} (hp : 1 < p) :
    (a : ZMod p) ^ e = 1 ↔ powMod p a e = 1 := by
  rw [powMod_eq, ← Nat.cast_pow, ← (Nat.cast_one (R := ZMod p))]
  rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hp]

private abbrev PrimeRow := ℕ × ℕ × List (ℕ × ℕ)

private def factorProduct (factors : List (ℕ × ℕ)) : ℕ :=
  (factors.map fun (q, e) => q ^ e).prod

private theorem mem_factor_of_dvd {p : ℕ} (hp : p.Prime) {fs : List (ℕ × ℕ)}
    (hfs : ∀ x ∈ fs, x.1.Prime) (hd : p ∣ factorProduct fs) : ∃ e, (p, e) ∈ fs := by
  induction fs with
  | nil => simp [factorProduct, hp.ne_one] at hd
  | cons x fs ih =>
    obtain ⟨q, e⟩ := x
    rw [factorProduct, List.map_cons, List.prod_cons, hp.dvd_mul] at hd
    rcases hd with hd | hd
    · have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hfs (q, e) (by simp))).mp
        (hp.dvd_of_dvd_pow hd)
      subst q
      exact ⟨e, by simp⟩
    · obtain ⟨j, hj⟩ := ih (fun t ht => hfs t (List.mem_cons_of_mem _ ht)) hd
      exact ⟨j, List.mem_cons_of_mem _ hj⟩

private def verifyPrime (known : List ℕ) (row : PrimeRow) : Bool :=
  let (p, a, fs) := row
  decide (1 < p) && decide (factorProduct fs = p - 1) &&
    fs.all (fun (q, _) => known.contains q) && (powMod p a (p - 1) == 1) &&
    fs.all (fun (q, _) => powMod p a ((p - 1) / q) != 1)

private theorem verifyPrime_sound {known : List ℕ} (hk : ∀ p ∈ known, Nat.Prime p)
    {p a : ℕ} {fs : List (ℕ × ℕ)} (h : verifyPrime known (p, a, fs) = true) : p.Prime := by
  simp only [verifyPrime, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hp, hprod⟩, hknown⟩, hone⟩, hne⟩ := h
  refine lucas_primality p (a : ZMod p) ((powMod_eq_one hp).mpr hone) ?_
  intro q hq hd hbad
  obtain ⟨e, he⟩ := mem_factor_of_dvd hq
    (fun (t, j) ht => hk t (List.contains_iff_mem.mp (List.all_eq_true.mp hknown (t, j) ht)))
    (hprod ▸ hd)
  have htest : powMod p a ((p - 1) / q) ≠ 1 := by
    simpa only [bne_iff_ne] using List.all_eq_true.mp hne (q, e) he
  exact htest ((powMod_eq_one hp).mp hbad)

private def verifyPrimes : List ℕ → List PrimeRow → Bool
  | _, [] => true
  | known, row :: rows => verifyPrime known row && verifyPrimes (row.1 :: known) rows

private theorem verifyPrimes_sound {known : List ℕ} (hk : ∀ p ∈ known, Nat.Prime p)
    {rows : List PrimeRow} (hr : verifyPrimes known rows = true) :
    ∀ p ∈ rows.map Prod.fst, Nat.Prime p := by
  induction rows generalizing known with
  | nil => simp
  | cons row rows ih =>
    obtain ⟨p, a, fs⟩ := row
    simp only [verifyPrimes, Bool.and_eq_true] at hr
    have hp := verifyPrime_sound hk hr.1
    have hk' : ∀ q ∈ p :: known, Nat.Prime q := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hp
      · exact hk q hq
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp
    · exact ih hk' hr.2 q hq

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 29, 31, 37, 41, 43, 53, 59, 61, 67, 73, 89, 101, 127, 131, 137, 139,
   167, 191, 197, 199, 257, 331, 353, 449, 491, 499, 557, 569, 571, 641, 743, 809, 929, 947, 1009,
   1409, 1427, 1543, 2087, 2143, 2213, 2251, 2381, 2689, 2753, 3313, 4049, 4219, 4243, 4799, 4861,
   5801, 6379, 7253, 7687, 8747, 9901, 10007, 11161, 12541, 13297, 14011, 17041, 26203, 37049,
   39979, 50411, 52579, 55807, 58231, 65701, 69857, 80651]

private def certificateRows : List PrimeRow :=
  [(100003, 2, [(2, 1), (3, 1), (7, 1), (2381, 1)]),
   (101833, 5, [(2, 3), (3, 1), (4243, 1)]),
   (148721, 6, [(2, 4), (5, 1), (11, 1), (13, 2)]),
   (166667, 2, [(2, 1), (167, 1), (499, 1)]),
   (178613, 3, [(2, 2), (7, 1), (6379, 1)]),
   (234931, 3, [(2, 1), (3, 1), (5, 1), (41, 1), (191, 1)]),
   (333667, 2, [(2, 1), (3, 3), (37, 1), (167, 1)]),
   (445847, 5, [(2, 1), (29, 1), (7687, 1)]),
   (459691, 3, [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (199, 1)]),
   (483907, 2, [(2, 1), (3, 1), (80651, 1)]),
   (616673, 3, [(2, 5), (7, 1), (2753, 1)]),
   (831433, 10, [(2, 3), (3, 1), (7, 3), (101, 1)]),
   (909091, 7, [(2, 1), (3, 3), (5, 1), (7, 1), (13, 1), (37, 1)]),
   (1000003, 2, [(2, 1), (3, 1), (166667, 1)]),
   (1240387, 2, [(2, 1), (3, 1), (7, 2), (4219, 1)]),
   (1543067, 2, [(2, 1), (7, 1), (19, 1), (5801, 1)]),
   (8477561, 15, [(2, 3), (5, 1), (7, 1), (13, 1), (17, 1), (137, 1)]),
   (20000003, 2, [(2, 1), (11, 1), (909091, 1)]),
   (99990001, 13, [(2, 4), (3, 2), (5, 4), (11, 1), (101, 1)]),
   (100000007, 5, [(2, 1), (491, 1), (101833, 1)]),
   (108924061, 14, [(2, 2), (3, 1), (5, 1), (7, 2), (37049, 1)]),
   (111188507, 2, [(2, 1), (11, 1), (13, 1), (31, 1), (12541, 1)]),
   (186038059, 3, [(2, 1), (3, 1), (2213, 1), (14011, 1)]),
   (199388957, 2, [(2, 2), (13, 1), (947, 1), (4049, 1)]),
   (500000003, 2, [(2, 1), (41, 2), (148721, 1)]),
   (594085421, 3, [(2, 2), (5, 1), (43, 1), (331, 1), (2087, 1)]),
   (1000000007, 5, [(2, 1), (500000003, 1)]),
   (1017307321, 31, [(2, 3), (3, 1), (5, 1), (8477561, 1)]),
   (1724137931, 2, [(2, 1), (5, 1), (139, 1), (1240387, 1)]),
   (1742088671, 7, [(2, 1), (5, 1), (7, 2), (43, 1), (89, 1), (929, 1)]),
   (4033881101, 2, [(2, 2), (5, 2), (1009, 1), (39979, 1)]),
   (4622767481, 3, [(2, 3), (5, 1), (139, 1), (831433, 1)]),
   (8740842787, 2, [(2, 1), (3, 3), (13, 1), (53, 1), (234931, 1)]),
   (30000000001, 29, [(2, 10), (3, 1), (5, 10)]),
   (52445056723, 11, [(2, 1), (3, 1), (8740842787, 1)]),
   (83686681651, 3, [(2, 1), (3, 1), (5, 2), (11, 1), (13, 1), (67, 1), (58231, 1)]),
   (100000000003, 2, [(2, 1), (3, 1), (7, 1), (1543, 1), (1543067, 1)]),
   (965250965251, 2, [(2, 1), (3, 3), (5, 3), (11, 1), (13, 1), (101, 1), (9901, 1)]),
   (1387606750951, 7, [(2, 1), (3, 1), (5, 2), (7, 1), (2143, 1), (616673, 1)]),
   (2000000000003, 2, [(2, 1), (73, 1), (137, 1), (99990001, 1)]),
   (2936665441529, 3, [(2, 3), (7, 1), (13, 1), (4033881101, 1)]),
   (40000000000001, 3, [(2, 15), (5, 13)]),
   (1000000000000037, 2, [(2, 2), (7, 1), (37, 1), (965250965251, 1)]),
   (6000000000000001, 17, [(2, 16), (3, 1), (5, 15)]),
   (20000000000000003, 2, [(2, 1), (353, 1), (449, 1), (641, 1), (1409, 1), (69857, 1)]),
   (90103763225619307, 3, [(2, 1), (3, 3), (19, 1), (50411, 1), (1742088671, 1)]),
   (100000000000000003, 2, [(2, 1), (3, 1), (7, 1), (61, 1), (65701, 1), (594085421, 1)]),
   (313378923550840603, 3, [(2, 1), (3, 1), (7, 1), (13, 1), (197, 1), (26203, 1), (111188507, 1)]),
   (909090909090909091, 22, [(2, 1), (3, 4), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (52579, 1), (333667, 1)]),
   (1000000000000000003, 2, [(2, 1), (3, 1), (17, 1), (131, 1), (1427, 1), (52445056723, 1)]),
   (7789726254726037231, 3, [(2, 1), (3, 1), (5, 1), (7, 1), (186038059, 1), (199388957, 1)]),
   (60000000000000000007, 6, [(2, 1), (3, 1), (11, 1), (909090909090909091, 1)]),
   (500000000000000000003, 2, [(2, 1), (59, 1), (641, 1), (2251, 1), (2936665441529, 1)]),
   (2463054187192118226601, 17, [(2, 3), (3, 1), (5, 2), (1543, 1), (1543067, 1), (1724137931, 1)]),
   (8000000000000000000009, 19, [(2, 3), (7, 2), (11, 1), (13, 1), (127, 1), (2689, 1), (459691, 1), (909091, 1)]),
   (10000000000000000000009, 7, [(2, 3), (3, 2), (17, 1), (8747, 1), (11161, 1), (83686681651, 1)]),
   (514869746532372156820177, 5, [(2, 4), (3, 5), (17, 1), (7789726254726037231, 1)]),
   (1000000000000000000000007, 5, [(2, 1), (7, 1), (29, 1), (2463054187192118226601, 1)]),
   (1000000000000000000000049, 3, [(2, 4), (7, 1), (13297, 1), (483907, 1), (1387606750951, 1)]),
   (20000000000000000000000009, 3, [(2, 3), (7, 2), (19, 1), (571, 1), (1017307321, 1), (4622767481, 1)]),
   (600000000000000000000000001, 11, [(2, 27), (3, 1), (5, 26)]),
   (9000000000000000000000000001, 13, [(2, 27), (3, 2), (5, 27)]),
   (30000000000000000000000000001, 17, [(2, 28), (3, 1), (5, 28)]),
   (300000000000000000000000000007, 6, [(2, 1), (3, 2), (7, 1), (17041, 1), (445847, 1), (313378923550840603, 1)]),
   (10000000000000000000000000000033, 11, [(2, 5), (3, 1), (7, 2), (569, 1), (743, 1), (55807, 1), (90103763225619307, 1)]),
   (50000000000000000000000000000003, 2, [(2, 1), (13, 1), (53, 1), (257, 1), (557, 1), (809, 1), (3313, 1), (4861, 1), (178613, 1), (108924061, 1)]),
   (1000000000000000000000000000000061, 3, [(2, 2), (5, 1), (50000000000000000000000000000003, 1)]),
   (10000000000000000000000000000000603, 3, [(2, 1), (3, 2), (31, 1), (4799, 1), (7253, 1), (514869746532372156820177, 1)])]

private def witnesses : List ℕ :=
  [2, 101, 1009, 10007, 100003, 1000003, 20000003, 100000007, 1000000007, 30000000001,
   100000000003, 2000000000003, 40000000000001, 1000000000000037, 6000000000000001,
   20000000000000003, 100000000000000003, 1000000000000000003, 60000000000000000007,
   500000000000000000003, 8000000000000000000009, 10000000000000000000009,
   1000000000000000000000049, 1000000000000000000000007, 20000000000000000000000009,
   600000000000000000000000001, 9000000000000000000000000001, 30000000000000000000000000001,
   300000000000000000000000000007, 10000000000000000000000000000033,
   50000000000000000000000000000003, 1000000000000000000000000000000061,
   10000000000000000000000000000000603]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem smallPrimes_verified :
    smallPrimes.all (fun p => @decide p.Prime (Nat.decidablePrime' p)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem certificateRows_verified : verifyPrimes smallPrimes certificateRows = true := by
  decide +kernel

private theorem witness_prime (p : ℕ) (h : p ∈ witnesses) : p.Prime := by
  have hcover : witnesses.all
      (fun q => (smallPrimes ++ certificateRows.map Prod.fst).contains q) = true := by decide +kernel
  have hp := List.contains_iff_mem.mp (List.all_eq_true.mp hcover p h)
  have hsmall : ∀ q ∈ smallPrimes, Nat.Prime q :=
    fun q hq => @of_decide_eq_true q.Prime (Nat.decidablePrime' q)
      (List.all_eq_true.mp smallPrimes_verified q hq)
  rcases List.mem_append.mp hp with ht | ht
  · exact hsmall p ht
  · exact verifyPrimes_sound hsmall certificateRows_verified p ht

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem witness_digits (n : Fin 33) :
    (Nat.digits 10 (witnesses.getD n.val 0)).count 0 = n.val ∧
      witnesses.getD n.val 0 < 10 ^ (n.val + 3) := by
  fin_cases n <;> decide +kernel

/-- The least prime with any prescribed zero count from 0 through 32 uses at most three nonzero digits. -/
theorem verified_prefix {n p : ℕ} (hn : n < 33) (hp : IsLeastPrimeWithNZeros n p) :
    nonzeroDigits p ≤ 3 := by
  have hm : witnesses.getD n 0 ∈ witnesses := by
    rw [List.getD_eq_getElem _ _ (show n < witnesses.length from hn)]
    exact List.getElem_mem _
  obtain ⟨hz, hb⟩ := witness_digits ⟨n, hn⟩
  exact short_prime hp (witness_prime _ hm) hz hb

/-- For even zero counts, find a three-nonzero-digit prime when no shorter prime exists. -/
def H1 : Prop := ∀ n : ℕ, 33 ≤ n → n % 2 = 0 →
  (∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).count 0 = n) →
  (∀ q : ℕ, q < 10 ^ (n + 2) → q.Prime → (Nat.digits 10 q).count 0 ≠ n) →
  ∃ q : ℕ, 10 ^ (n + 2) ≤ q ∧ q < 10 ^ (n + 3) ∧ q.Prime ∧ (Nat.digits 10 q).count 0 = n

/-- For odd zero counts, find a three-nonzero-digit prime when no shorter prime exists. -/
def H2 : Prop := ∀ n : ℕ, 33 ≤ n → n % 2 = 1 →
  (∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).count 0 = n) →
  (∀ q : ℕ, q < 10 ^ (n + 2) → q.Prime → (Nat.digits 10 q).count 0 ≠ n) →
  ∃ q : ℕ, 10 ^ (n + 2) ≤ q ∧ q < 10 ^ (n + 3) ∧ q.Prime ∧ (Nat.digits 10 q).count 0 = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a037053.main := by
  intro heven hodd n p hp
  by_cases hn : n < 33
  · exact verified_prefix hn hp
  have hpow : 10 ^ (n + 2) ≤ (10 : ℕ) ^ (n + 3) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  by_cases hshort : ∃ q : ℕ, q < 10 ^ (n + 2) ∧ q.Prime ∧ (Nat.digits 10 q).count 0 = n
  · obtain ⟨q, hq, hprime, hzero⟩ := hshort
    exact short_prime hp hprime hzero (hq.trans_le hpow)
  have hnone (q : ℕ) (hq : q < 10 ^ (n + 2)) (hprime : q.Prime) :
      (Nat.digits 10 q).count 0 ≠ n := fun hz => hshort ⟨q, hq, hprime, hz⟩
  have hex : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).count 0 = n := ⟨p, hp.1, hp.2.1⟩
  have htail := if h : n % 2 = 0 then heven n (by omega) h hex hnone
    else hodd n (by omega) (by omega) hex hnone
  obtain ⟨q, _, hb, hprime, hz⟩ := htail
  exact short_prime hp hprime hz hb

end OMA.R_oeis_a037053_R1
