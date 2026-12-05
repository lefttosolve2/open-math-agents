import OMAReductions.R_oeis_a250204_R1

-- Step oeis-a250204.R1.H1: hypothesis H1 of reduction oeis-a250204.R1
-- Credit: @JJYYY-JJY
-- H1 := ∀ n : ℕ, 1 ≤ n → n < 174308 → n % 5 ≠ 4 → n ≤ 116 → ∃ k : ℕ, 0 < k ∧ (n * 6 ^ k + 1).Prime
--
-- Proof: the table `kTab` gives k ≥ 1 (at most 9) for each n, and n * 6 ^ k + 1 is proved prime by
-- Lucas's test: p - 1 = n * 6 ^ k is factored into primes below 1024, checked by trial division,
-- and the kernel computes the powers with binary modular powering.

namespace OMA.A250204Proof

/-- Trial division by every `d` with `2 ≤ d ≤ 31`; decides primality below `32 ^ 2`. -/
def isPrimeS (m : ℕ) : Bool :=
  decide (2 ≤ m) && (List.range' 2 30).all (fun d => decide (m ≤ d) || m % d != 0)

theorem isPrimeS_iff {m : ℕ} (hm : m < 1024) : isPrimeS m = true ↔ m.Prime := by
  unfold isPrimeS
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, hall⟩
    by_contra hp
    have hm0 : 0 < m := by omega
    have hsq := Nat.minFac_sq_le_self hm0 hp
    have hge : 2 ≤ m.minFac := (Nat.minFac_prime (by omega)).two_le
    have h32 : m.minFac < 32 := by nlinarith
    rcases hall m.minFac ⟨hge, by omega⟩ with h | h
    · have hlt : m.minFac < m := (Nat.not_prime_iff_minFac_lt h2).1 hp
      omega
    · exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))
  · intro hp
    refine ⟨hp.two_le, fun d hd => ?_⟩
    by_cases hdm : m ≤ d
    · exact Or.inl hdm
    · right
      intro h0
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega

/-- `powMod m f b e = b ^ e % m` when `e < 2 ^ f`: binary powering, with fuel `f`. -/
def powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, b, e =>
    if e = 0 then 1 % m
    else if e % 2 = 1 then powMod m f (b * b % m) (e / 2) * b % m
    else powMod m f (b * b % m) (e / 2)

theorem powMod_eq (m : ℕ) : ∀ (f b e : ℕ), e < 2 ^ f → powMod m f b e = b ^ e % m
  | 0, b, e, h => by
    obtain rfl : e = 0 := by simpa using h
    simp [powMod]
  | f + 1, b, e, h => by
    have ih := powMod_eq m f (b * b % m) (e / 2) (by rw [pow_succ] at h; omega)
    rw [powMod]
    split_ifs with h0 h1
    · subst h0
      simp
    · rw [ih, ← Nat.pow_mod, Nat.mod_mul_mod]
      congr 1
      rw [← sq, ← pow_mul, ← pow_succ]
      congr 1
      omega
    · rw [ih, ← Nat.pow_mod]
      congr 1
      rw [← sq, ← pow_mul]
      congr 1
      omega

theorem mem_of_dvd_prod {q : ℕ} (hq : q.Prime) :
    ∀ (l : List (ℕ × ℕ)), (∀ x ∈ l, x.1.Prime) →
      q ∣ (l.map (fun x => x.1 ^ x.2)).prod → ∃ x ∈ l, x.1 = q
  | [], _, h => by
    simp only [List.map_nil, List.prod_nil, Nat.dvd_one] at h
    exact absurd h hq.one_lt.ne'
  | x :: l, hl, h => by
    simp only [List.map_cons, List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hq).1 h with h | h
    · exact ⟨x, List.mem_cons_self .., ((Nat.prime_dvd_prime_iff_eq hq
        (hl x List.mem_cons_self ..)).1 (hq.dvd_of_dvd_pow h)).symm⟩
    · obtain ⟨y, hy, e⟩ := mem_of_dvd_prod hq l (fun y hy => hl y (List.mem_cons_of_mem _ hy)) h
      exact ⟨y, List.mem_cons_of_mem _ hy, e⟩

/-- Lucas's test, with the powers computed by `powMod`. -/
theorem prime_of_lucas {p a : ℕ} {fs : List (ℕ × ℕ)} (hp : 2 ≤ p) (hpl : p < 2 ^ 128)
    (hprod : (fs.map (fun x => x.1 ^ x.2)).prod = p - 1) (hprime : ∀ x ∈ fs, x.1.Prime)
    (h1 : powMod p 128 a (p - 1) = 1) (h2 : ∀ x ∈ fs, powMod p 128 a ((p - 1) / x.1) ≠ 1) :
    p.Prime := by
  have key : ∀ k : ℕ, k < 2 ^ 128 → (((a : ℕ) : ZMod p) ^ k = 1 ↔ powMod p 128 a k = 1) := by
    intro k hk
    rw [powMod_eq p 128 a k hk, ← Nat.cast_pow,
      show (1 : ZMod p) = ((1 : ℕ) : ZMod p) from Nat.cast_one.symm,
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (show 1 < p by omega)]
  apply lucas_primality p (a : ZMod p) ((key _ (by omega)).2 h1)
  intro q hq hqd
  rw [Ne, key _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
  rw [← hprod] at hqd
  obtain ⟨x, hx, rfl⟩ := mem_of_dvd_prod hq fs hprime hqd
  exact h2 x hx

/-- `q` is prime by trial division (below 1024) or because it is in the list `K` of proved primes. -/
def knownPrime (K : List ℕ) (q : ℕ) : Bool :=
  (decide (q < 1024) && isPrimeS q) || K.contains q

/-- A certificate `(p, a, fs)`: `fs` factors `p - 1` into known primes and `a` passes Lucas's test. -/
def entryOK (K : List ℕ) (e : ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  decide (2 ≤ e.1) && decide (e.1 < 2 ^ 128) &&
    (e.2.2.map (fun x => x.1 ^ x.2)).prod == e.1 - 1 &&
    e.2.2.all (fun x => knownPrime K x.1) &&
    powMod e.1 128 e.2.1 (e.1 - 1) == 1 &&
    e.2.2.all (fun x => powMod e.1 128 e.2.1 ((e.1 - 1) / x.1) != 1)

/-- Checks the certificates in order; each may use the primes proved before it. -/
def checkAll : List ℕ → List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | _, [] => true
  | K, e :: es => entryOK K e && checkAll (e.1 :: K) es

theorem knownPrime_sound {K : List ℕ} (hK : ∀ q ∈ K, q.Prime) {q : ℕ}
    (h : knownPrime K q = true) : q.Prime := by
  unfold knownPrime at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  rcases h with ⟨h1, h2⟩ | h
  · exact (isPrimeS_iff h1).1 h2
  · exact hK q h

theorem entryOK_sound {K : List ℕ} (hK : ∀ q ∈ K, q.Prime) {e : ℕ × ℕ × List (ℕ × ℕ)}
    (h : entryOK K e = true) : e.1.Prime := by
  unfold entryOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, bne_iff_ne,
    ne_eq] at h
  obtain ⟨⟨⟨⟨⟨h2, hlt⟩, hprod⟩, hkn⟩, h1⟩, hd⟩ := h
  exact prime_of_lucas h2 hlt hprod (fun x hx => knownPrime_sound hK (hkn x hx)) h1 hd

theorem checkAll_sound : ∀ (K : List ℕ) (es : List (ℕ × ℕ × List (ℕ × ℕ))), (∀ q ∈ K, q.Prime) →
    checkAll K es = true → ∀ e ∈ es, e.1.Prime
  | _, [], _, _, e, he => absurd he List.not_mem_nil
  | K, e :: es, hK, h, e', he' => by
    simp only [checkAll, Bool.and_eq_true] at h
    have hp := entryOK_sound hK h.1
    rcases List.mem_cons.1 he' with rfl | he'
    · exact hp
    · refine checkAll_sound (e.1 :: K) es (fun q hq => ?_) h.2 e' he'
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hp
      · exact hK q hq

set_option maxRecDepth 100000 in
/-- Lucas certificates `(p, a, factorization of p - 1)`. -/
def certs : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (10369, 13, [(2, 7), (3, 4)]),
  (155521, 34, [(2, 7), (3, 5), (5, 1)]),
  (28513, 5, [(2, 5), (3, 4), (11, 1)]),
  (1117, 2, [(2, 2), (3, 2), (31, 1)]),
  (1297, 10, [(2, 4), (3, 4)]),
  (318817, 5, [(2, 5), (3, 5), (41, 1)]),
  (326593, 5, [(2, 6), (3, 6), (7, 1)]),
  (1549, 2, [(2, 2), (3, 2), (43, 1)]),
  (1801, 11, [(2, 3), (3, 2), (5, 2)]),
  (14836609, 11, [(2, 7), (3, 7), (53, 1)]),
  (2053, 2, [(2, 2), (3, 3), (19, 1)]),
  (2161, 23, [(2, 4), (3, 3), (5, 1)]),
  (2341, 7, [(2, 2), (3, 2), (5, 1), (13, 1)]),
  (112534273, 13, [(2, 8), (3, 8), (67, 1)]),
  (2557, 2, [(2, 2), (3, 2), (71, 1)]),
  (20995201, 13, [(2, 7), (3, 8), (5, 2)]),
  (101089, 31, [(2, 5), (3, 5), (13, 1)]),
  (103681, 11, [(2, 8), (3, 4), (5, 1)]),
  (2953, 13, [(2, 3), (3, 2), (41, 1)]),
  (3061, 6, [(2, 2), (3, 2), (5, 1), (17, 1)]),
  (668737, 5, [(2, 6), (3, 5), (43, 1)]),
  (3169, 7, [(2, 5), (3, 2), (11, 1)]),
  (3313, 10, [(2, 4), (3, 2), (23, 1)]),
  (20089, 7, [(2, 3), (3, 4), (31, 1)]),
  (977536513, 5, [(2, 9), (3, 9), (97, 1)]),
  (3529, 17, [(2, 3), (3, 2), (7, 2)]),
  (4945537, 10, [(2, 7), (3, 6), (53, 1)]),
  (3889, 11, [(2, 4), (3, 5)]),
  (23977, 5, [(2, 3), (3, 4), (37, 1)]),
  (146449, 11, [(2, 4), (3, 4), (113, 1)]),
  (4177, 5, [(2, 4), (3, 2), (29, 1)])]

set_option maxRecDepth 100000 in
theorem certs_ok : checkAll [] certs = true := by decide +kernel

/-- `m` is a small prime or one of the certified primes. -/
def isCert (m : ℕ) : Bool := knownPrime (certs.map (·.1)) m

theorem isCert_sound {m : ℕ} (h : isCert m = true) : m.Prime := by
  refine knownPrime_sound (fun q hq => ?_) h
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
  exact checkAll_sound [] certs (by simp) certs_ok e he

/-- `kTab[n]`: a `k ≥ 1` with `n * 6 ^ k + 1` prime (the least one; 0 when `n % 5 = 4`). -/
def kTab : List ℕ := [0, 1, 1, 1, 0, 1, 1, 1, 4, 0, 1, 1, 1, 1, 0, 2, 1, 1, 1, 0, 5, 1, 4, 1, 0, 1, 1, 1, 2, 0, 1, 2, 1, 1, 0, 1, 2, 1, 1, 0, 1, 5, 5, 2, 0, 1, 1, 1, 3, 0, 2, 1, 1, 7, 0, 1, 1, 2, 1, 0, 2, 1, 1, 1, 0, 2, 1, 8, 1, 0, 1, 2, 1, 1, 0, 7, 1, 1, 4, 0, 4, 1, 2, 1, 0, 2, 5, 1, 2, 0, 1, 1, 2, 3, 0, 1, 1, 9, 2, 0, 1, 1, 1, 1, 0, 1, 6, 1, 2, 0, 1, 3, 1, 4, 0, 1, 2]

set_option maxRecDepth 100000 in
theorem witness_ok : ∀ n < 117, 1 ≤ n → n % 5 ≠ 4 →
    (1 ≤ kTab.getD n 0 ∧ isCert (n * 6 ^ kTab.getD n 0 + 1) = true) := by
  decide +kernel

end OMA.A250204Proof

open OMA.A250204Proof in
theorem OMA.solution : OMA.R_oeis_a250204_R1.H1 := by
  intro n h1 _ h5 h116
  obtain ⟨hk, hp⟩ := witness_ok n (by omega) h1 h5
  exact ⟨kTab.getD n 0, hk, isCert_sound hp⟩
