import OMAReductions.R_oeis_a372648_R1_H1_R1
import Mathlib

-- Credit: @para1lel

namespace OMA.PrimorialWitness

open OMA.S_oeis_a372648

/-- The first sixteen primes, in increasing order. -/
def firstPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

/-- The last prime in the prefix of positive length `n ≤ 16`. -/
def lastPrime (n : ℕ) : ℕ := firstPrimes[n - 1]?.getD 0

/-- The primorial of the first `n ≤ 16` primes. -/
def primorial (n : ℕ) : ℕ := (firstPrimes.take n).prod

/-- The values required to be prime for a certificate at `n`, in order starting with `p`. -/
def primeCandidates (n p : ℕ) : List ℕ :=
  p :: (((firstPrimes.take (n - 1)).scanl (· * ·) 1).tail.map (p + ·))

private theorem firstPrimes_checked : ∀ i : Fin 16,
    let p := firstPrimes[i.val]?.getD 0
    p.Prime ∧ Nat.count Nat.Prime p = i.val := by
  decide

/-- On its valid indices, the executable table agrees with the canonical prime enumeration. -/
theorem firstPrimes_nth {i : ℕ} (hi : i < 16) :
    firstPrimes[i]?.getD 0 = Nat.nth Nat.Prime i := by
  obtain ⟨hp, hrank⟩ := firstPrimes_checked ⟨i, hi⟩
  simpa only [hrank] using (Nat.nth_count hp).symm

theorem primorial_agrees {n : ℕ} (hn : n ≤ 16) :
    primorial n = ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i := by
  induction n with
  | zero => simp [primorial]
  | succ n ih =>
    have hn' : n < 16 := Nat.lt_of_succ_le hn
    have hlen : n < firstPrimes.length := hn'
    rw [primorial, List.prod_take_succ _ _ hlen, Finset.prod_range_succ, ← ih hn'.le]
    have hprime : firstPrimes[n] = Nat.nth Nat.Prime n := by
      simpa only [getElem?_pos firstPrimes n hlen, Option.getD_some] using firstPrimes_nth hn'
    simp only [primorial, hprime]

private theorem nth_skip {i p : ℕ} (hi : Nat.nth Nat.Prime i < p) :
    Nat.nth (fun q => q.Prime ∧ q ≠ p) i = Nat.nth Nat.Prime i := by
  let q := Nat.nth Nat.Prime i
  have hfilter : (Finset.range q).filter (fun r => r.Prime ∧ r ≠ p) =
      (Finset.range q).filter Nat.Prime := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hr, hprime, _⟩
      exact ⟨hr, hprime⟩
    · rintro ⟨hr, hprime⟩
      exact ⟨hr, hprime, (hr.trans hi).ne⟩
  have hrank : Nat.count (fun r => r.Prime ∧ r ≠ p) q = i := by
    rw [Nat.count_eq_card_filter_range, hfilter, ← Nat.count_eq_card_filter_range]
    exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i
  simpa only [hrank] using Nat.nth_count (p := fun r => r.Prime ∧ r ≠ p)
    (n := q) ⟨Nat.prime_nth_prime i, hi.ne⟩

/-- Prime and composite values of the primorial shifts give a sequence witness at any length. -/
theorem exists_of_primorial {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (hlarge : Nat.nth Nat.Prime (n - 1) < p)
    (hprimes : ∀ j, 1 ≤ j → j < n → (p + ∏ i ∈ Finset.range j, Nat.nth Nat.Prime i).Prime)
    (hcomposite : ¬ (p + ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i).Prime) :
    ∃ k : ℕ, 1 ≤ k ∧ A237196 k = n := by
  let k := Nat.count Nat.Prime p + 1
  have hk : prime k = p := by simp [prime, k, Nat.nth_count hp]
  have hQ (j : ℕ) (hj : j ≤ n) : Q k j = ∏ i ∈ Finset.range j, Nat.nth Nat.Prime i := by
    unfold Q
    rw [hk]
    apply Finset.prod_congr rfl
    intro i hi
    apply nth_skip
    have hi' : i < j := Finset.mem_range.mp hi
    exact ((Nat.nth_monotone Nat.infinite_setOfPred_prime) (show i ≤ n - 1 by omega)).trans_lt hlarge
  have hlast : ¬ (Q k n + prime k).Prime := by
    rw [hQ n le_rfl, hk, Nat.add_comm]
    exact hcomposite
  have hmember : n ∈ {j : ℕ | 1 ≤ j ∧ ¬ (Q k j + prime k).Prime} := ⟨hn, hlast⟩
  refine ⟨k, Nat.succ_pos _, le_antisymm (Nat.sInf_le hmember) ?_⟩
  apply le_csInf ⟨n, hmember⟩
  rintro j ⟨hjpos, hbad⟩
  by_contra! hj
  apply hbad
  rw [hQ j hj.le, hk, Nat.add_comm]
  exact hprimes j hjpos hj

private theorem shifted_mem_primeCandidates {n p j : ℕ} (hmax : n ≤ 16)
    (hjpos : 1 ≤ j) (hj : j < n) : p + primorial j ∈ primeCandidates n p := by
  apply List.mem_cons_of_mem
  apply List.mem_map_of_mem
  rw [List.mem_iff_getElem?]
  refine ⟨j - 1, ?_⟩
  have hprefix : n - 1 ≤ firstPrimes.length := by
    change n - 1 ≤ 16
    omega
  have hjprefix : j ≤ (firstPrimes.take (n - 1)).length := by
    rw [List.length_take_of_le hprefix]
    omega
  rw [List.getElem?_tail, show j - 1 + 1 = j by omega, List.getElem?_scanl, if_pos hjprefix]
  simp [primorial, List.take_take, List.prod_eq_foldl, Nat.min_eq_left (show j ≤ n - 1 by omega)]

/-- A prime certificate can be given by membership in the executable list of candidates. -/
theorem exists_of_membership {n p : ℕ} (hn : 1 ≤ n) (hmax : n ≤ 16)
    (hlarge : lastPrime n < p) (hprimes : ∀ q ∈ primeCandidates n p, q.Prime)
    (hcomposite : ¬ (p + primorial n).Prime) : ∃ k : ℕ, 1 ≤ k ∧ A237196 k = n := by
  have hp : p.Prime := hprimes p List.mem_cons_self
  have hlast : Nat.nth Nat.Prime (n - 1) < p := by
    simpa only [lastPrime, firstPrimes_nth (show n - 1 < 16 by omega)] using hlarge
  apply exists_of_primorial hn hp hlast
  · intro j hjpos hj
    rw [← primorial_agrees (hj.le.trans hmax)]
    exact hprimes _ (shifted_mem_primeCandidates hmax hjpos hj)
  · simpa only [primorial_agrees hmax] using hcomposite

/-- Certify a witness using `List.Forall` on the executable list of prime candidates. -/
theorem exists_of_certificate {n p : ℕ} (hn : 1 ≤ n) (hmax : n ≤ 16)
    (hlarge : lastPrime n < p) (hprimes : (primeCandidates n p).Forall Nat.Prime)
    (hcomposite : ¬ (p + primorial n).Prime) : ∃ k : ℕ, 1 ≤ k ∧ A237196 k = n :=
  exists_of_membership hn hmax hlarge (List.forall_iff_forall_mem.mp hprimes) hcomposite

end OMA.PrimorialWitness

namespace PrimorialWitnessRows
open OMA.PrimorialWitness OMA.S_oeis_a372648

-- Modular squaring, with the kernel-checkable Lucas certificate pattern from FordFinite.
private def modPow (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % n
  | fuel + 1, e =>
    if e = 0 then 1 % n else
      let x := modPow n a fuel (e / 2)
      (x * x * (if e % 2 = 0 then 1 else a)) % n

private theorem cast_modPow (n a : ℕ) {fuel e : ℕ} (h : e < 2^fuel) :
    (modPow n a fuel e : ZMod n) = (a : ZMod n)^e := by
  induction fuel generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    subst e
    simp [modPow, ZMod.natCast_mod]
  | succ fuel ih =>
    by_cases hz : e = 0
    · simp [hz, modPow, ZMod.natCast_mod]
    have hhalf : e / 2 < 2^fuel := by
      rw [pow_succ] at h
      omega
    have he : e / 2 + e / 2 + e % 2 = e := by omega
    have hparity : ((if e % 2 = 0 then 1 else a : ℕ) : ZMod n) =
        (a : ZMod n)^(e % 2) := by
      have hcases : e % 2 = 0 ∨ e % 2 = 1 := by omega
      rcases hcases with hp | hp <;> simp [hp]
    simp only [modPow, if_neg hz, ZMod.natCast_mod, Nat.cast_mul, ih hhalf, hparity,
      ← pow_add, he]

private def powerIsOne (n a e : ℕ) : Bool := modPow n a 160 e % n == 1 % n

private theorem powerIsOne_iff {n a e : ℕ} (he : e < 2^160) :
    powerIsOne n a e = true ↔ (a : ZMod n)^e = 1 := by
  rw [powerIsOne, beq_iff_eq, ← cast_modPow n a he]
  simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff' (modPow n a 160 e) 1 n).symm

private def check (n a : ℕ) (qs : List (ℕ × ℕ)) : Bool :=
  ((qs.map (fun t => t.1 ^ t.2)).prod == n - 1) && (n - 1 < 2^160) &&
    powerIsOne n a (n - 1) && qs.all (fun t => !powerIsOne n a ((n - 1) / t.1))

private theorem prime_of_certificate (n a : ℕ) (qs : List (ℕ × ℕ))
    (hprime : qs.Forall fun t => t.1.Prime) (h : check n a qs = true) : n.Prime := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hprod, hbound⟩, hfull⟩, hdivs⟩ := h
  apply lucas_primality n (a : ZMod n) ((powerIsOne_iff hbound).mp hfull)
  intro q hq hdiv hpow
  rw [← hprod] at hdiv
  obtain ⟨v, hv, hqv⟩ := (Prime.dvd_prod_iff hq.prime).mp hdiv
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
  have htprime := List.forall_iff_forall_mem.mp hprime t ht
  have heq := (Nat.prime_dvd_prime_iff_eq hq htprime).mp (hq.dvd_of_dvd_pow hqv)
  have hlt := (Nat.div_le_self (n - 1) q).trans_lt hbound
  have hfalse := List.all_eq_true.mp hdivs t ht
  rw [← heq, (powerIsOne_iff hlt).mpr hpow] at hfalse
  cases hfalse

private theorem prime_3 : Nat.Prime 3 :=
  prime_of_certificate 3 2 [(2, 1)]
    Nat.prime_two (by decide +kernel)

private theorem prime_5 : Nat.Prime 5 :=
  prime_of_certificate 5 2 [(2, 2)]
    Nat.prime_two (by decide +kernel)

private theorem prime_7 : Nat.Prime 7 :=
  prime_of_certificate 7 3 [(2, 1), (3, 1)]
    ⟨Nat.prime_two, prime_3⟩ (by decide +kernel)

private theorem prime_11 : Nat.Prime 11 :=
  prime_of_certificate 11 2 [(2, 1), (5, 1)]
    ⟨Nat.prime_two, prime_5⟩ (by decide +kernel)

private theorem prime_13 : Nat.Prime 13 :=
  prime_of_certificate 13 2 [(2, 2), (3, 1)]
    ⟨Nat.prime_two, prime_3⟩ (by decide +kernel)

private theorem prime_17 : Nat.Prime 17 :=
  prime_of_certificate 17 3 [(2, 4)]
    Nat.prime_two (by decide +kernel)

private theorem prime_19 : Nat.Prime 19 :=
  prime_of_certificate 19 2 [(2, 1), (3, 2)]
    ⟨Nat.prime_two, prime_3⟩ (by decide +kernel)

private theorem prime_23 : Nat.Prime 23 :=
  prime_of_certificate 23 5 [(2, 1), (11, 1)]
    ⟨Nat.prime_two, prime_11⟩ (by decide +kernel)

private theorem prime_29 : Nat.Prime 29 :=
  prime_of_certificate 29 2 [(2, 2), (7, 1)]
    ⟨Nat.prime_two, prime_7⟩ (by decide +kernel)

private theorem prime_31 : Nat.Prime 31 :=
  prime_of_certificate 31 3 [(2, 1), (3, 1), (5, 1)]
    ⟨Nat.prime_two, prime_3, prime_5⟩ (by decide +kernel)

private theorem prime_41 : Nat.Prime 41 :=
  prime_of_certificate 41 6 [(2, 3), (5, 1)]
    ⟨Nat.prime_two, prime_5⟩ (by decide +kernel)

private theorem prime_43 : Nat.Prime 43 :=
  prime_of_certificate 43 3 [(2, 1), (3, 1), (7, 1)]
    ⟨Nat.prime_two, prime_3, prime_7⟩ (by decide +kernel)

private theorem prime_53 : Nat.Prime 53 :=
  prime_of_certificate 53 2 [(2, 2), (13, 1)]
    ⟨Nat.prime_two, prime_13⟩ (by decide +kernel)

private theorem prime_59 : Nat.Prime 59 :=
  prime_of_certificate 59 2 [(2, 1), (29, 1)]
    ⟨Nat.prime_two, prime_29⟩ (by decide +kernel)

private theorem prime_61 : Nat.Prime 61 :=
  prime_of_certificate 61 2 [(2, 2), (3, 1), (5, 1)]
    ⟨Nat.prime_two, prime_3, prime_5⟩ (by decide +kernel)

private theorem prime_67 : Nat.Prime 67 :=
  prime_of_certificate 67 2 [(2, 1), (3, 1), (11, 1)]
    ⟨Nat.prime_two, prime_3, prime_11⟩ (by decide +kernel)

private theorem prime_71 : Nat.Prime 71 :=
  prime_of_certificate 71 7 [(2, 1), (5, 1), (7, 1)]
    ⟨Nat.prime_two, prime_5, prime_7⟩ (by decide +kernel)

private theorem prime_73 : Nat.Prime 73 :=
  prime_of_certificate 73 5 [(2, 3), (3, 2)]
    ⟨Nat.prime_two, prime_3⟩ (by decide +kernel)

private theorem prime_79 : Nat.Prime 79 :=
  prime_of_certificate 79 3 [(2, 1), (3, 1), (13, 1)]
    ⟨Nat.prime_two, prime_3, prime_13⟩ (by decide +kernel)

private theorem prime_83 : Nat.Prime 83 :=
  prime_of_certificate 83 2 [(2, 1), (41, 1)]
    ⟨Nat.prime_two, prime_41⟩ (by decide +kernel)

private theorem prime_89 : Nat.Prime 89 :=
  prime_of_certificate 89 3 [(2, 3), (11, 1)]
    ⟨Nat.prime_two, prime_11⟩ (by decide +kernel)

private theorem prime_101 : Nat.Prime 101 :=
  prime_of_certificate 101 2 [(2, 2), (5, 2)]
    ⟨Nat.prime_two, prime_5⟩ (by decide +kernel)

private theorem prime_103 : Nat.Prime 103 :=
  prime_of_certificate 103 5 [(2, 1), (3, 1), (17, 1)]
    ⟨Nat.prime_two, prime_3, prime_17⟩ (by decide +kernel)

private theorem prime_107 : Nat.Prime 107 :=
  prime_of_certificate 107 2 [(2, 1), (53, 1)]
    ⟨Nat.prime_two, prime_53⟩ (by decide +kernel)

private theorem prime_109 : Nat.Prime 109 :=
  prime_of_certificate 109 6 [(2, 2), (3, 3)]
    ⟨Nat.prime_two, prime_3⟩ (by decide +kernel)

private theorem prime_113 : Nat.Prime 113 :=
  prime_of_certificate 113 3 [(2, 4), (7, 1)]
    ⟨Nat.prime_two, prime_7⟩ (by decide +kernel)

private theorem prime_127 : Nat.Prime 127 :=
  prime_of_certificate 127 3 [(2, 1), (3, 2), (7, 1)]
    ⟨Nat.prime_two, prime_3, prime_7⟩ (by decide +kernel)

private theorem prime_131 : Nat.Prime 131 :=
  prime_of_certificate 131 2 [(2, 1), (5, 1), (13, 1)]
    ⟨Nat.prime_two, prime_5, prime_13⟩ (by decide +kernel)

private theorem prime_137 : Nat.Prime 137 :=
  prime_of_certificate 137 3 [(2, 3), (17, 1)]
    ⟨Nat.prime_two, prime_17⟩ (by decide +kernel)

private theorem prime_139 : Nat.Prime 139 :=
  prime_of_certificate 139 2 [(2, 1), (3, 1), (23, 1)]
    ⟨Nat.prime_two, prime_3, prime_23⟩ (by decide +kernel)

private theorem prime_151 : Nat.Prime 151 :=
  prime_of_certificate 151 6 [(2, 1), (3, 1), (5, 2)]
    ⟨Nat.prime_two, prime_3, prime_5⟩ (by decide +kernel)

private theorem prime_163 : Nat.Prime 163 :=
  prime_of_certificate 163 2 [(2, 1), (3, 4)]
    ⟨Nat.prime_two, prime_3⟩ (by decide +kernel)

private theorem prime_167 : Nat.Prime 167 :=
  prime_of_certificate 167 5 [(2, 1), (83, 1)]
    ⟨Nat.prime_two, prime_83⟩ (by decide +kernel)

private theorem prime_173 : Nat.Prime 173 :=
  prime_of_certificate 173 2 [(2, 2), (43, 1)]
    ⟨Nat.prime_two, prime_43⟩ (by decide +kernel)

private theorem prime_181 : Nat.Prime 181 :=
  prime_of_certificate 181 2 [(2, 2), (3, 2), (5, 1)]
    ⟨Nat.prime_two, prime_3, prime_5⟩ (by decide +kernel)

private theorem prime_191 : Nat.Prime 191 :=
  prime_of_certificate 191 19 [(2, 1), (5, 1), (19, 1)]
    ⟨Nat.prime_two, prime_5, prime_19⟩ (by decide +kernel)

private theorem prime_193 : Nat.Prime 193 :=
  prime_of_certificate 193 5 [(2, 6), (3, 1)]
    ⟨Nat.prime_two, prime_3⟩ (by decide +kernel)

private theorem prime_197 : Nat.Prime 197 :=
  prime_of_certificate 197 2 [(2, 2), (7, 2)]
    ⟨Nat.prime_two, prime_7⟩ (by decide +kernel)

private theorem prime_227 : Nat.Prime 227 :=
  prime_of_certificate 227 2 [(2, 1), (113, 1)]
    ⟨Nat.prime_two, prime_113⟩ (by decide +kernel)

private theorem prime_229 : Nat.Prime 229 :=
  prime_of_certificate 229 6 [(2, 2), (3, 1), (19, 1)]
    ⟨Nat.prime_two, prime_3, prime_19⟩ (by decide +kernel)

private theorem prime_233 : Nat.Prime 233 :=
  prime_of_certificate 233 3 [(2, 3), (29, 1)]
    ⟨Nat.prime_two, prime_29⟩ (by decide +kernel)

private theorem prime_239 : Nat.Prime 239 :=
  prime_of_certificate 239 7 [(2, 1), (7, 1), (17, 1)]
    ⟨Nat.prime_two, prime_7, prime_17⟩ (by decide +kernel)

private theorem prime_241 : Nat.Prime 241 :=
  prime_of_certificate 241 7 [(2, 4), (3, 1), (5, 1)]
    ⟨Nat.prime_two, prime_3, prime_5⟩ (by decide +kernel)

private theorem prime_251 : Nat.Prime 251 :=
  prime_of_certificate 251 6 [(2, 1), (5, 3)]
    ⟨Nat.prime_two, prime_5⟩ (by decide +kernel)

private theorem prime_257 : Nat.Prime 257 :=
  prime_of_certificate 257 3 [(2, 8)]
    Nat.prime_two (by decide +kernel)

private theorem prime_263 : Nat.Prime 263 :=
  prime_of_certificate 263 5 [(2, 1), (131, 1)]
    ⟨Nat.prime_two, prime_131⟩ (by decide +kernel)

private theorem prime_269 : Nat.Prime 269 :=
  prime_of_certificate 269 2 [(2, 2), (67, 1)]
    ⟨Nat.prime_two, prime_67⟩ (by decide +kernel)

private theorem prime_271 : Nat.Prime 271 :=
  prime_of_certificate 271 6 [(2, 1), (3, 3), (5, 1)]
    ⟨Nat.prime_two, prime_3, prime_5⟩ (by decide +kernel)

private theorem prime_281 : Nat.Prime 281 :=
  prime_of_certificate 281 3 [(2, 3), (5, 1), (7, 1)]
    ⟨Nat.prime_two, prime_5, prime_7⟩ (by decide +kernel)

private theorem prime_293 : Nat.Prime 293 :=
  prime_of_certificate 293 2 [(2, 2), (73, 1)]
    ⟨Nat.prime_two, prime_73⟩ (by decide +kernel)

private theorem prime_311 : Nat.Prime 311 :=
  prime_of_certificate 311 17 [(2, 1), (5, 1), (31, 1)]
    ⟨Nat.prime_two, prime_5, prime_31⟩ (by decide +kernel)

private theorem prime_317 : Nat.Prime 317 :=
  prime_of_certificate 317 2 [(2, 2), (79, 1)]
    ⟨Nat.prime_two, prime_79⟩ (by decide +kernel)

private theorem prime_331 : Nat.Prime 331 :=
  prime_of_certificate 331 3 [(2, 1), (3, 1), (5, 1), (11, 1)]
    ⟨Nat.prime_two, prime_3, prime_5, prime_11⟩ (by decide +kernel)

private theorem prime_347 : Nat.Prime 347 :=
  prime_of_certificate 347 2 [(2, 1), (173, 1)]
    ⟨Nat.prime_two, prime_173⟩ (by decide +kernel)

private theorem prime_443 : Nat.Prime 443 :=
  prime_of_certificate 443 2 [(2, 1), (13, 1), (17, 1)]
    ⟨Nat.prime_two, prime_13, prime_17⟩ (by decide +kernel)

private theorem prime_467 : Nat.Prime 467 :=
  prime_of_certificate 467 2 [(2, 1), (233, 1)]
    ⟨Nat.prime_two, prime_233⟩ (by decide +kernel)

private theorem prime_479 : Nat.Prime 479 :=
  prime_of_certificate 479 13 [(2, 1), (239, 1)]
    ⟨Nat.prime_two, prime_239⟩ (by decide +kernel)

private theorem prime_509 : Nat.Prime 509 :=
  prime_of_certificate 509 2 [(2, 2), (127, 1)]
    ⟨Nat.prime_two, prime_127⟩ (by decide +kernel)

private theorem prime_587 : Nat.Prime 587 :=
  prime_of_certificate 587 2 [(2, 1), (293, 1)]
    ⟨Nat.prime_two, prime_293⟩ (by decide +kernel)

private theorem prime_641 : Nat.Prime 641 :=
  prime_of_certificate 641 3 [(2, 7), (5, 1)]
    ⟨Nat.prime_two, prime_5⟩ (by decide +kernel)

private theorem prime_653 : Nat.Prime 653 :=
  prime_of_certificate 653 2 [(2, 2), (163, 1)]
    ⟨Nat.prime_two, prime_163⟩ (by decide +kernel)

private theorem prime_701 : Nat.Prime 701 :=
  prime_of_certificate 701 2 [(2, 2), (5, 2), (7, 1)]
    ⟨Nat.prime_two, prime_5, prime_7⟩ (by decide +kernel)

private theorem prime_743 : Nat.Prime 743 :=
  prime_of_certificate 743 5 [(2, 1), (7, 1), (53, 1)]
    ⟨Nat.prime_two, prime_7, prime_53⟩ (by decide +kernel)

private theorem prime_769 : Nat.Prime 769 :=
  prime_of_certificate 769 11 [(2, 8), (3, 1)]
    ⟨Nat.prime_two, prime_3⟩ (by decide +kernel)

private theorem prime_881 : Nat.Prime 881 :=
  prime_of_certificate 881 3 [(2, 4), (5, 1), (11, 1)]
    ⟨Nat.prime_two, prime_5, prime_11⟩ (by decide +kernel)

private theorem prime_883 : Nat.Prime 883 :=
  prime_of_certificate 883 2 [(2, 1), (3, 2), (7, 2)]
    ⟨Nat.prime_two, prime_3, prime_7⟩ (by decide +kernel)

private theorem prime_887 : Nat.Prime 887 :=
  prime_of_certificate 887 5 [(2, 1), (443, 1)]
    ⟨Nat.prime_two, prime_443⟩ (by decide +kernel)

private theorem prime_911 : Nat.Prime 911 :=
  prime_of_certificate 911 17 [(2, 1), (5, 1), (7, 1), (13, 1)]
    ⟨Nat.prime_two, prime_5, prime_7, prime_13⟩ (by decide +kernel)

private theorem prime_953 : Nat.Prime 953 :=
  prime_of_certificate 953 3 [(2, 3), (7, 1), (17, 1)]
    ⟨Nat.prime_two, prime_7, prime_17⟩ (by decide +kernel)

private theorem prime_1069 : Nat.Prime 1069 :=
  prime_of_certificate 1069 6 [(2, 2), (3, 1), (89, 1)]
    ⟨Nat.prime_two, prime_3, prime_89⟩ (by decide +kernel)

private theorem prime_1091 : Nat.Prime 1091 :=
  prime_of_certificate 1091 2 [(2, 1), (5, 1), (109, 1)]
    ⟨Nat.prime_two, prime_5, prime_109⟩ (by decide +kernel)

private theorem prime_1277 : Nat.Prime 1277 :=
  prime_of_certificate 1277 2 [(2, 2), (11, 1), (29, 1)]
    ⟨Nat.prime_two, prime_11, prime_29⟩ (by decide +kernel)

private theorem prime_1279 : Nat.Prime 1279 :=
  prime_of_certificate 1279 3 [(2, 1), (3, 2), (71, 1)]
    ⟨Nat.prime_two, prime_3, prime_71⟩ (by decide +kernel)

private theorem prime_1283 : Nat.Prime 1283 :=
  prime_of_certificate 1283 2 [(2, 1), (641, 1)]
    ⟨Nat.prime_two, prime_641⟩ (by decide +kernel)

private theorem prime_1307 : Nat.Prime 1307 :=
  prime_of_certificate 1307 2 [(2, 1), (653, 1)]
    ⟨Nat.prime_two, prime_653⟩ (by decide +kernel)

private theorem prime_1487 : Nat.Prime 1487 :=
  prime_of_certificate 1487 5 [(2, 1), (743, 1)]
    ⟨Nat.prime_two, prime_743⟩ (by decide +kernel)

private theorem prime_1579 : Nat.Prime 1579 :=
  prime_of_certificate 1579 3 [(2, 1), (3, 1), (263, 1)]
    ⟨Nat.prime_two, prime_3, prime_263⟩ (by decide +kernel)

private theorem prime_1873 : Nat.Prime 1873 :=
  prime_of_certificate 1873 10 [(2, 4), (3, 2), (13, 1)]
    ⟨Nat.prime_two, prime_3, prime_13⟩ (by decide +kernel)

private theorem prime_1987 : Nat.Prime 1987 :=
  prime_of_certificate 1987 2 [(2, 1), (3, 1), (331, 1)]
    ⟨Nat.prime_two, prime_3, prime_331⟩ (by decide +kernel)

private theorem prime_2411 : Nat.Prime 2411 :=
  prime_of_certificate 2411 6 [(2, 1), (5, 1), (241, 1)]
    ⟨Nat.prime_two, prime_5, prime_241⟩ (by decide +kernel)

private theorem prime_2417 : Nat.Prime 2417 :=
  prime_of_certificate 2417 3 [(2, 4), (151, 1)]
    ⟨Nat.prime_two, prime_151⟩ (by decide +kernel)

private theorem prime_3191 : Nat.Prime 3191 :=
  prime_of_certificate 3191 11 [(2, 1), (5, 1), (11, 1), (29, 1)]
    ⟨Nat.prime_two, prime_5, prime_11, prime_29⟩ (by decide +kernel)

private theorem prime_3767 : Nat.Prime 3767 :=
  prime_of_certificate 3767 5 [(2, 1), (7, 1), (269, 1)]
    ⟨Nat.prime_two, prime_7, prime_269⟩ (by decide +kernel)

private theorem prime_4649 : Nat.Prime 4649 :=
  prime_of_certificate 4649 3 [(2, 3), (7, 1), (83, 1)]
    ⟨Nat.prime_two, prime_7, prime_83⟩ (by decide +kernel)

private theorem prime_6317 : Nat.Prime 6317 :=
  prime_of_certificate 6317 2 [(2, 2), (1579, 1)]
    ⟨Nat.prime_two, prime_1579⟩ (by decide +kernel)

private theorem prime_7907 : Nat.Prime 7907 :=
  prime_of_certificate 7907 2 [(2, 1), (59, 1), (67, 1)]
    ⟨Nat.prime_two, prime_59, prime_67⟩ (by decide +kernel)

private theorem prime_8017 : Nat.Prime 8017 :=
  prime_of_certificate 8017 5 [(2, 4), (3, 1), (167, 1)]
    ⟨Nat.prime_two, prime_3, prime_167⟩ (by decide +kernel)

private theorem prime_8219 : Nat.Prime 8219 :=
  prime_of_certificate 8219 2 [(2, 1), (7, 1), (587, 1)]
    ⟨Nat.prime_two, prime_7, prime_587⟩ (by decide +kernel)

private theorem prime_10691 : Nat.Prime 10691 :=
  prime_of_certificate 10691 2 [(2, 1), (5, 1), (1069, 1)]
    ⟨Nat.prime_two, prime_5, prime_1069⟩ (by decide +kernel)

private theorem prime_10861 : Nat.Prime 10861 :=
  prime_of_certificate 10861 2 [(2, 2), (3, 1), (5, 1), (181, 1)]
    ⟨Nat.prime_two, prime_3, prime_5, prime_181⟩ (by decide +kernel)

private theorem prime_13933 : Nat.Prime 13933 :=
  prime_of_certificate 13933 2 [(2, 2), (3, 4), (43, 1)]
    ⟨Nat.prime_two, prime_3, prime_43⟩ (by decide +kernel)

private theorem prime_21377 : Nat.Prime 21377 :=
  prime_of_certificate 21377 3 [(2, 7), (167, 1)]
    ⟨Nat.prime_two, prime_167⟩ (by decide +kernel)

private theorem prime_21379 : Nat.Prime 21379 :=
  prime_of_certificate 21379 2 [(2, 1), (3, 1), (7, 1), (509, 1)]
    ⟨Nat.prime_two, prime_3, prime_7, prime_509⟩ (by decide +kernel)

private theorem prime_21383 : Nat.Prime 21383 :=
  prime_of_certificate 21383 5 [(2, 1), (10691, 1)]
    ⟨Nat.prime_two, prime_10691⟩ (by decide +kernel)

private theorem prime_21407 : Nat.Prime 21407 :=
  prime_of_certificate 21407 5 [(2, 1), (7, 1), (11, 1), (139, 1)]
    ⟨Nat.prime_two, prime_7, prime_11, prime_139⟩ (by decide +kernel)

private theorem prime_21587 : Nat.Prime 21587 :=
  prime_of_certificate 21587 2 [(2, 1), (43, 1), (251, 1)]
    ⟨Nat.prime_two, prime_43, prime_251⟩ (by decide +kernel)

private theorem prime_23687 : Nat.Prime 23687 :=
  prime_of_certificate 23687 5 [(2, 1), (13, 1), (911, 1)]
    ⟨Nat.prime_two, prime_13, prime_911⟩ (by decide +kernel)

private theorem prime_25703 : Nat.Prime 25703 :=
  prime_of_certificate 25703 5 [(2, 1), (71, 1), (181, 1)]
    ⟨Nat.prime_two, prime_71, prime_181⟩ (by decide +kernel)

private theorem prime_30137 : Nat.Prime 30137 :=
  prime_of_certificate 30137 3 [(2, 3), (3767, 1)]
    ⟨Nat.prime_two, prime_3767⟩ (by decide +kernel)

private theorem prime_30911 : Nat.Prime 30911 :=
  prime_of_certificate 30911 17 [(2, 1), (5, 1), (11, 1), (281, 1)]
    ⟨Nat.prime_two, prime_5, prime_11, prime_281⟩ (by decide +kernel)

private theorem prime_51407 : Nat.Prime 51407 :=
  prime_of_certificate 51407 5 [(2, 1), (25703, 1)]
    ⟨Nat.prime_two, prime_25703⟩ (by decide +kernel)

private theorem prime_58991 : Nat.Prime 58991 :=
  prime_of_certificate 58991 7 [(2, 1), (5, 1), (17, 1), (347, 1)]
    ⟨Nat.prime_two, prime_5, prime_17, prime_347⟩ (by decide +kernel)

private theorem prime_65167 : Nat.Prime 65167 :=
  prime_of_certificate 65167 5 [(2, 1), (3, 1), (10861, 1)]
    ⟨Nat.prime_two, prime_3, prime_10861⟩ (by decide +kernel)

private theorem prime_151609 : Nat.Prime 151609 :=
  prime_of_certificate 151609 7 [(2, 3), (3, 1), (6317, 1)]
    ⟨Nat.prime_two, prime_3, prime_6317⟩ (by decide +kernel)

private theorem prime_222779 : Nat.Prime 222779 :=
  prime_of_certificate 222779 2 [(2, 1), (23, 1), (29, 1), (167, 1)]
    ⟨Nat.prime_two, prime_23, prime_29, prime_167⟩ (by decide +kernel)

private theorem prime_510617 : Nat.Prime 510617 :=
  prime_of_certificate 510617 3 [(2, 3), (83, 1), (769, 1)]
    ⟨Nat.prime_two, prime_83, prime_769⟩ (by decide +kernel)

private theorem prime_511391 : Nat.Prime 511391 :=
  prime_of_certificate 511391 17 [(2, 1), (5, 1), (11, 1), (4649, 1)]
    ⟨Nat.prime_two, prime_5, prime_11, prime_4649⟩ (by decide +kernel)

private theorem prime_9700571 : Nat.Prime 9700571 :=
  prime_of_certificate 9700571 2 [(2, 1), (5, 1), (11, 2), (8017, 1)]
    ⟨Nat.prime_two, prime_5, prime_11, prime_8017⟩ (by decide +kernel)

private theorem prime_37872221 : Nat.Prime 37872221 :=
  prime_of_certificate 37872221 3 [(2, 2), (5, 1), (953, 1), (1987, 1)]
    ⟨Nat.prime_two, prime_5, prime_953, prime_1987⟩ (by decide +kernel)

private theorem prime_37872223 : Nat.Prime 37872223 :=
  prime_of_certificate 37872223 3 [(2, 1), (3, 1), (107, 1), (58991, 1)]
    ⟨Nat.prime_two, prime_3, prime_107, prime_58991⟩ (by decide +kernel)

private theorem prime_37872227 : Nat.Prime 37872227 :=
  prime_of_certificate 37872227 2 [(2, 1), (7, 1), (17, 1), (227, 1), (701, 1)]
    ⟨Nat.prime_two, prime_7, prime_17, prime_227, prime_701⟩ (by decide +kernel)

private theorem prime_37872251 : Nat.Prime 37872251 :=
  prime_of_certificate 37872251 2 [(2, 1), (5, 3), (13, 1), (43, 1), (271, 1)]
    ⟨Nat.prime_two, prime_5, prime_13, prime_43, prime_271⟩ (by decide +kernel)

private theorem prime_37872431 : Nat.Prime 37872431 :=
  prime_of_certificate 37872431 14 [(2, 1), (5, 1), (17, 1), (222779, 1)]
    ⟨Nat.prime_two, prime_5, prime_17, prime_222779⟩ (by decide +kernel)

private theorem prime_37874531 : Nat.Prime 37874531 :=
  prime_of_certificate 37874531 6 [(2, 1), (5, 1), (479, 1), (7907, 1)]
    ⟨Nat.prime_two, prime_5, prime_479, prime_7907⟩ (by decide +kernel)

private theorem prime_37902251 : Nat.Prime 37902251 :=
  prime_of_certificate 37902251 2 [(2, 1), (5, 3), (151609, 1)]
    ⟨Nat.prime_two, prime_5, prime_151609⟩ (by decide +kernel)

private theorem prime_38382731 : Nat.Prime 38382731 :=
  prime_of_certificate 38382731 2 [(2, 1), (5, 1), (467, 1), (8219, 1)]
    ⟨Nat.prime_two, prime_5, prime_467, prime_8219⟩ (by decide +kernel)

private theorem prime_47571911 : Nat.Prime 47571911 :=
  prime_of_certificate 47571911 7 [(2, 1), (5, 1), (73, 1), (65167, 1)]
    ⟨Nat.prime_two, prime_5, prime_73, prime_65167⟩ (by decide +kernel)

private theorem prime_260965091 : Nat.Prime 260965091 :=
  prime_of_certificate 260965091 2 [(2, 1), (5, 1), (1873, 1), (13933, 1)]
    ⟨Nat.prime_two, prime_5, prime_1873, prime_13933⟩ (by decide +kernel)

private theorem row1 : ∃ k : ℕ, 1 ≤ k ∧ A237196 k = 1 := by
  apply exists_of_certificate (p := 61) (by decide) (by decide) (by decide)
  · exact prime_61
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide +kernel) (by decide) (by decide)

private theorem row2 : ∃ k : ℕ, 1 ≤ k ∧ A237196 k = 2 := by
  apply exists_of_certificate (p := 59) (by decide) (by decide) (by decide)
  · exact ⟨prime_59, prime_61⟩
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide +kernel) (by decide) (by decide)

private theorem row3 : ∃ k : ℕ, 1 ≤ k ∧ A237196 k = 3 := by
  apply exists_of_certificate (p := 191) (by decide) (by decide) (by decide)
  · exact ⟨prime_191, prime_193, prime_197⟩
  · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by decide +kernel) (by decide) (by decide)

private theorem row4 : ∃ k : ℕ, 1 ≤ k ∧ A237196 k = 4 := by
  apply exists_of_certificate (p := 227) (by decide) (by decide) (by decide)
  · exact ⟨prime_227, prime_229, prime_233, prime_257⟩
  · exact Nat.not_prime_of_dvd_of_lt (m := 19) (by decide +kernel) (by decide) (by decide)

private theorem row5 : ∃ k : ℕ, 1 ≤ k ∧ A237196 k = 5 := by
  apply exists_of_certificate (p := 1277) (by decide) (by decide) (by decide)
  · exact ⟨prime_1277, prime_1279, prime_1283, prime_1307, prime_1487⟩
  · exact Nat.not_prime_of_dvd_of_lt (m := 17) (by decide +kernel) (by decide) (by decide)

private theorem row6 : ∃ k : ℕ, 1 ≤ k ∧ A237196 k = 6 := by
  apply exists_of_certificate (p := 101) (by decide) (by decide) (by decide)
  · exact ⟨prime_101, prime_103, prime_107, prime_131, prime_311, prime_2411⟩
  · exact Nat.not_prime_of_dvd_of_lt (m := 29) (by decide +kernel) (by decide) (by decide)

private theorem row7 : ∃ k : ℕ, 1 ≤ k ∧ A237196 k = 7 := by
  apply exists_of_certificate (p := 21377) (by decide) (by decide) (by decide)
  · exact ⟨prime_21377, prime_21379, prime_21383, prime_21407, prime_21587, prime_23687, prime_51407⟩
  · exact Nat.not_prime_of_dvd_of_lt (m := 241) (by decide +kernel) (by decide) (by decide)

private theorem row8 : ∃ k : ℕ, 1 ≤ k ∧ A237196 k = 8 := by
  apply exists_of_certificate (p := 107) (by decide) (by decide) (by decide)
  · exact ⟨prime_107, prime_109, prime_113, prime_137, prime_317, prime_2417, prime_30137, prime_510617⟩
  · exact Nat.not_prime_of_dvd_of_lt (m := 1579) (by decide +kernel) (by decide) (by decide)

private theorem row9 : ∃ k : ℕ, 1 ≤ k ∧ A237196 k = 9 := by
  apply exists_of_certificate (p := 881) (by decide) (by decide) (by decide)
  · exact ⟨prime_881, prime_883, prime_887, prime_911, prime_1091, prime_3191, prime_30911, prime_511391, prime_9700571⟩
  · exact Nat.not_prime_of_dvd_of_lt (m := 41) (by decide +kernel) (by decide) (by decide)

private theorem row10 : ∃ k : ℕ, 1 ≤ k ∧ A237196 k = 10 := by
  apply exists_of_certificate (p := 37872221) (by decide) (by decide) (by decide)
  · exact ⟨prime_37872221, prime_37872223, prime_37872227, prime_37872251, prime_37872431, prime_37874531, prime_37902251, prime_38382731, prime_47571911, prime_260965091⟩
  · exact Nat.not_prime_of_dvd_of_lt (m := 977) (by decide +kernel) (by decide) (by decide)

theorem first_range (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 10) : ∃ k : ℕ, 1 ≤ k ∧ A237196 k = n := by
  interval_cases n
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10

end PrimorialWitnessRows

theorem OMA.solution : OMA.R_oeis_a372648_R1_H1_R1.H1 := PrimorialWitnessRows.first_range
