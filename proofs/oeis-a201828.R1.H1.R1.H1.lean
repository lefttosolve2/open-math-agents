import OMAReductions.R_oeis_a201828_R1_H1_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.IntervalCases

namespace A201828Finite

open OMA.S_oeis_a201828

/- Witnesses were found using A201828, A000230, A195325 and the Prime Gap List.
   All primality and interval claims below have independent certificates. -/


/- The modular-residue argument follows the checked Lucas helper from
   proofs/oeis-a113889.R1.H1.R1.H2.lean. -/
private def bitExponent (e : ℕ) (bit : Bool) : ℕ :=
  if bit then e + e + 1 else e + e

private def bitRemainder (a m r : ℕ) (bit : Bool) : ℕ :=
  if bit then ((r * r) % m * (a % m)) % m else (r * r) % m

private theorem checkedBit {a m e r : ℕ} (h : a ^ e % m = r) (bit : Bool) :
    a ^ bitExponent e bit % m = bitRemainder a m r bit := by
  have hdouble : a ^ (e + e) % m = (r * r) % m := by
    rw [pow_add, Nat.mul_mod (a ^ e) (a ^ e) m, h]
  cases bit
  · exact hdouble
  · change a ^ (e + e + 1) % m = ((r * r) % m * (a % m)) % m
    rw [pow_succ, Nat.mul_mod (a ^ (e + e)) a m, hdouble]

private def chunkExponent (e : ℕ) (bits : List Bool) : ℕ := bits.foldl bitExponent e

private def chunkRemainder (a m r : ℕ) (bits : List Bool) : ℕ :=
  bits.foldl (bitRemainder a m) r

private theorem checkedChunk {a m e r e' r' : ℕ} (bits : List Bool)
    (h : a ^ e % m = r) (he : chunkExponent e bits = e')
    (hr : chunkRemainder a m r bits = r') : a ^ e' % m = r' := by
  rw [← he, ← hr]
  clear he hr
  induction bits generalizing e r with
  | nil => exact h
  | cons bit rest ih => exact ih (checkedBit h bit)

private def powerBits (e : ℕ) : List Bool :=
  (Nat.digits 2 e).reverse.map (fun bit => bit != 0)

private theorem certifyPower (a e m r : ℕ)
    (he : chunkExponent 0 (powerBits e) = e)
    (hr : chunkRemainder a m (1 % m) (powerBits e) = r) : a ^ e % m = r :=
  checkedChunk (powerBits e) (by simp) he hr

private theorem remainderAtExponent (a m e e' r : ℕ) (he : e = e')
    (h : a ^ e' % m = r) : a ^ e % m = r := he.symm ▸ h

private theorem remainderNotOneAtExponent (a m e e' r : ℕ) (he : e = e')
    (h : a ^ e' % m = r) (hr : r ≠ 1) : a ^ e % m ≠ 1 :=
  fun ho => hr ((remainderAtExponent a m e e' r he h).symm.trans ho)

private theorem primeFromFactors (p a : ℕ) (factors : List (ℕ × ℕ))
    (hprod : (factors.map (fun qk => qk.1 ^ qk.2)).prod = p - 1)
    (hpow : a ^ (p - 1) % p = 1)
    (hall : ∀ qk ∈ factors, a ^ ((p - 1) / qk.1) % p ≠ 1)
    (hp : 1 < p) (hL : ∀ qk ∈ factors, qk.1.Prime) : p.Prime := by
  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpow, Nat.cast_one]
  · intro q hq hdvd heq
    rw [← hprod] at hdvd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    obtain ⟨qk, hqk, rfl⟩ := List.mem_map.mp hr
    have hq' : q = qk.1 :=
      (Nat.prime_dvd_prime_iff_eq hq (hL qk hqk)).mp (hq.dvd_of_dvd_pow hqr)
    subst hq'
    apply hall qk hqk
    have h2 := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / qk.1)) 1 p).mp
      (by rw [Nat.cast_pow, Nat.cast_one]; exact heq)
    rw [h1] at h2
    exact h2

private def residueEq (a e p r : ℕ) : Bool :=
  (chunkExponent 0 (powerBits e) == e) &&
    (chunkRemainder a p (1 % p) (powerBits e) == r)

private theorem residueEq_sound {a e p r : ℕ} (h : residueEq a e p r = true) :
    a ^ e % p = r := by
  simp only [residueEq, Bool.and_eq_true, beq_iff_eq] at h
  exact certifyPower a e p r h.1 h.2

private def residueNeOne (a e p : ℕ) : Bool :=
  (chunkExponent 0 (powerBits e) == e) &&
    decide (chunkRemainder a p (1 % p) (powerBits e) ≠ 1)

private theorem residueNeOne_sound {a e p : ℕ} (h : residueNeOne a e p = true) :
    a ^ e % p ≠ 1 := by
  simp only [residueNeOne, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rw [certifyPower a e p _ h.1 rfl]
  exact h.2

private theorem primePowMod {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hlt : a < p) :
    a ^ (p - 1) % p = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hz : (a : ZMod p) ≠ 0 := by
    intro he
    have hmod : a % p = 0 := by
      simpa using (ZMod.natCast_eq_natCast_iff' a 0 p).mp (by simpa using he)
    rw [Nat.mod_eq_of_lt hlt] at hmod
    omega
  have hf := FiniteField.pow_card_sub_one_eq_one (a : ZMod p) hz
  rw [ZMod.card] at hf
  have hm := (ZMod.natCast_eq_natCast_iff' (a ^ (p - 1)) 1 p).mp
    (by simpa only [Nat.cast_pow, Nat.cast_one] using hf)
  rwa [Nat.mod_eq_of_lt hp.one_lt] at hm

private def knownPrime (seen : List ℕ) (p : ℕ) : Bool :=
  if p ≤ 1000 then decide p.Prime else seen.contains p

private theorem knownPrime_sound {seen : List ℕ} {p : ℕ} (hs : ∀ q ∈ seen, q.Prime)
    (h : knownPrime seen p = true) : p.Prime := by
  by_cases hp : p ≤ 1000
  · simpa only [knownPrime, if_pos hp, decide_eq_true_eq] using h
  · apply hs p
    simpa only [knownPrime, if_neg hp, List.contains_iff_mem] using h

private structure LucasRow where
  prime : ℕ
  base : ℕ
  factors : List (ℕ × ℕ)

private def checkLucas (seen : List ℕ) (c : LucasRow) : Bool :=
  (decide (1 < c.prime) &&
    ((c.factors.map (fun x => x.1 ^ x.2)).prod == c.prime - 1) &&
    residueEq c.base (c.prime - 1) c.prime 1) &&
  c.factors.all (fun x => knownPrime seen x.1 &&
    residueNeOne c.base ((c.prime - 1) / x.1) c.prime)

private theorem checkLucas_sound {seen : List ℕ} {c : LucasRow}
    (hs : ∀ p ∈ seen, p.Prime) (h : checkLucas seen c = true) : c.prime.Prime := by
  simp only [checkLucas, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  refine primeFromFactors c.prime c.base c.factors h.1.1.2
    (residueEq_sound h.1.2) ?_ h.1.1.1 ?_
  · intro x hx
    have hh : knownPrime seen x.1 = true ∧
        residueNeOne c.base ((c.prime - 1) / x.1) c.prime = true := by
      simpa only [Bool.and_eq_true] using h.2 x hx
    exact residueNeOne_sound hh.2
  · intro x hx
    have hh : knownPrime seen x.1 = true ∧
        residueNeOne c.base ((c.prime - 1) / x.1) c.prime = true := by
      simpa only [Bool.and_eq_true] using h.2 x hx
    exact knownPrime_sound hs hh.1

private def addKnown (seen : List ℕ) (rows : List LucasRow) : List ℕ :=
  rows.foldl (fun ps c => c.prime :: ps) seen

private def checkChain (seen : List ℕ) : List LucasRow → Bool
  | [] => true
  | c :: rows => checkLucas seen c && checkChain (c.prime :: seen) rows

private theorem checkChain_sound (rows : List LucasRow) {seen : List ℕ}
    (hs : ∀ p ∈ seen, p.Prime) (hc : checkChain seen rows = true) :
    ∀ p ∈ addKnown seen rows, p.Prime := by
  induction rows generalizing seen with
  | nil => exact hs
  | cons c rows ih =>
      simp only [checkChain, Bool.and_eq_true] at hc
      apply ih _ hc.2
      intro p hp
      rcases List.mem_cons.mp hp with he | hm
      · subst p
        exact checkLucas_sound hs hc.1
      · exact hs p hm

private def checkComposite (p : ℕ) (code : ℤ) : Bool :=
  let d := code.natAbs
  if 0 < code then decide (1 < d ∧ d < p) && (p % d == 0)
  else decide (0 < d ∧ d < p) && residueNeOne d (p - 1) p

private theorem checkComposite_sound {p : ℕ} {code : ℤ}
    (h : checkComposite p code = true) : ¬ p.Prime := by
  by_cases hc : 0 < code
  · simp only [checkComposite, if_pos hc, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h.2) h.1.1 h.1.2
  · simp only [checkComposite, if_neg hc, Bool.and_eq_true, decide_eq_true_eq] at h
    intro hp
    exact residueNeOne_sound h.2 (primePowMod hp h.1.1 h.1.2)

private def checkMember (seen : List ℕ) (p : ℕ) (code : ℤ) : Bool :=
  knownPrime seen p && checkComposite (p - 2) code

private theorem checkMember_sound {seen : List ℕ} {p : ℕ} {code : ℤ} (hs : ∀ q ∈ seen, q.Prime)
    (h : checkMember seen p code = true) : inA p := by
  simp only [checkMember, Bool.and_eq_true] at h
  exact ⟨knownPrime_sound hs h.1, checkComposite_sound h.2⟩

private def checkExcluded (seen : List ℕ) (p : ℕ) (code : ℤ) : Bool :=
  if code = 0 then knownPrime seen (p - 2) else checkComposite p code

private theorem checkExcluded_sound {seen : List ℕ} {p : ℕ} {code : ℤ} (hs : ∀ q ∈ seen, q.Prime)
    (h : checkExcluded seen p code = true) : ¬ inA p := by
  intro hp
  by_cases hc : code = 0
  · exact hp.2 (knownPrime_sound hs (by simpa only [checkExcluded, if_pos hc] using h))
  · exact (checkComposite_sound (by simpa only [checkExcluded, if_neg hc] using h)) hp.1

private def checkSpan (seen : List ℕ) (lo : ℕ) : List ℤ → Bool
  | [] => true
  | c :: cs => checkExcluded seen lo c && checkSpan seen (lo + 1) cs

private theorem noAFromSpan {seen : List ℕ} (hs : ∀ q ∈ seen, q.Prime) (cs : List ℤ) {lo : ℕ}
    (h : checkSpan seen lo cs = true) : ∀ r : ℕ, lo ≤ r → r < lo + cs.length → ¬ inA r := by
  induction cs generalizing lo with
  | nil =>
      simp only [List.length_nil, Nat.add_zero]
      intro r hlo hhi
      omega
  | cons c cs ih =>
      simp only [checkSpan, Bool.and_eq_true] at h
      intro r hlo hhi
      simp only [List.length_cons] at hhi
      by_cases hr : r = lo
      · subst r
        exact checkExcluded_sound hs h.1
      · exact ih h.2 r (by omega) (by omega)

private theorem fromWitness {seen : List ℕ} (hs : ∀ q ∈ seen, q.Prime)
    (n p q r : ℕ) (cp cq cr : ℤ) (between before after : List ℤ)
    (hp : checkMember seen p cp = true) (hq : checkMember seen q cq = true)
    (hr : checkMember seen r cr = true)
    (hb : p + 1 + between.length = q) (hl : p * n + 1 + before.length = r)
    (hh : r + 1 + after.length = q * n)
    (hbetween : checkSpan seen (p + 1) between = true)
    (hbefore : checkSpan seen (p * n + 1) before = true)
    (hafter : checkSpan seen (r + 1) after = true) : (a n).Prime := by
  have hpa := checkMember_sound hs hp
  have hqa := checkMember_sound hs hq
  have hra := checkMember_sound hs hr
  have qmem : q ∈ {x : ℕ | p < x ∧ inA x} := ⟨by omega, hqa⟩
  have hqle : nextA p ≤ q := Nat.sInf_le qmem
  have hnMem : nextA p ∈ {x : ℕ | p < x ∧ inA x} := Nat.sInf_mem ⟨q, qmem⟩
  have hn : p < nextA p ∧ inA (nextA p) := hnMem
  have hnext : nextA p = q := by
    by_contra ht
    exact noAFromSpan hs between hbetween (nextA p) (by omega) (by omega) hn.2
  have hset : ((Finset.Ioo (p * n) (q * n)).filter inA) = {r} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨htlo, hthi⟩, hta⟩
      by_contra ht
      rcases lt_or_gt_of_ne ht with hlt | hgt
      · exact noAFromSpan hs before hbefore t (by omega) (by omega) hta
      · exact noAFromSpan hs after hafter t (by omega) (by omega) hta
    · intro ht
      subst t
      exact ⟨⟨by omega, by omega⟩, hra⟩
  have p_mem : p ∈ {x : ℕ | inA x ∧ ((Finset.Ioo (x * n) (nextA x * n)).filter inA).card = 1} := by
    refine ⟨hpa, ?_⟩
    rw [hnext, hset, Finset.card_singleton]
  have ha_mem : a n ∈ {x : ℕ | inA x ∧ ((Finset.Ioo (x * n) (nextA x * n)).filter inA).card = 1} :=
    Nat.sInf_mem ⟨p, p_mem⟩
  exact ha_mem.1.1

private def seen0 : List ℕ := []
private theorem decoded0 : ∀ p ∈ seen0, p.Prime := by simp [seen0]

private def batch1 : List LucasRow := [
  ⟨1009, 11, [(2, 4), (3, 2), (7, 1)]⟩,
  ⟨1031, 14, [(2, 1), (5, 1), (103, 1)]⟩,
  ⟨1033, 5, [(2, 3), (3, 1), (43, 1)]⟩,
  ⟨1039, 3, [(2, 1), (3, 1), (173, 1)]⟩,
  ⟨1049, 3, [(2, 3), (131, 1)]⟩,
  ⟨1063, 3, [(2, 1), (3, 2), (59, 1)]⟩,
  ⟨1091, 2, [(2, 1), (5, 1), (109, 1)]⟩,
  ⟨1097, 3, [(2, 3), (137, 1)]⟩,
  ⟨1109, 2, [(2, 2), (277, 1)]⟩,
  ⟨1117, 2, [(2, 2), (3, 2), (31, 1)]⟩,
  ⟨1123, 2, [(2, 1), (3, 1), (11, 1), (17, 1)]⟩,
  ⟨1129, 11, [(2, 3), (3, 1), (47, 1)]⟩,
  ⟨1151, 17, [(2, 1), (5, 2), (23, 1)]⟩,
  ⟨1163, 5, [(2, 1), (7, 1), (83, 1)]⟩,
  ⟨1171, 2, [(2, 1), (3, 2), (5, 1), (13, 1)]⟩,
  ⟨1181, 7, [(2, 2), (5, 1), (59, 1)]⟩,
  ⟨1193, 3, [(2, 3), (149, 1)]⟩,
  ⟨1201, 11, [(2, 4), (3, 1), (5, 2)]⟩,
  ⟨1229, 2, [(2, 2), (307, 1)]⟩,
  ⟨1249, 7, [(2, 5), (3, 1), (13, 1)]⟩,
  ⟨1259, 2, [(2, 1), (17, 1), (37, 1)]⟩,
  ⟨1283, 2, [(2, 1), (641, 1)]⟩,
  ⟨1307, 2, [(2, 1), (653, 1)]⟩,
  ⟨1327, 3, [(2, 1), (3, 1), (13, 1), (17, 1)]⟩
]
private def seen1 : List ℕ := addKnown seen0 batch1
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem decoded1 : ∀ p ∈ seen1, p.Prime :=
  checkChain_sound batch1 (seen := seen0) decoded0 (by decide +kernel)

private def batch2 : List LucasRow := [
  ⟨1361, 3, [(2, 4), (5, 1), (17, 1)]⟩,
  ⟨1367, 5, [(2, 1), (683, 1)]⟩,
  ⟨1373, 2, [(2, 2), (7, 3)]⟩,
  ⟨1399, 13, [(2, 1), (3, 1), (233, 1)]⟩,
  ⟨1429, 6, [(2, 2), (3, 1), (7, 1), (17, 1)]⟩,
  ⟨1447, 3, [(2, 1), (3, 1), (241, 1)]⟩,
  ⟨1451, 2, [(2, 1), (5, 2), (29, 1)]⟩,
  ⟨1481, 3, [(2, 3), (5, 1), (37, 1)]⟩,
  ⟨1483, 2, [(2, 1), (3, 1), (13, 1), (19, 1)]⟩,
  ⟨1489, 14, [(2, 4), (3, 1), (31, 1)]⟩,
  ⟨1493, 2, [(2, 2), (373, 1)]⟩,
  ⟨1511, 11, [(2, 1), (5, 1), (151, 1)]⟩,
  ⟨1549, 2, [(2, 2), (3, 2), (43, 1)]⟩,
  ⟨1559, 19, [(2, 1), (19, 1), (41, 1)]⟩,
  ⟨1571, 2, [(2, 1), (5, 1), (157, 1)]⟩,
  ⟨1583, 5, [(2, 1), (7, 1), (113, 1)]⟩,
  ⟨1597, 11, [(2, 2), (3, 1), (7, 1), (19, 1)]⟩,
  ⟨1601, 3, [(2, 6), (5, 2)]⟩,
  ⟨1607, 5, [(2, 1), (11, 1), (73, 1)]⟩,
  ⟨1697, 3, [(2, 5), (53, 1)]⟩,
  ⟨1733, 2, [(2, 2), (433, 1)]⟩,
  ⟨1777, 5, [(2, 4), (3, 1), (37, 1)]⟩,
  ⟨1783, 10, [(2, 1), (3, 4), (11, 1)]⟩,
  ⟨1801, 11, [(2, 3), (3, 2), (5, 2)]⟩
]
private def seen2 : List ℕ := addKnown seen1 batch2
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem decoded2 : ∀ p ∈ seen2, p.Prime :=
  checkChain_sound batch2 (seen := seen1) decoded1 (by decide +kernel)

private def batch3 : List LucasRow := [
  ⟨1847, 5, [(2, 1), (13, 1), (71, 1)]⟩,
  ⟨1861, 2, [(2, 2), (3, 1), (5, 1), (31, 1)]⟩,
  ⟨1889, 3, [(2, 5), (59, 1)]⟩,
  ⟨1931, 2, [(2, 1), (5, 1), (193, 1)]⟩,
  ⟨1973, 2, [(2, 2), (17, 1), (29, 1)]⟩,
  ⟨2029, 2, [(2, 2), (3, 1), (13, 2)]⟩,
  ⟨2063, 5, [(2, 1), (1031, 1)]⟩,
  ⟨2113, 5, [(2, 6), (3, 1), (11, 1)]⟩,
  ⟨2137, 10, [(2, 3), (3, 1), (89, 1)]⟩,
  ⟨2141, 2, [(2, 2), (5, 1), (107, 1)]⟩,
  ⟨2161, 23, [(2, 4), (3, 3), (5, 1)]⟩,
  ⟨2213, 2, [(2, 2), (7, 1), (79, 1)]⟩,
  ⟨2251, 7, [(2, 1), (3, 2), (5, 3)]⟩,
  ⟨2267, 2, [(2, 1), (11, 1), (103, 1)]⟩,
  ⟨2281, 7, [(2, 3), (3, 1), (5, 1), (19, 1)]⟩,
  ⟨2339, 2, [(2, 1), (7, 1), (167, 1)]⟩,
  ⟨2377, 5, [(2, 3), (3, 3), (11, 1)]⟩,
  ⟨2381, 3, [(2, 2), (5, 1), (7, 1), (17, 1)]⟩,
  ⟨2383, 5, [(2, 1), (3, 1), (397, 1)]⟩,
  ⟨2389, 2, [(2, 2), (3, 1), (199, 1)]⟩,
  ⟨2399, 11, [(2, 1), (11, 1), (109, 1)]⟩,
  ⟨2543, 5, [(2, 1), (31, 1), (41, 1)]⟩,
  ⟨2657, 3, [(2, 5), (83, 1)]⟩,
  ⟨2663, 5, [(2, 1), (11, 3)]⟩
]
private def seen3 : List ℕ := addKnown seen2 batch3
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem decoded3 : ∀ p ∈ seen3, p.Prime :=
  checkChain_sound batch3 (seen := seen2) decoded2 (by decide +kernel)

private def batch4 : List LucasRow := [
  ⟨2677, 2, [(2, 2), (3, 1), (223, 1)]⟩,
  ⟨2689, 19, [(2, 7), (3, 1), (7, 1)]⟩,
  ⟨2693, 2, [(2, 2), (673, 1)]⟩,
  ⟨2707, 2, [(2, 1), (3, 1), (11, 1), (41, 1)]⟩,
  ⟨2741, 2, [(2, 2), (5, 1), (137, 1)]⟩,
  ⟨2749, 6, [(2, 2), (3, 1), (229, 1)]⟩,
  ⟨2753, 3, [(2, 6), (43, 1)]⟩,
  ⟨2837, 2, [(2, 2), (709, 1)]⟩,
  ⟨2851, 2, [(2, 1), (3, 1), (5, 2), (19, 1)]⟩,
  ⟨2861, 2, [(2, 2), (5, 1), (11, 1), (13, 1)]⟩,
  ⟨2903, 5, [(2, 1), (1451, 1)]⟩,
  ⟨2953, 13, [(2, 3), (3, 2), (41, 1)]⟩,
  ⟨2957, 2, [(2, 2), (739, 1)]⟩,
  ⟨3041, 3, [(2, 5), (5, 1), (19, 1)]⟩,
  ⟨3119, 7, [(2, 1), (1559, 1)]⟩,
  ⟨3169, 7, [(2, 5), (3, 2), (11, 1)]⟩,
  ⟨3217, 5, [(2, 4), (3, 1), (67, 1)]⟩,
  ⟨3251, 6, [(2, 1), (5, 3), (13, 1)]⟩,
  ⟨3253, 2, [(2, 2), (3, 1), (271, 1)]⟩,
  ⟨3259, 3, [(2, 1), (3, 2), (181, 1)]⟩,
  ⟨3307, 2, [(2, 1), (3, 1), (19, 1), (29, 1)]⟩,
  ⟨3319, 6, [(2, 1), (3, 1), (7, 1), (79, 1)]⟩,
  ⟨3323, 2, [(2, 1), (11, 1), (151, 1)]⟩,
  ⟨3347, 2, [(2, 1), (7, 1), (239, 1)]⟩
]
private def seen4 : List ℕ := addKnown seen3 batch4
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem decoded4 : ∀ p ∈ seen4, p.Prime :=
  checkChain_sound batch4 (seen := seen3) decoded3 (by decide +kernel)

private def batch5 : List LucasRow := [
  ⟨3461, 2, [(2, 2), (5, 1), (173, 1)]⟩,
  ⟨3511, 7, [(2, 1), (3, 3), (5, 1), (13, 1)]⟩,
  ⟨3539, 2, [(2, 1), (29, 1), (61, 1)]⟩,
  ⟨3583, 3, [(2, 1), (3, 2), (199, 1)]⟩,
  ⟨3643, 2, [(2, 1), (3, 1), (607, 1)]⟩,
  ⟨3691, 2, [(2, 1), (3, 2), (5, 1), (41, 1)]⟩,
  ⟨3719, 7, [(2, 1), (11, 1), (13, 2)]⟩,
  ⟨3779, 2, [(2, 1), (1889, 1)]⟩,
  ⟨3793, 5, [(2, 4), (3, 1), (79, 1)]⟩,
  ⟨3851, 2, [(2, 1), (5, 2), (7, 1), (11, 1)]⟩,
  ⟨3863, 5, [(2, 1), (1931, 1)]⟩,
  ⟨3889, 11, [(2, 4), (3, 5)]⟩,
  ⟨3911, 13, [(2, 1), (5, 1), (17, 1), (23, 1)]⟩,
  ⟨3919, 3, [(2, 1), (3, 1), (653, 1)]⟩,
  ⟨3947, 2, [(2, 1), (1973, 1)]⟩,
  ⟨4003, 2, [(2, 1), (3, 1), (23, 1), (29, 1)]⟩,
  ⟨4019, 2, [(2, 1), (7, 2), (41, 1)]⟩,
  ⟨4073, 3, [(2, 3), (509, 1)]⟩,
  ⟨4127, 5, [(2, 1), (2063, 1)]⟩,
  ⟨4289, 3, [(2, 6), (67, 1)]⟩,
  ⟨4357, 2, [(2, 2), (3, 2), (11, 2)]⟩,
  ⟨4397, 2, [(2, 2), (7, 1), (157, 1)]⟩,
  ⟨4517, 2, [(2, 2), (1129, 1)]⟩,
  ⟨4549, 6, [(2, 2), (3, 1), (379, 1)]⟩
]
private def seen5 : List ℕ := addKnown seen4 batch5
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem decoded5 : ∀ p ∈ seen5, p.Prime :=
  checkChain_sound batch5 (seen := seen4) decoded4 (by decide +kernel)

private def batch6 : List LucasRow := [
  ⟨4591, 11, [(2, 1), (3, 3), (5, 1), (17, 1)]⟩,
  ⟨4637, 2, [(2, 2), (19, 1), (61, 1)]⟩,
  ⟨4651, 3, [(2, 1), (3, 1), (5, 2), (31, 1)]⟩,
  ⟨4679, 11, [(2, 1), (2339, 1)]⟩,
  ⟨4723, 2, [(2, 1), (3, 1), (787, 1)]⟩,
  ⟨4799, 7, [(2, 1), (2399, 1)]⟩,
  ⟨4861, 11, [(2, 2), (3, 5), (5, 1)]⟩,
  ⟨5087, 5, [(2, 1), (2543, 1)]⟩,
  ⟨5147, 2, [(2, 1), (31, 1), (83, 1)]⟩,
  ⟨5197, 7, [(2, 2), (3, 1), (433, 1)]⟩,
  ⟨5323, 5, [(2, 1), (3, 1), (887, 1)]⟩,
  ⟨5333, 2, [(2, 2), (31, 1), (43, 1)]⟩,
  ⟨5381, 3, [(2, 2), (5, 1), (269, 1)]⟩,
  ⟨5413, 5, [(2, 2), (3, 1), (11, 1), (41, 1)]⟩,
  ⟨5417, 3, [(2, 3), (677, 1)]⟩,
  ⟨5419, 3, [(2, 1), (3, 2), (7, 1), (43, 1)]⟩,
  ⟨5443, 2, [(2, 1), (3, 1), (907, 1)]⟩,
  ⟨5573, 2, [(2, 2), (7, 1), (199, 1)]⟩,
  ⟨5689, 11, [(2, 3), (3, 2), (79, 1)]⟩,
  ⟨5717, 2, [(2, 2), (1429, 1)]⟩,
  ⟨5791, 6, [(2, 1), (3, 1), (5, 1), (193, 1)]⟩,
  ⟨5807, 5, [(2, 1), (2903, 1)]⟩,
  ⟨5851, 2, [(2, 1), (3, 2), (5, 2), (13, 1)]⟩,
  ⟨5897, 3, [(2, 3), (11, 1), (67, 1)]⟩
]
private def seen6 : List ℕ := addKnown seen5 batch6
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem decoded6 : ∀ p ∈ seen6, p.Prime :=
  checkChain_sound batch6 (seen := seen5) decoded5 (by decide +kernel)

private def batch7 : List LucasRow := [
  ⟨6011, 2, [(2, 1), (5, 1), (601, 1)]⟩,
  ⟨6101, 2, [(2, 2), (5, 2), (61, 1)]⟩,
  ⟨6113, 3, [(2, 5), (191, 1)]⟩,
  ⟨6133, 5, [(2, 2), (3, 1), (7, 1), (73, 1)]⟩,
  ⟨6311, 7, [(2, 1), (5, 1), (631, 1)]⟩,
  ⟨6421, 6, [(2, 2), (3, 1), (5, 1), (107, 1)]⟩,
  ⟨6481, 7, [(2, 4), (3, 4), (5, 1)]⟩,
  ⟨6551, 17, [(2, 1), (5, 2), (131, 1)]⟩,
  ⟨6761, 3, [(2, 3), (5, 1), (13, 2)]⟩,
  ⟨6871, 3, [(2, 1), (3, 1), (5, 1), (229, 1)]⟩,
  ⟨6959, 7, [(2, 1), (7, 2), (71, 1)]⟩,
  ⟨6961, 13, [(2, 4), (3, 1), (5, 1), (29, 1)]⟩,
  ⟨7001, 3, [(2, 3), (5, 3), (7, 1)]⟩,
  ⟨7079, 7, [(2, 1), (3539, 1)]⟩,
  ⟨7129, 7, [(2, 3), (3, 4), (11, 1)]⟩,
  ⟨7159, 3, [(2, 1), (3, 1), (1193, 1)]⟩,
  ⟨7211, 2, [(2, 1), (5, 1), (7, 1), (103, 1)]⟩,
  ⟨7219, 2, [(2, 1), (3, 2), (401, 1)]⟩,
  ⟨7499, 2, [(2, 1), (23, 1), (163, 1)]⟩,
  ⟨7559, 13, [(2, 1), (3779, 1)]⟩,
  ⟨7589, 2, [(2, 2), (7, 1), (271, 1)]⟩,
  ⟨7699, 3, [(2, 1), (3, 1), (1283, 1)]⟩,
  ⟨7703, 5, [(2, 1), (3851, 1)]⟩,
  ⟨7741, 7, [(2, 2), (3, 2), (5, 1), (43, 1)]⟩
]
private def seen7 : List ℕ := addKnown seen6 batch7
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem decoded7 : ∀ p ∈ seen7, p.Prime :=
  checkChain_sound batch7 (seen := seen6) decoded6 (by decide +kernel)

private def batch8 : List LucasRow := [
  ⟨8009, 3, [(2, 3), (7, 1), (11, 1), (13, 1)]⟩,
  ⟨8039, 11, [(2, 1), (4019, 1)]⟩,
  ⟨8117, 2, [(2, 2), (2029, 1)]⟩,
  ⟨8167, 3, [(2, 1), (3, 1), (1361, 1)]⟩,
  ⟨8269, 2, [(2, 2), (3, 1), (13, 1), (53, 1)]⟩,
  ⟨8273, 3, [(2, 4), (11, 1), (47, 1)]⟩,
  ⟨8369, 3, [(2, 4), (523, 1)]⟩,
  ⟨8537, 3, [(2, 3), (11, 1), (97, 1)]⟩,
  ⟨8867, 2, [(2, 1), (11, 1), (13, 1), (31, 1)]⟩,
  ⟨9209, 3, [(2, 3), (1151, 1)]⟩,
  ⟨9341, 2, [(2, 2), (5, 1), (467, 1)]⟩,
  ⟨9419, 2, [(2, 1), (17, 1), (277, 1)]⟩,
  ⟨9421, 2, [(2, 2), (3, 1), (5, 1), (157, 1)]⟩,
  ⟨9473, 3, [(2, 8), (37, 1)]⟩,
  ⟨9479, 7, [(2, 1), (7, 1), (677, 1)]⟩,
  ⟨9769, 13, [(2, 3), (3, 1), (11, 1), (37, 1)]⟩,
  ⟨9859, 2, [(2, 1), (3, 1), (31, 1), (53, 1)]⟩,
  ⟨9871, 3, [(2, 1), (3, 1), (5, 1), (7, 1), (47, 1)]⟩,
  ⟨9883, 2, [(2, 1), (3, 4), (61, 1)]⟩,
  ⟨10499, 2, [(2, 1), (29, 1), (181, 1)]⟩,
  ⟨10613, 2, [(2, 2), (7, 1), (379, 1)]⟩,
  ⟨11057, 3, [(2, 4), (691, 1)]⟩,
  ⟨11087, 5, [(2, 1), (23, 1), (241, 1)]⟩,
  ⟨11311, 3, [(2, 1), (3, 1), (5, 1), (13, 1), (29, 1)]⟩
]
private def seen8 : List ℕ := addKnown seen7 batch8
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem decoded8 : ∀ p ∈ seen8, p.Prime :=
  checkChain_sound batch8 (seen := seen7) decoded7 (by decide +kernel)

private def batch9 : List LucasRow := [
  ⟨11503, 3, [(2, 1), (3, 4), (71, 1)]⟩,
  ⟨11719, 6, [(2, 1), (3, 3), (7, 1), (31, 1)]⟩,
  ⟨12011, 2, [(2, 1), (5, 1), (1201, 1)]⟩,
  ⟨12203, 2, [(2, 1), (6101, 1)]⟩,
  ⟨12401, 3, [(2, 4), (5, 2), (31, 1)]⟩,
  ⟨12823, 3, [(2, 1), (3, 1), (2137, 1)]⟩,
  ⟨13093, 6, [(2, 2), (3, 1), (1091, 1)]⟩,
  ⟨13291, 2, [(2, 1), (3, 1), (5, 1), (443, 1)]⟩,
  ⟨13499, 6, [(2, 1), (17, 1), (397, 1)]⟩,
  ⟨13523, 2, [(2, 1), (6761, 1)]⟩,
  ⟨13553, 3, [(2, 4), (7, 1), (11, 2)]⟩,
  ⟨13627, 2, [(2, 1), (3, 2), (757, 1)]⟩,
  ⟨13697, 3, [(2, 7), (107, 1)]⟩,
  ⟨14251, 3, [(2, 1), (3, 1), (5, 3), (19, 1)]⟩,
  ⟨14947, 2, [(2, 1), (3, 1), (47, 1), (53, 1)]⟩,
  ⟨15073, 5, [(2, 5), (3, 1), (157, 1)]⟩,
  ⟨15193, 5, [(2, 3), (3, 2), (211, 1)]⟩,
  ⟨15259, 2, [(2, 1), (3, 1), (2543, 1)]⟩,
  ⟨15263, 5, [(2, 1), (13, 1), (587, 1)]⟩,
  ⟨15313, 5, [(2, 4), (3, 1), (11, 1), (29, 1)]⟩,
  ⟨15473, 3, [(2, 4), (967, 1)]⟩,
  ⟨15973, 7, [(2, 2), (3, 1), (11, 3)]⟩,
  ⟨16141, 6, [(2, 2), (3, 1), (5, 1), (269, 1)]⟩,
  ⟨16447, 3, [(2, 1), (3, 1), (2741, 1)]⟩
]
private def seen9 : List ℕ := addKnown seen8 batch9
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem decoded9 : ∀ p ∈ seen9, p.Prime :=
  checkChain_sound batch9 (seen := seen8) decoded8 (by decide +kernel)

private def batch10 : List LucasRow := [
  ⟨16651, 2, [(2, 1), (3, 2), (5, 2), (37, 1)]⟩,
  ⟨16879, 3, [(2, 1), (3, 1), (29, 1), (97, 1)]⟩,
  ⟨17167, 3, [(2, 1), (3, 1), (2861, 1)]⟩,
  ⟨17207, 5, [(2, 1), (7, 1), (1229, 1)]⟩,
  ⟨17291, 6, [(2, 1), (5, 1), (7, 1), (13, 1), (19, 1)]⟩,
  ⟨17579, 2, [(2, 1), (11, 1), (17, 1), (47, 1)]⟩,
  ⟨18049, 13, [(2, 7), (3, 1), (47, 1)]⟩,
  ⟨18493, 2, [(2, 2), (3, 1), (23, 1), (67, 1)]⟩,
  ⟨18593, 3, [(2, 5), (7, 1), (83, 1)]⟩,
  ⟨18911, 14, [(2, 1), (5, 1), (31, 1), (61, 1)]⟩,
  ⟨18973, 2, [(2, 2), (3, 2), (17, 1), (31, 1)]⟩,
  ⟨19009, 23, [(2, 6), (3, 3), (11, 1)]⟩,
  ⟨20113, 10, [(2, 4), (3, 1), (419, 1)]⟩,
  ⟨20369, 3, [(2, 4), (19, 1), (67, 1)]⟩,
  ⟨21107, 2, [(2, 1), (61, 1), (173, 1)]⟩,
  ⟨21149, 3, [(2, 2), (17, 1), (311, 1)]⟩,
  ⟨21817, 7, [(2, 3), (3, 3), (101, 1)]⟩,
  ⟨21821, 2, [(2, 2), (5, 1), (1091, 1)]⟩,
  ⟨22091, 2, [(2, 1), (5, 1), (47, 2)]⟩,
  ⟨22639, 6, [(2, 1), (3, 1), (7, 3), (11, 1)]⟩,
  ⟨23291, 6, [(2, 1), (5, 1), (17, 1), (137, 1)]⟩,
  ⟨23549, 2, [(2, 2), (7, 1), (29, 2)]⟩,
  ⟨24329, 3, [(2, 3), (3041, 1)]⟩,
  ⟨24407, 5, [(2, 1), (12203, 1)]⟩
]
private def seen10 : List ℕ := addKnown seen9 batch10
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem decoded10 : ∀ p ∈ seen10, p.Prime :=
  checkChain_sound batch10 (seen := seen9) decoded9 (by decide +kernel)

private def batch11 : List LucasRow := [
  ⟨27103, 3, [(2, 1), (3, 1), (4517, 1)]⟩,
  ⟨27107, 2, [(2, 1), (13553, 1)]⟩,
  ⟨27143, 5, [(2, 1), (41, 1), (331, 1)]⟩,
  ⟨27823, 6, [(2, 1), (3, 1), (4637, 1)]⟩,
  ⟨28087, 3, [(2, 1), (3, 1), (31, 1), (151, 1)]⟩,
  ⟨28513, 5, [(2, 5), (3, 4), (11, 1)]⟩,
  ⟨28517, 2, [(2, 2), (7129, 1)]⟩,
  ⟨28813, 2, [(2, 2), (3, 1), (7, 4)]⟩,
  ⟨29153, 3, [(2, 5), (911, 1)]⟩,
  ⟨29851, 2, [(2, 1), (3, 1), (5, 2), (199, 1)]⟩,
  ⟨30703, 3, [(2, 1), (3, 1), (7, 1), (17, 1), (43, 1)]⟩,
  ⟨30727, 3, [(2, 1), (3, 3), (569, 1)]⟩,
  ⟨32531, 2, [(2, 1), (5, 1), (3253, 1)]⟩,
  ⟨33529, 7, [(2, 3), (3, 1), (11, 1), (127, 1)]⟩,
  ⟨33533, 2, [(2, 2), (83, 1), (101, 1)]⟩,
  ⟨34499, 2, [(2, 1), (47, 1), (367, 1)]⟩,
  ⟨35111, 13, [(2, 1), (5, 1), (3511, 1)]⟩,
  ⟨35401, 13, [(2, 3), (3, 1), (5, 2), (59, 1)]⟩,
  ⟨35729, 3, [(2, 4), (7, 1), (11, 1), (29, 1)]⟩,
  ⟨35831, 11, [(2, 1), (5, 1), (3583, 1)]⟩,
  ⟨38501, 2, [(2, 2), (5, 3), (7, 1), (11, 1)]⟩,
  ⟨38557, 2, [(2, 2), (3, 4), (7, 1), (17, 1)]⟩,
  ⟨38561, 3, [(2, 5), (5, 1), (241, 1)]⟩,
  ⟨40387, 2, [(2, 1), (3, 1), (53, 1), (127, 1)]⟩
]
private def seen11 : List ℕ := addKnown seen10 batch11
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem decoded11 : ∀ p ∈ seen11, p.Prime :=
  checkChain_sound batch11 (seen := seen10) decoded10 (by decide +kernel)

private def batch12 : List LucasRow := [
  ⟨41141, 2, [(2, 2), (5, 1), (11, 2), (17, 1)]⟩,
  ⟨41227, 2, [(2, 1), (3, 1), (6871, 1)]⟩,
  ⟨42967, 3, [(2, 1), (3, 2), (7, 1), (11, 1), (31, 1)]⟩,
  ⟨43313, 3, [(2, 4), (2707, 1)]⟩,
  ⟨44351, 19, [(2, 1), (5, 2), (887, 1)]⟩,
  ⟨44651, 2, [(2, 1), (5, 2), (19, 1), (47, 1)]⟩,
  ⟨44983, 3, [(2, 1), (3, 3), (7, 2), (17, 1)]⟩,
  ⟨44987, 2, [(2, 1), (83, 1), (271, 1)]⟩,
  ⟨45341, 2, [(2, 2), (5, 1), (2267, 1)]⟩,
  ⟨45673, 5, [(2, 3), (3, 1), (11, 1), (173, 1)]⟩,
  ⟨45677, 2, [(2, 2), (19, 1), (601, 1)]⟩,
  ⟨46229, 2, [(2, 2), (7, 1), (13, 1), (127, 1)]⟩,
  ⟨46511, 11, [(2, 1), (5, 1), (4651, 1)]⟩,
  ⟨49811, 6, [(2, 1), (5, 1), (17, 1), (293, 1)]⟩,
  ⟨50087, 5, [(2, 1), (79, 1), (317, 1)]⟩,
  ⟨50777, 3, [(2, 3), (11, 1), (577, 1)]⟩,
  ⟨51473, 3, [(2, 4), (3217, 1)]⟩,
  ⟨54287, 5, [(2, 1), (27143, 1)]⟩,
  ⟨54497, 3, [(2, 5), (13, 1), (131, 1)]⟩,
  ⟨56629, 2, [(2, 2), (3, 2), (11, 2), (13, 1)]⟩,
  ⟨56633, 3, [(2, 3), (7079, 1)]⟩,
  ⟨56671, 3, [(2, 1), (3, 1), (5, 1), (1889, 1)]⟩,
  ⟨57193, 5, [(2, 3), (3, 1), (2383, 1)]⟩,
  ⟨57413, 2, [(2, 2), (31, 1), (463, 1)]⟩
]
private def seen12 : List ℕ := addKnown seen11 batch12
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem decoded12 : ∀ p ∈ seen12, p.Prime :=
  checkChain_sound batch12 (seen := seen11) decoded11 (by decide +kernel)

private def batch13 : List LucasRow := [
  ⟨57457, 5, [(2, 4), (3, 3), (7, 1), (19, 1)]⟩,
  ⟨57649, 13, [(2, 4), (3, 1), (1201, 1)]⟩,
  ⟨57653, 2, [(2, 2), (7, 1), (29, 1), (71, 1)]⟩,
  ⟨58111, 12, [(2, 1), (3, 1), (5, 1), (13, 1), (149, 1)]⟩,
  ⟨60773, 2, [(2, 2), (15193, 1)]⟩,
  ⟨61001, 3, [(2, 3), (5, 3), (61, 1)]⟩,
  ⟨62323, 2, [(2, 1), (3, 1), (13, 1), (17, 1), (47, 1)]⟩,
  ⟨62761, 7, [(2, 3), (3, 1), (5, 1), (523, 1)]⟩,
  ⟨63029, 2, [(2, 2), (7, 1), (2251, 1)]⟩,
  ⟨63361, 37, [(2, 7), (3, 2), (5, 1), (11, 1)]⟩,
  ⟨68743, 3, [(2, 1), (3, 3), (19, 1), (67, 1)]⟩,
  ⟨70223, 5, [(2, 1), (35111, 1)]⟩,
  ⟨70501, 2, [(2, 2), (3, 1), (5, 3), (47, 1)]⟩,
  ⟨70937, 3, [(2, 3), (8867, 1)]⟩,
  ⟨71983, 3, [(2, 1), (3, 3), (31, 1), (43, 1)]⟩,
  ⟨72271, 3, [(2, 1), (3, 2), (5, 1), (11, 1), (73, 1)]⟩,
  ⟨73673, 3, [(2, 3), (9209, 1)]⟩,
  ⟨74287, 3, [(2, 1), (3, 2), (4127, 1)]⟩,
  ⟨74377, 5, [(2, 3), (3, 2), (1033, 1)]⟩,
  ⟨74381, 2, [(2, 2), (5, 1), (3719, 1)]⟩,
  ⟨74731, 2, [(2, 1), (3, 1), (5, 1), (47, 1), (53, 1)]⟩,
  ⟨75329, 3, [(2, 6), (11, 1), (107, 1)]⟩,
  ⟨75353, 3, [(2, 3), (9419, 1)]⟩,
  ⟨75541, 2, [(2, 2), (3, 1), (5, 1), (1259, 1)]⟩
]
private def seen13 : List ℕ := addKnown seen12 batch13
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem decoded13 : ∀ p ∈ seen13, p.Prime :=
  checkChain_sound batch13 (seen := seen12) decoded12 (by decide +kernel)

private def batch14 : List LucasRow := [
  ⟨75833, 3, [(2, 3), (9479, 1)]⟩,
  ⟨77743, 3, [(2, 1), (3, 2), (7, 1), (617, 1)]⟩,
  ⟨77761, 11, [(2, 6), (3, 5), (5, 1)]⟩,
  ⟨79147, 2, [(2, 1), (3, 2), (4397, 1)]⟩,
  ⟨79151, 13, [(2, 1), (5, 2), (1583, 1)]⟩,
  ⟨83579, 2, [(2, 1), (11, 1), (29, 1), (131, 1)]⟩,
  ⟨83609, 3, [(2, 3), (7, 1), (1493, 1)]⟩,
  ⟨85751, 14, [(2, 1), (5, 3), (7, 3)]⟩,
  ⟨86627, 2, [(2, 1), (43313, 1)]⟩,
  ⟨86629, 2, [(2, 2), (3, 1), (7219, 1)]⟩,
  ⟨88289, 3, [(2, 5), (31, 1), (89, 1)]⟩,
  ⟨89387, 2, [(2, 1), (11, 1), (17, 1), (239, 1)]⟩,
  ⟨90631, 3, [(2, 1), (3, 2), (5, 1), (19, 1), (53, 1)]⟩,
  ⟨92459, 2, [(2, 1), (46229, 1)]⟩,
  ⟨96847, 3, [(2, 1), (3, 1), (16141, 1)]⟩,
  ⟨96851, 2, [(2, 1), (5, 2), (13, 1), (149, 1)]⟩,
  ⟨98129, 3, [(2, 4), (6133, 1)]⟩,
  ⟨98711, 13, [(2, 1), (5, 1), (9871, 1)]⟩,
  ⟨99623, 5, [(2, 1), (49811, 1)]⟩,
  ⟨101599, 11, [(2, 1), (3, 1), (7, 1), (41, 1), (59, 1)]⟩,
  ⟨101603, 2, [(2, 1), (37, 1), (1373, 1)]⟩,
  ⟨103837, 5, [(2, 2), (3, 1), (17, 1), (509, 1)]⟩,
  ⟨107507, 2, [(2, 1), (7, 2), (1097, 1)]⟩,
  ⟨107509, 6, [(2, 2), (3, 1), (17, 2), (31, 1)]⟩
]
private def seen14 : List ℕ := addKnown seen13 batch14
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem decoded14 : ∀ p ∈ seen14, p.Prime :=
  checkChain_sound batch14 (seen := seen13) decoded13 (by decide +kernel)

private def batch15 : List LucasRow := [
  ⟨108541, 2, [(2, 2), (3, 4), (5, 1), (67, 1)]⟩,
  ⟨112997, 2, [(2, 2), (13, 1), (41, 1), (53, 1)]⟩,
  ⟨119087, 5, [(2, 1), (11, 1), (5413, 1)]⟩,
  ⟨119773, 2, [(2, 2), (3, 3), (1109, 1)]⟩,
  ⟨123583, 5, [(2, 1), (3, 1), (43, 1), (479, 1)]⟩,
  ⟨130927, 5, [(2, 1), (3, 1), (21821, 1)]⟩,
  ⟨131149, 10, [(2, 2), (3, 2), (3643, 1)]⟩,
  ⟨132911, 7, [(2, 1), (5, 1), (13291, 1)]⟩,
  ⟨135271, 11, [(2, 1), (3, 4), (5, 1), (167, 1)]⟩,
  ⟨138403, 2, [(2, 1), (3, 3), (11, 1), (233, 1)]⟩,
  ⟨139747, 2, [(2, 1), (3, 1), (23291, 1)]⟩,
  ⟨145423, 3, [(2, 1), (3, 3), (2693, 1)]⟩,
  ⟨147347, 2, [(2, 1), (73673, 1)]⟩,
  ⟨150707, 2, [(2, 1), (75353, 1)]⟩,
  ⟨151057, 10, [(2, 4), (3, 2), (1049, 1)]⟩,
  ⟨158113, 5, [(2, 5), (3, 4), (61, 1)]⟩,
  ⟨158863, 10, [(2, 1), (3, 1), (11, 1), (29, 1), (83, 1)]⟩,
  ⟨159293, 2, [(2, 2), (7, 1), (5689, 1)]⟩,
  ⟨160781, 2, [(2, 2), (5, 1), (8039, 1)]⟩,
  ⟨166667, 2, [(2, 1), (167, 1), (499, 1)]⟩,
  ⟨167159, 11, [(2, 1), (83579, 1)]⟩,
  ⟨167987, 2, [(2, 1), (7, 1), (13, 2), (71, 1)]⟩,
  ⟨172243, 2, [(2, 1), (3, 2), (7, 1), (1367, 1)]⟩,
  ⟨194057, 3, [(2, 3), (127, 1), (191, 1)]⟩
]
private def seen15 : List ℕ := addKnown seen14 batch15
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem decoded15 : ∀ p ∈ seen15, p.Prime :=
  checkChain_sound batch15 (seen := seen14) decoded14 (by decide +kernel)

private def batch16 : List LucasRow := [
  ⟨197423, 5, [(2, 1), (98711, 1)]⟩,
  ⟨201937, 5, [(2, 4), (3, 1), (7, 1), (601, 1)]⟩,
  ⟨209213, 2, [(2, 2), (193, 1), (271, 1)]⟩,
  ⟨214987, 3, [(2, 1), (3, 1), (35831, 1)]⟩,
  ⟨226547, 2, [(2, 1), (227, 1), (499, 1)]⟩,
  ⟨228773, 2, [(2, 2), (57193, 1)]⟩,
  ⟨236653, 5, [(2, 2), (3, 1), (13, 1), (37, 1), (41, 1)]⟩,
  ⟨239423, 5, [(2, 1), (59, 1), (2029, 1)]⟩,
  ⟨243577, 5, [(2, 3), (3, 2), (17, 1), (199, 1)]⟩,
  ⟨253789, 2, [(2, 2), (3, 1), (21149, 1)]⟩,
  ⟨254713, 10, [(2, 3), (3, 1), (10613, 1)]⟩,
  ⟨261011, 7, [(2, 1), (5, 1), (43, 1), (607, 1)]⟩,
  ⟨265861, 6, [(2, 2), (3, 2), (5, 1), (7, 1), (211, 1)]⟩,
  ⟨272171, 2, [(2, 1), (5, 1), (17, 1), (1601, 1)]⟩,
  ⟨274973, 2, [(2, 2), (68743, 1)]⟩,
  ⟨278651, 2, [(2, 1), (5, 2), (5573, 1)]⟩,
  ⟨296251, 2, [(2, 1), (3, 1), (5, 4), (79, 1)]⟩,
  ⟨300973, 2, [(2, 2), (3, 1), (7, 1), (3583, 1)]⟩,
  ⟨300977, 3, [(2, 4), (13, 1), (1447, 1)]⟩,
  ⟨307031, 7, [(2, 1), (5, 1), (30703, 1)]⟩,
  ⟨308809, 11, [(2, 3), (3, 2), (4289, 1)]⟩,
  ⟨308813, 3, [(2, 2), (7, 1), (41, 1), (269, 1)]⟩,
  ⟨324809, 3, [(2, 3), (11, 1), (3691, 1)]⟩,
  ⟨326099, 2, [(2, 1), (103, 1), (1583, 1)]⟩
]
private def seen16 : List ℕ := addKnown seen15 batch16
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem decoded16 : ∀ p ∈ seen16, p.Prime :=
  checkChain_sound batch16 (seen := seen15) decoded15 (by decide +kernel)

private def batch17 : List LucasRow := [
  ⟨334319, 13, [(2, 1), (167159, 1)]⟩,
  ⟨343037, 2, [(2, 2), (191, 1), (449, 1)]⟩,
  ⟨345757, 2, [(2, 2), (3, 1), (28813, 1)]⟩,
  ⟨346933, 2, [(2, 2), (3, 2), (23, 1), (419, 1)]⟩,
  ⟨347671, 7, [(2, 1), (3, 2), (5, 1), (3863, 1)]⟩,
  ⟨348451, 10, [(2, 1), (3, 1), (5, 2), (23, 1), (101, 1)]⟩,
  ⟨351847, 5, [(2, 1), (3, 2), (11, 1), (1777, 1)]⟩,
  ⟨351851, 2, [(2, 1), (5, 2), (31, 1), (227, 1)]⟩,
  ⟨373019, 2, [(2, 1), (41, 1), (4549, 1)]⟩,
  ⟨375457, 7, [(2, 5), (3, 1), (3911, 1)]⟩,
  ⟨396733, 2, [(2, 2), (3, 1), (7, 1), (4723, 1)]⟩,
  ⟨396833, 3, [(2, 5), (12401, 1)]⟩,
  ⟨402299, 2, [(2, 1), (13, 1), (15473, 1)]⟩,
  ⟨407503, 3, [(2, 1), (3, 2), (22639, 1)]⟩,
  ⟨430811, 2, [(2, 1), (5, 1), (67, 1), (643, 1)]⟩,
  ⟨434297, 3, [(2, 3), (54287, 1)]⟩,
  ⟨436841, 3, [(2, 3), (5, 1), (67, 1), (163, 1)]⟩,
  ⟨454451, 2, [(2, 1), (5, 2), (61, 1), (149, 1)]⟩,
  ⟨455407, 6, [(2, 1), (3, 1), (7, 2), (1549, 1)]⟩,
  ⟨457547, 2, [(2, 1), (228773, 1)]⟩,
  ⟨489263, 5, [(2, 1), (223, 1), (1097, 1)]⟩,
  ⟨514531, 2, [(2, 1), (3, 2), (5, 1), (5717, 1)]⟩,
  ⟨514967, 5, [(2, 1), (37, 1), (6959, 1)]⟩,
  ⟨521153, 3, [(2, 6), (17, 1), (479, 1)]⟩
]
private def seen17 : List ℕ := addKnown seen16 batch17
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem decoded17 : ∀ p ∈ seen17, p.Prime :=
  checkChain_sound batch17 (seen := seen16) decoded16 (by decide +kernel)

private def batch18 : List LucasRow := [
  ⟨533809, 14, [(2, 4), (3, 2), (11, 1), (337, 1)]⟩,
  ⟨545483, 2, [(2, 1), (7, 1), (47, 1), (829, 1)]⟩,
  ⟨545599, 6, [(2, 1), (3, 2), (17, 1), (1783, 1)]⟩,
  ⟨556741, 2, [(2, 2), (3, 3), (5, 1), (1031, 1)]⟩,
  ⟨564449, 3, [(2, 5), (31, 1), (569, 1)]⟩,
  ⟨570329, 3, [(2, 3), (11, 1), (6481, 1)]⟩,
  ⟨598141, 6, [(2, 2), (3, 2), (5, 1), (3323, 1)]⟩,
  ⟨629401, 13, [(2, 3), (3, 1), (5, 2), (1049, 1)]⟩,
  ⟨689981, 2, [(2, 2), (5, 1), (34499, 1)]⟩,
  ⟨701219, 2, [(2, 1), (7, 1), (50087, 1)]⟩,
  ⟨706309, 2, [(2, 2), (3, 1), (71, 1), (829, 1)]⟩,
  ⟨706313, 3, [(2, 3), (88289, 1)]⟩,
  ⟨715357, 2, [(2, 2), (3, 2), (31, 1), (641, 1)]⟩,
  ⟨715361, 3, [(2, 5), (5, 1), (17, 1), (263, 1)]⟩,
  ⟨720607, 3, [(2, 1), (3, 1), (83, 1), (1447, 1)]⟩,
  ⟨720611, 2, [(2, 1), (5, 1), (11, 1), (6551, 1)]⟩,
  ⟨764233, 10, [(2, 3), (3, 1), (7, 1), (4549, 1)]⟩,
  ⟨795467, 2, [(2, 1), (7, 2), (8117, 1)]⟩,
  ⟨811627, 2, [(2, 1), (3, 1), (135271, 1)]⟩,
  ⟨838247, 5, [(2, 1), (283, 1), (1481, 1)]⟩,
  ⟨838249, 7, [(2, 3), (3, 1), (53, 1), (659, 1)]⟩,
  ⟨839801, 3, [(2, 3), (5, 2), (13, 1), (17, 1), (19, 1)]⟩,
  ⟨842047, 3, [(2, 1), (3, 1), (37, 1), (3793, 1)]⟩,
  ⟨864551, 7, [(2, 1), (5, 2), (17291, 1)]⟩
]
private def seen18 : List ℕ := addKnown seen17 batch18
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem decoded18 : ∀ p ∈ seen18, p.Prime :=
  checkChain_sound batch18 (seen := seen17) decoded17 (by decide +kernel)

private def batch19 : List LucasRow := [
  ⟨867253, 2, [(2, 2), (3, 1), (72271, 1)]⟩,
  ⟨867257, 3, [(2, 3), (13, 1), (31, 1), (269, 1)]⟩,
  ⟨895051, 3, [(2, 1), (3, 4), (5, 2), (13, 1), (17, 1)]⟩,
  ⟨895579, 2, [(2, 1), (3, 1), (29, 1), (5147, 1)]⟩,
  ⟨901447, 3, [(2, 1), (3, 1), (7, 1), (13, 2), (127, 1)]⟩,
  ⟨901451, 2, [(2, 1), (5, 2), (11, 2), (149, 1)]⟩,
  ⟨951469, 6, [(2, 2), (3, 1), (7, 1), (47, 1), (241, 1)]⟩,
  ⟨1004873, 3, [(2, 3), (11, 1), (19, 1), (601, 1)]⟩,
  ⟨1020079, 6, [(2, 1), (3, 2), (56671, 1)]⟩,
  ⟨1024321, 19, [(2, 6), (3, 1), (5, 1), (11, 1), (97, 1)]⟩,
  ⟨1054607, 7, [(2, 1), (7, 1), (75329, 1)]⟩,
  ⟨1074977, 3, [(2, 5), (7, 1), (4799, 1)]⟩,
  ⟨1089941, 2, [(2, 2), (5, 1), (54497, 1)]⟩,
  ⟨1090967, 5, [(2, 1), (545483, 1)]⟩,
  ⟨1148261, 3, [(2, 2), (5, 1), (57413, 1)]⟩,
  ⟨1276867, 3, [(2, 1), (3, 2), (70937, 1)]⟩,
  ⟨1276871, 7, [(2, 1), (5, 1), (7, 1), (17, 1), (29, 1), (37, 1)]⟩,
  ⟨1294369, 7, [(2, 5), (3, 1), (97, 1), (139, 1)]⟩,
  ⟨1302491, 2, [(2, 1), (5, 1), (7, 1), (23, 1), (809, 1)]⟩,
  ⟨1302493, 2, [(2, 2), (3, 1), (108541, 1)]⟩,
  ⟨1307441, 3, [(2, 4), (5, 1), (59, 1), (277, 1)]⟩,
  ⟨1349531, 6, [(2, 1), (5, 1), (7, 1), (13, 1), (1483, 1)]⟩,
  ⟨1349533, 6, [(2, 2), (3, 2), (19, 1), (1973, 1)]⟩,
  ⟨1506823, 5, [(2, 1), (3, 1), (23, 1), (61, 1), (179, 1)]⟩
]
private def seen19 : List ℕ := addKnown seen18 batch19
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem decoded19 : ∀ p ∈ seen19, p.Prime :=
  checkChain_sound batch19 (seen := seen18) decoded18 (by decide +kernel)

private def batch20 : List LucasRow := [
  ⟨1561919, 7, [(2, 1), (37, 1), (21107, 1)]⟩,
  ⟨1581131, 2, [(2, 1), (5, 1), (158113, 1)]⟩,
  ⟨1671907, 2, [(2, 1), (3, 1), (278651, 1)]⟩,
  ⟨1729103, 5, [(2, 1), (864551, 1)]⟩,
  ⟨1788529, 17, [(2, 4), (3, 1), (7, 1), (5323, 1)]⟩,
  ⟨1842187, 3, [(2, 1), (3, 1), (307031, 1)]⟩,
  ⟨1899589, 2, [(2, 2), (3, 1), (311, 1), (509, 1)]⟩,
  ⟨1965091, 2, [(2, 1), (3, 1), (5, 1), (31, 1), (2113, 1)]⟩,
  ⟨2003257, 5, [(2, 3), (3, 2), (27823, 1)]⟩,
  ⟨2122921, 7, [(2, 3), (3, 2), (5, 1), (5897, 1)]⟩,
  ⟨2145289, 7, [(2, 3), (3, 1), (89387, 1)]⟩,
  ⟨2229889, 11, [(2, 7), (3, 1), (5807, 1)]⟩,
  ⟨2229893, 2, [(2, 2), (7, 2), (31, 1), (367, 1)]⟩,
  ⟨2301709, 2, [(2, 2), (3, 1), (59, 1), (3251, 1)]⟩,
  ⟨2370937, 5, [(2, 3), (3, 1), (223, 1), (443, 1)]⟩,
  ⟨2370941, 3, [(2, 2), (5, 1), (11, 1), (13, 1), (829, 1)]⟩,
  ⟨2376817, 10, [(2, 4), (3, 1), (13, 2), (293, 1)]⟩,
  ⟨2614883, 2, [(2, 1), (1307441, 1)]⟩,
  ⟨2779303, 3, [(2, 1), (3, 1), (29, 1), (15973, 1)]⟩,
  ⟨2844833, 3, [(2, 5), (19, 1), (4679, 1)]⟩,
  ⟨2942909, 2, [(2, 2), (67, 1), (79, 1), (139, 1)]⟩,
  ⟨3036269, 2, [(2, 2), (17, 1), (44651, 1)]⟩,
  ⟨3265153, 7, [(2, 7), (3, 1), (11, 1), (773, 1)]⟩,
  ⟨3458207, 5, [(2, 1), (1729103, 1)]⟩
]
private def seen20 : List ℕ := addKnown seen19 batch20
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem decoded20 : ∀ p ∈ seen20, p.Prime :=
  checkChain_sound batch20 (seen := seen19) decoded19 (by decide +kernel)

private def batch21 : List LucasRow := [
  ⟨3463609, 11, [(2, 3), (3, 1), (277, 1), (521, 1)]⟩,
  ⟨3616969, 13, [(2, 3), (3, 1), (150707, 1)]⟩,
  ⟨3678797, 2, [(2, 2), (11, 1), (83609, 1)]⟩,
  ⟨3801661, 2, [(2, 2), (3, 1), (5, 1), (63361, 1)]⟩,
  ⟨3934471, 3, [(2, 1), (3, 1), (5, 1), (131149, 1)]⟩,
  ⟨4127647, 5, [(2, 1), (3, 1), (37, 1), (18593, 1)]⟩,
  ⟨4253153, 3, [(2, 5), (132911, 1)]⟩,
  ⟨4598563, 3, [(2, 1), (3, 1), (73, 1), (10499, 1)]⟩,
  ⟨4665119, 7, [(2, 1), (97, 1), (139, 1), (173, 1)]⟩,
  ⟨4853803, 2, [(2, 1), (3, 1), (113, 1), (7159, 1)]⟩,
  ⟨4899079, 6, [(2, 1), (3, 2), (272171, 1)]⟩,
  ⟨4932247, 3, [(2, 1), (3, 1), (11, 1), (74731, 1)]⟩,
  ⟨5038807, 3, [(2, 1), (3, 1), (839801, 1)]⟩,
  ⟨5038811, 2, [(2, 1), (5, 1), (7, 1), (71983, 1)]⟩,
  ⟨5052283, 2, [(2, 1), (3, 1), (842047, 1)]⟩,
  ⟨5177477, 2, [(2, 2), (1294369, 1)]⟩,
  ⟨5981411, 2, [(2, 1), (5, 1), (598141, 1)]⟩,
  ⟨6098051, 6, [(2, 1), (5, 2), (7, 2), (19, 1), (131, 1)]⟩,
  ⟨6222967, 5, [(2, 1), (3, 1), (59, 1), (17579, 1)]⟩,
  ⟨6223627, 2, [(2, 1), (3, 2), (345757, 1)]⟩,
  ⟨6511537, 5, [(2, 4), (3, 3), (15073, 1)]⟩,
  ⟨6511541, 2, [(2, 2), (5, 1), (7, 1), (46511, 1)]⟩,
  ⟨6743353, 15, [(2, 3), (3, 1), (7, 1), (11, 1), (41, 1), (89, 1)]⟩,
  ⟨6976637, 2, [(2, 2), (23, 1), (75833, 1)]⟩
]
private def seen21 : List ℕ := addKnown seen20 batch21
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem decoded21 : ∀ p ∈ seen21, p.Prime :=
  checkChain_sound batch21 (seen := seen20) decoded20 (by decide +kernel)

private def batch22 : List LucasRow := [
  ⟨7009399, 3, [(2, 1), (3, 2), (11, 1), (35401, 1)]⟩,
  ⟨7391429, 2, [(2, 2), (11, 1), (167987, 1)]⟩,
  ⟨8197327, 3, [(2, 1), (3, 2), (455407, 1)]⟩,
  ⟨8197331, 2, [(2, 1), (5, 1), (31, 2), (853, 1)]⟩,
  ⟨8719939, 10, [(2, 1), (3, 2), (37, 1), (13093, 1)]⟩,
  ⟨8938093, 2, [(2, 2), (3, 1), (89, 1), (8369, 1)]⟩,
  ⟨8950511, 13, [(2, 1), (5, 1), (895051, 1)]⟩,
  ⟨9089021, 2, [(2, 2), (5, 1), (454451, 1)]⟩,
  ⟨9330239, 7, [(2, 1), (4665119, 1)]⟩,
  ⟨9465317, 2, [(2, 2), (7, 1), (101, 1), (3347, 1)]⟩,
  ⟨11027459, 2, [(2, 1), (13, 1), (17, 1), (61, 1), (409, 1)]⟩,
  ⟨11117123, 2, [(2, 1), (569, 1), (9769, 1)]⟩,
  ⟨11117213, 2, [(2, 2), (2779303, 1)]⟩,
  ⟨11841371, 2, [(2, 1), (5, 1), (19, 1), (62323, 1)]⟩,
  ⟨11962823, 5, [(2, 1), (5981411, 1)]⟩,
  ⟨12271717, 2, [(2, 2), (3, 3), (37, 2), (83, 1)]⟩,
  ⟨12707353, 5, [(2, 3), (3, 2), (7, 1), (19, 1), (1327, 1)]⟩,
  ⟨13009127, 5, [(2, 1), (13, 1), (37, 1), (13523, 1)]⟩,
  ⟨13128971, 2, [(2, 1), (5, 1), (173, 1), (7589, 1)]⟩,
  ⟨13195873, 7, [(2, 5), (3, 5), (1697, 1)]⟩,
  ⟨13195877, 2, [(2, 2), (17, 1), (194057, 1)]⟩,
  ⟨14578393, 5, [(2, 3), (3, 1), (53, 1), (73, 1), (157, 1)]⟩,
  ⟨16760789, 2, [(2, 2), (11, 1), (167, 1), (2281, 1)]⟩,
  ⟨19637407, 3, [(2, 1), (3, 2), (1090967, 1)]⟩
]
private def seen22 : List ℕ := addKnown seen21 batch22
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem decoded22 : ∀ p ∈ seen22, p.Prime :=
  checkChain_sound batch22 (seen := seen21) decoded21 (by decide +kernel)

private def batch23 : List LucasRow := [
  ⟨19637411, 2, [(2, 1), (5, 1), (13, 1), (151057, 1)]⟩,
  ⟨21040039, 3, [(2, 1), (3, 2), (151, 1), (7741, 1)]⟩,
  ⟨22601987, 2, [(2, 1), (11, 1), (137, 1), (7499, 1)]⟩,
  ⟨22601989, 6, [(2, 2), (3, 2), (41, 1), (15313, 1)]⟩,
  ⟨23606827, 5, [(2, 1), (3, 1), (3934471, 1)]⟩,
  ⟨23655971, 2, [(2, 1), (5, 1), (13, 1), (283, 1), (643, 1)]⟩,
  ⟨24290153, 3, [(2, 3), (3036269, 1)]⟩,
  ⟨25644067, 5, [(2, 1), (3, 1), (7, 1), (157, 1), (3889, 1)]⟩,
  ⟨26662591, 6, [(2, 1), (3, 2), (5, 1), (296251, 1)]⟩,
  ⟨28711211, 2, [(2, 1), (5, 1), (11, 1), (261011, 1)]⟩,
  ⟨29501183, 5, [(2, 1), (43, 1), (343037, 1)]⟩,
  ⟨29573567, 5, [(2, 1), (11, 1), (31, 1), (103, 1), (421, 1)]⟩,
  ⟨32563079, 23, [(2, 1), (23, 1), (457, 1), (1549, 1)]⟩,
  ⟨34255079, 11, [(2, 1), (11, 1), (13, 1), (119773, 1)]⟩,
  ⟨34690163, 6, [(2, 1), (13, 1), (19, 1), (70223, 1)]⟩,
  ⟨36111473, 3, [(2, 4), (23, 1), (98129, 1)]⟩,
  ⟨36272801, 6, [(2, 5), (5, 2), (45341, 1)]⟩,
  ⟨37316641, 13, [(2, 5), (3, 1), (5, 1), (77743, 1)]⟩,
  ⟨39634613, 2, [(2, 2), (23, 1), (430811, 1)]⟩,
  ⟨50945743, 3, [(2, 1), (3, 2), (463, 1), (6113, 1)]⟩,
  ⟨50945747, 2, [(2, 1), (3119, 1), (8167, 1)]⟩,
  ⟨53628413, 2, [(2, 2), (19, 1), (467, 1), (1511, 1)]⟩,
  ⟨53628559, 3, [(2, 1), (3, 1), (8938093, 1)]⟩,
  ⟨68311091, 2, [(2, 1), (5, 1), (43, 1), (158863, 1)]⟩
]
private def seen23 : List ℕ := addKnown seen22 batch23
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem decoded23 : ∀ p ∈ seen23, p.Prime :=
  checkChain_sound batch23 (seen := seen22) decoded22 (by decide +kernel)

private def batch24 : List LucasRow := [
  ⟨78647923, 2, [(2, 1), (3, 5), (41, 1), (3947, 1)]⟩,
  ⟨78915953, 3, [(2, 4), (4932247, 1)]⟩,
  ⟨78915959, 11, [(2, 1), (11, 2), (326099, 1)]⟩,
  ⟨83064101, 2, [(2, 2), (5, 2), (7, 1), (107, 1), (1109, 1)]⟩,
  ⟨83848201, 7, [(2, 3), (3, 1), (5, 2), (139747, 1)]⟩,
  ⟨83848207, 3, [(2, 1), (3, 1), (13, 1), (1074977, 1)]⟩,
  ⟨86965721, 7, [(2, 3), (5, 1), (499, 1), (4357, 1)]⟩,
  ⟨87925451, 10, [(2, 1), (5, 2), (1181, 1), (1489, 1)]⟩,
  ⟨89438081, 3, [(2, 7), (5, 1), (139747, 1)]⟩,
  ⟨89438087, 5, [(2, 1), (47, 1), (951469, 1)]⟩,
  ⟨94173089, 3, [(2, 5), (2942909, 1)]⟩,
  ⟨97208539, 2, [(2, 1), (3, 1), (7, 1), (139, 1), (16651, 1)]⟩,
  ⟨101039963, 2, [(2, 1), (223, 1), (226547, 1)]⟩,
  ⟨101168387, 2, [(2, 1), (11, 1), (4598563, 1)]⟩,
  ⟨101469001, 19, [(2, 3), (3, 1), (5, 3), (149, 1), (227, 1)]⟩,
  ⟨102018643, 2, [(2, 1), (3, 1), (11, 1), (193, 1), (8009, 1)]⟩,
  ⟨107893649, 3, [(2, 4), (6743353, 1)]⟩,
  ⟨114127991, 23, [(2, 1), (5, 1), (1009, 1), (11311, 1)]⟩,
  ⟨116273021, 3, [(2, 2), (5, 1), (151, 1), (38501, 1)]⟩,
  ⟨134086313, 3, [(2, 3), (16760789, 1)]⟩,
  ⟨165029303, 5, [(2, 1), (17, 1), (4853803, 1)]⟩,
  ⟨165029309, 2, [(2, 2), (67, 1), (229, 1), (2689, 1)]⟩,
  ⟨166128203, 2, [(2, 1), (83064101, 1)]⟩,
  ⟨170139581, 2, [(2, 2), (5, 1), (13, 1), (113, 1), (5791, 1)]⟩
]
private def seen24 : List ℕ := addKnown seen23 batch24
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem decoded24 : ∀ p ∈ seen24, p.Prime :=
  checkChain_sound batch24 (seen := seen23) decoded23 (by decide +kernel)

private def batch25 : List LucasRow := [
  ⟨174243077, 2, [(2, 2), (7, 1), (6222967, 1)]⟩,
  ⟨175850897, 3, [(2, 4), (13, 1), (29, 1), (29153, 1)]⟩,
  ⟨175850903, 5, [(2, 1), (87925451, 1)]⟩,
  ⟨191151601, 17, [(2, 4), (3, 1), (5, 2), (159293, 1)]⟩,
  ⟨197661439, 6, [(2, 1), (3, 3), (13, 1), (271, 1), (1039, 1)]⟩,
  ⟨205971329, 3, [(2, 7), (79, 1), (20369, 1)]⟩,
  ⟨215172677, 2, [(2, 2), (5443, 1), (9883, 1)]⟩,
  ⟨216668839, 3, [(2, 1), (3, 1), (36111473, 1)]⟩,
  ⟨220549181, 2, [(2, 2), (5, 1), (11027459, 1)]⟩,
  ⟨242349281, 3, [(2, 5), (5, 1), (17, 1), (139, 1), (641, 1)]⟩,
  ⟨242349287, 5, [(2, 1), (227, 1), (533809, 1)]⟩,
  ⟨245543989, 10, [(2, 2), (3, 1), (17, 1), (37, 1), (32531, 1)]⟩,
  ⟨254369231, 7, [(2, 1), (5, 1), (73, 1), (348451, 1)]⟩,
  ⟨256440671, 7, [(2, 1), (5, 1), (25644067, 1)]⟩,
  ⟨259639949, 2, [(2, 2), (1117, 1), (58111, 1)]⟩,
  ⟨265112203, 2, [(2, 1), (3, 1), (73, 1), (191, 1), (3169, 1)]⟩,
  ⟨265112207, 5, [(2, 1), (19, 1), (6976637, 1)]⟩,
  ⟨286946207, 5, [(2, 1), (23, 1), (109, 1), (151, 1), (379, 1)]⟩,
  ⟨314192309, 2, [(2, 2), (37, 1), (2122921, 1)]⟩,
  ⟨384412837, 2, [(2, 2), (3, 1), (269, 1), (119087, 1)]⟩,
  ⟨389693131, 2, [(2, 1), (3, 1), (5, 1), (2161, 1), (6011, 1)]⟩,
  ⟨402471397, 6, [(2, 2), (3, 3), (17, 1), (29, 1), (7559, 1)]⟩,
  ⟨409866547, 3, [(2, 1), (3, 1), (68311091, 1)]⟩,
  ⟨436273009, 11, [(2, 4), (3, 1), (9089021, 1)]⟩
]
private def seen25 : List ℕ := addKnown seen24 batch25
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem decoded25 : ∀ p ∈ seen25, p.Prime :=
  checkChain_sound batch25 (seen := seen24) decoded24 (by decide +kernel)

private def batch26 : List LucasRow := [
  ⟨451842023, 5, [(2, 1), (43, 1), (1583, 1), (3319, 1)]⟩,
  ⟨473119421, 3, [(2, 2), (5, 1), (23655971, 1)]⟩,
  ⟨474480169, 13, [(2, 3), (3, 1), (53, 1), (373019, 1)]⟩,
  ⟨607010323, 2, [(2, 1), (3, 1), (101168387, 1)]⟩,
  ⟨643226503, 3, [(2, 1), (3, 1), (31, 1), (3458207, 1)]⟩,
  ⟨680053571, 6, [(2, 1), (5, 1), (7, 1), (829, 1), (11719, 1)]⟩,
  ⟨687945457, 15, [(2, 4), (3, 2), (11, 1), (23, 2), (821, 1)]⟩,
  ⟨687945463, 5, [(2, 1), (3, 1), (353, 1), (324809, 1)]⟩,
  ⟨697638127, 3, [(2, 1), (3, 1), (116273021, 1)]⟩,
  ⟨734068031, 7, [(2, 1), (5, 1), (2389, 1), (30727, 1)]⟩,
  ⟨757390321, 11, [(2, 4), (3, 2), (5, 1), (607, 1), (1733, 1)]⟩,
  ⟨1068766733, 2, [(2, 2), (11, 1), (24290153, 1)]⟩,
  ⟨1205870863, 3, [(2, 1), (3, 1), (7, 1), (28711211, 1)]⟩,
  ⟨1210283911, 3, [(2, 1), (3, 3), (5, 1), (11, 1), (407503, 1)]⟩,
  ⟨1250424803, 2, [(2, 1), (11, 1), (503, 1), (112997, 1)]⟩,
  ⟨1324366921, 7, [(2, 3), (3, 2), (5, 1), (3678797, 1)]⟩,
  ⟨1417900259, 2, [(2, 1), (31, 1), (937, 1), (24407, 1)]⟩,
  ⟨1452816793, 10, [(2, 3), (3, 2), (7, 1), (593, 1), (4861, 1)]⟩,
  ⟨1452816797, 2, [(2, 2), (41, 1), (2213, 1), (4003, 1)]⟩,
  ⟨1453168141, 2, [(2, 2), (3, 1), (5, 1), (2837, 1), (8537, 1)]⟩,
  ⟨1524885007, 7, [(2, 1), (3, 1), (17, 1), (43, 1), (347671, 1)]⟩,
  ⟨1530557381, 2, [(2, 2), (5, 1), (11, 1), (67, 1), (103837, 1)]⟩,
  ⟨1530557387, 2, [(2, 1), (89, 1), (631, 1), (13627, 1)]⟩,
  ⟨1531117493, 2, [(2, 2), (12823, 1), (29851, 1)]⟩
]
private def seen26 : List ℕ := addKnown seen25 batch26
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem decoded26 : ∀ p ∈ seen26, p.Prime :=
  checkChain_sound batch26 (seen := seen25) decoded25 (by decide +kernel)

private def batch27 : List LucasRow := [
  ⟨1628670391, 6, [(2, 1), (3, 1), (5, 1), (53, 1), (1024321, 1)]⟩,
  ⟨1636590443, 2, [(2, 1), (17, 1), (331, 1), (145423, 1)]⟩,
  ⟨1815505577, 3, [(2, 3), (31, 1), (2663, 1), (2749, 1)]⟩,
  ⟨2137533467, 2, [(2, 1), (1068766733, 1)]⟩,
  ⟨2137533473, 3, [(2, 5), (5807, 1), (11503, 1)]⟩,
  ⟨2448447427, 2, [(2, 1), (3, 4), (19, 1), (795467, 1)]⟩,
  ⟨2448447433, 5, [(2, 3), (3, 1), (102018643, 1)]⟩,
  ⟨2636914307, 2, [(2, 1), (13, 1), (4591, 1), (22091, 1)]⟩,
  ⟨2650957123, 3, [(2, 1), (3, 1), (11, 1), (2113, 1), (19009, 1)]⟩,
  ⟨2650957129, 11, [(2, 3), (3, 2), (229, 1), (160781, 1)]⟩,
  ⟨2739754097, 3, [(2, 4), (19, 1), (37, 1), (243577, 1)]⟩,
  ⟨2770449349, 2, [(2, 2), (3, 1), (443, 1), (521153, 1)]⟩,
  ⟨3273180887, 5, [(2, 1), (1636590443, 1)]⟩,
  ⟨3994479683, 2, [(2, 1), (137, 1), (14578393, 1)]⟩,
  ⟨4024713659, 2, [(2, 1), (7, 1), (83, 1), (3463609, 1)]⟩,
  ⟨4024713661, 2, [(2, 2), (3, 1), (5, 1), (11, 1), (6098051, 1)]⟩,
  ⟨4024713971, 2, [(2, 1), (5, 1), (402471397, 1)]⟩,
  ⟨4737419173, 2, [(2, 2), (3, 2), (17, 1), (37, 1), (209213, 1)]⟩,
  ⟨4830818717, 2, [(2, 2), (37, 1), (79, 1), (263, 1), (1571, 1)]⟩,
  ⟨4970121917, 2, [(2, 2), (19, 1), (7001, 1), (9341, 1)]⟩,
  ⟨5165031727, 3, [(2, 1), (3, 2), (286946207, 1)]⟩,
  ⟨5165031733, 2, [(2, 2), (3, 1), (7, 1), (17, 1), (3616969, 1)]⟩,
  ⟨5658556957, 6, [(2, 2), (3, 1), (13, 1), (36272801, 1)]⟩,
  ⟨5658556961, 3, [(2, 5), (5, 1), (7, 1), (5052283, 1)]⟩
]
private def seen27 : List ℕ := addKnown seen26 batch27
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem decoded27 : ∀ p ∈ seen27, p.Prime :=
  checkChain_sound batch27 (seen := seen26) decoded26 (by decide +kernel)

private def batch28 : List LucasRow := [
  ⟨5706399547, 2, [(2, 1), (3, 2), (5197, 1), (61001, 1)]⟩,
  ⟨5706399551, 13, [(2, 1), (5, 2), (114127991, 1)]⟩,
  ⟨7434845491, 2, [(2, 1), (3, 1), (5, 1), (37, 1), (1697, 1), (3947, 1)]⟩,
  ⟨7641338611, 2, [(2, 1), (3, 1), (5, 1), (67, 1), (3801661, 1)]⟩,
  ⟨8540643043, 2, [(2, 1), (3, 2), (474480169, 1)]⟩,
  ⟨9602438471, 13, [(2, 1), (5, 1), (18911, 1), (50777, 1)]⟩,
  ⟨10494691351, 6, [(2, 1), (3, 1), (5, 2), (11, 1), (13, 1), (489263, 1)]⟩,
  ⟨10726905041, 3, [(2, 4), (5, 1), (134086313, 1)]⟩,
  ⟨13068860927, 5, [(2, 1), (11, 1), (89, 1), (883, 1), (7559, 1)]⟩,
  ⟨13086861181, 2, [(2, 2), (3, 1), (5, 1), (911, 1), (239423, 1)]⟩,
  ⟨13227513301, 2, [(2, 2), (3, 3), (5, 2), (4899079, 1)]⟩,
  ⟨13614150449, 3, [(2, 4), (433, 1), (1965091, 1)]⟩,
  ⟨15727937161, 7, [(2, 3), (3, 1), (5, 1), (13, 1), (613, 1), (16447, 1)]⟩,
  ⟨17682990503, 5, [(2, 1), (23, 1), (384412837, 1)]⟩,
  ⟨23064761663, 5, [(2, 1), (17, 1), (109, 1), (6223627, 1)]⟩,
  ⟨24975545737, 5, [(2, 3), (3, 1), (53, 1), (61, 1), (409, 1), (787, 1)]⟩,
  ⟨26626246043, 2, [(2, 1), (11, 1), (1210283911, 1)]⟩,
  ⟨27228300893, 2, [(2, 2), (13, 1), (19, 1), (223, 1), (123583, 1)]⟩,
  ⟨27228300899, 2, [(2, 1), (13614150449, 1)]⟩,
  ⟨28496760653, 2, [(2, 2), (19, 1), (43, 1), (8719939, 1)]⟩,
  ⟨28496760659, 2, [(2, 1), (89, 1), (1607, 1), (99623, 1)]⟩,
  ⟨30745328213, 2, [(2, 2), (107, 1), (157, 1), (457547, 1)]⟩,
  ⟨32679100387, 2, [(2, 1), (3, 2), (1815505577, 1)]⟩,
  ⟨35768146903, 3, [(2, 1), (3, 1), (59, 1), (101039963, 1)]⟩
]
private def seen28 : List ℕ := addKnown seen27 batch28
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem decoded28 : ∀ p ∈ seen28, p.Prime :=
  checkChain_sound batch28 (seen := seen27) decoded27 (by decide +kernel)

private def batch29 : List LucasRow := [
  ⟨38646549731, 2, [(2, 1), (5, 1), (131, 1), (29501183, 1)]⟩,
  ⟨38646549737, 3, [(2, 3), (4830818717, 1)]⟩,
  ⟨38694778117, 6, [(2, 2), (3, 1), (41, 1), (78647923, 1)]⟩,
  ⟨42652618343, 5, [(2, 1), (1801, 1), (11841371, 1)]⟩,
  ⟨45194003773, 2, [(2, 2), (3, 1), (179, 1), (21040039, 1)]⟩,
  ⟨45194003779, 2, [(2, 1), (3, 1), (7, 1), (11, 1), (23, 1), (4253153, 1)]⟩,
  ⟨53252492081, 3, [(2, 4), (5, 1), (421, 1), (1581131, 1)]⟩,
  ⟨53252492087, 5, [(2, 1), (26626246043, 1)]⟩,
  ⟨55336424603, 2, [(2, 1), (71, 1), (389693131, 1)]⟩,
  ⟨62564928529, 7, [(2, 4), (3, 1), (2389, 1), (545599, 1)]⟩,
  ⟨62564928533, 2, [(2, 2), (23, 1), (680053571, 1)]⟩,
  ⟨63444776887, 5, [(2, 1), (3, 2), (31, 1), (53, 1), (2145289, 1)]⟩,
  ⟨63444776891, 2, [(2, 1), (5, 1), (11, 1), (47, 1), (12271717, 1)]⟩,
  ⟨75289998733, 5, [(2, 2), (3, 1), (13, 1), (101, 1), (431, 1), (11087, 1)]⟩,
  ⟨75289998743, 5, [(2, 1), (7, 1), (53, 1), (101469001, 1)]⟩,
  ⟨76819507763, 2, [(2, 1), (151, 1), (254369231, 1)]⟩,
  ⟨76819507769, 3, [(2, 3), (9602438471, 1)]⟩,
  ⟨85760081689, 11, [(2, 3), (3, 1), (31, 1), (113, 1), (1020079, 1)]⟩,
  ⟨87241771051, 2, [(2, 1), (3, 1), (5, 2), (7, 1), (241, 1), (307, 1), (1123, 1)]⟩,
  ⟨100474118663, 5, [(2, 1), (31, 1), (313, 1), (5177477, 1)]⟩,
  ⟨100474118669, 2, [(2, 2), (7, 1), (11, 1), (163, 1), (181, 1), (11057, 1)]⟩,
  ⟨104223221807, 5, [(2, 1), (11, 1), (4737419173, 1)]⟩,
  ⟨122347647761, 6, [(2, 4), (5, 1), (13, 1), (683, 1), (172243, 1)]⟩,
  ⟨129300694603, 13, [(2, 1), (3, 1), (83, 1), (259639949, 1)]⟩
]
private def seen29 : List ℕ := addKnown seen28 batch29
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem decoded29 : ∀ p ∈ seen29, p.Prime :=
  checkChain_sound batch29 (seen := seen28) decoded28 (by decide +kernel)

private def batch30 : List LucasRow := [
  ⟨130716401549, 2, [(2, 2), (32679100387, 1)]⟩,
  ⟨131933262691, 2, [(2, 1), (3, 2), (5, 1), (89, 1), (461, 1), (35729, 1)]⟩,
  ⟨131933262697, 5, [(2, 3), (3, 1), (41, 1), (3259, 1), (41141, 1)]⟩,
  ⟨134664608797, 2, [(2, 2), (3, 1), (761, 1), (859, 1), (17167, 1)]⟩,
  ⟨136240572529, 11, [(2, 4), (3, 2), (6421, 1), (147347, 1)]⟩,
  ⟨167915061607, 3, [(2, 1), (3, 1), (619, 1), (4799, 1), (9421, 1)]⟩,
  ⟨167915061617, 3, [(2, 4), (10494691351, 1)]⟩,
  ⟨170850381761, 3, [(2, 6), (5, 1), (1597, 1), (334319, 1)]⟩,
  ⟨180265084403, 2, [(2, 1), (13, 1), (3461, 1), (2003257, 1)]⟩,
  ⟨306936229091, 6, [(2, 1), (5, 1), (41, 1), (139, 1), (313, 1), (17207, 1)]⟩,
  ⟨306936229099, 2, [(2, 1), (3, 1), (63029, 1), (811627, 1)]⟩,
  ⟨343040326757, 2, [(2, 2), (85760081689, 1)]⟩,
  ⟨402872474743, 5, [(2, 1), (3, 1), (23, 1), (31, 1), (94173089, 1)]⟩,
  ⟨467204651783, 5, [(2, 1), (11, 1), (47, 1), (451842023, 1)]⟩,
  ⟨559227155621, 10, [(2, 2), (5, 1), (7, 1), (3994479683, 1)]⟩,
  ⟨559227155623, 3, [(2, 1), (3, 1), (197, 1), (473119421, 1)]⟩,
  ⟨563343056971, 3, [(2, 1), (3, 1), (5, 1), (23, 1), (3217, 1), (253789, 1)]⟩,
  ⟨565855696097, 3, [(2, 5), (17682990503, 1)]⟩,
  ⟨582512540887, 3, [(2, 1), (3, 2), (103, 1), (314192309, 1)]⟩,
  ⟨582512540891, 2, [(2, 1), (5, 1), (7, 1), (14947, 1), (556741, 1)]⟩,
  ⟨592708980683, 6, [(2, 1), (7, 1), (13, 1), (41, 1), (1307, 1), (60773, 1)]⟩,
  ⟨731050540393, 7, [(2, 3), (3, 1), (23, 1), (1324366921, 1)]⟩,
  ⟨731050540397, 2, [(2, 2), (11, 1), (29, 1), (23549, 1), (24329, 1)]⟩,
  ⟨732327988723, 3, [(2, 1), (3, 1), (11, 1), (1583, 1), (7009399, 1)]⟩
]
private def seen30 : List ℕ := addKnown seen29 batch30
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem decoded30 : ∀ p ∈ seen30, p.Prime :=
  checkChain_sound batch30 (seen := seen29) decoded29 (by decide +kernel)

private def batch31 : List LucasRow := [
  ⟨737887877113, 5, [(2, 3), (3, 1), (30745328213, 1)]⟩,
  ⟨737887877119, 3, [(2, 1), (3, 5), (7, 1), (199, 1), (1089941, 1)]⟩,
  ⟨1131501375971, 2, [(2, 1), (5, 1), (7, 1), (18049, 1), (895579, 1)]⟩,
  ⟨1328074190473, 10, [(2, 3), (3, 1), (55336424603, 1)]⟩,
  ⟨1328074190477, 2, [(2, 2), (11, 3), (19, 1), (13128971, 1)]⟩,
  ⟨1339347750707, 2, [(2, 1), (7, 1), (59, 1), (113, 1), (1063, 1), (13499, 1)]⟩,
  ⟨1502262169927, 3, [(2, 1), (3, 1), (7, 1), (35768146903, 1)]⟩,
  ⟨1558713242173, 2, [(2, 2), (3, 1), (23, 2), (245543989, 1)]⟩,
  ⟨1558713242179, 2, [(2, 1), (3, 2), (19, 1), (101, 1), (719, 1), (62761, 1)]⟩,
  ⟨1634886870341, 2, [(2, 2), (5, 1), (31, 1), (2636914307, 1)]⟩,
  ⟨1634886870349, 2, [(2, 2), (3, 1), (136240572529, 1)]⟩,
  ⟨1736143694797, 11, [(2, 2), (3, 1), (7, 1), (31, 1), (7211, 1), (92459, 1)]⟩,
  ⟨1736143694801, 6, [(2, 4), (5, 2), (57457, 1), (75541, 1)]⟩,
  ⟨2164206785267, 2, [(2, 1), (47, 1), (107, 1), (215172677, 1)]⟩,
  ⟨2205492372371, 6, [(2, 1), (5, 1), (7, 1), (41227, 1), (764233, 1)]⟩,
  ⟨3108794067653, 3, [(2, 2), (7, 1), (13, 1), (8540643043, 1)]⟩,
  ⟨3149768601451, 10, [(2, 1), (3, 3), (5, 2), (9859, 1), (236653, 1)]⟩,
  ⟨3380058341827, 2, [(2, 1), (3, 1), (563343056971, 1)]⟩,
  ⟨4123793430011, 2, [(2, 1), (5, 1), (97, 1), (2377, 1), (1788529, 1)]⟩,
  ⟨4260199366933, 2, [(2, 2), (3, 1), (514531, 1), (689981, 1)]⟩,
  ⟨4338624362729, 3, [(2, 3), (41, 1), (13227513301, 1)]⟩,
  ⟨4442109925787, 2, [(2, 1), (13, 1), (170850381761, 1)]⟩,
  ⟨4442109925789, 2, [(2, 2), (3, 3), (19, 1), (5381, 1), (402299, 1)]⟩,
  ⟨5444126312839, 3, [(2, 1), (3, 1), (5333, 1), (170139581, 1)]⟩
]
private def seen31 : List ℕ := addKnown seen30 batch31
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem decoded31 : ∀ p ∈ seen31, p.Prime :=
  checkChain_sound batch31 (seen := seen30) decoded30 (by decide +kernel)

private def batch32 : List LucasRow := [
  ⟨6517669396913, 3, [(2, 4), (1847, 1), (220549181, 1)]⟩,
  ⟨6517669396921, 13, [(2, 3), (3, 1), (5, 1), (11, 1), (71, 1), (811, 1), (85751, 1)]⟩,
  ⟨6626766309731, 2, [(2, 1), (5, 1), (7, 2), (631, 1), (3307, 1), (6481, 1)]⟩,
  ⟨7842984092941, 2, [(2, 2), (3, 1), (5, 1), (130716401549, 1)]⟩,
  ⟨7842984092953, 5, [(2, 3), (3, 1), (271, 1), (1205870863, 1)]⟩,
  ⟨8241930093211, 3, [(2, 1), (3, 1), (5, 1), (11, 1), (24975545737, 1)]⟩,
  ⟨9344093035661, 2, [(2, 2), (5, 1), (467204651783, 1)]⟩,
  ⟨10295961509129, 3, [(2, 3), (61, 1), (127, 1), (166128203, 1)]⟩,
  ⟨11082394066097, 3, [(2, 4), (53, 1), (13068860927, 1)]⟩,
  ⟨11380750836277, 2, [(2, 2), (3, 1), (629401, 1), (1506823, 1)]⟩,
  ⟨20591923018259, 2, [(2, 1), (10295961509129, 1)]⟩,
  ⟨21073797716711, 11, [(2, 1), (5, 1), (107, 1), (28087, 1), (701219, 1)]⟩,
  ⟨22099408495121, 3, [(2, 4), (5, 1), (11, 1), (59, 1), (1601, 1), (265861, 1)]⟩,
  ⟨24742760580067, 2, [(2, 1), (3, 1), (4123793430011, 1)]⟩,
  ⟨24742760580073, 5, [(2, 3), (3, 2), (211, 1), (1628670391, 1)]⟩,
  ⟨30659085382741, 2, [(2, 2), (3, 1), (5, 1), (214987, 1), (2376817, 1)]⟩,
  ⟨30659085382747, 2, [(2, 1), (3, 1), (6961, 1), (734068031, 1)]⟩,
  ⟨33785727371453, 3, [(2, 2), (7, 1), (23, 1), (37, 1), (1417900259, 1)]⟩,
  ⟨38745678640847, 5, [(2, 1), (61, 1), (42967, 1), (7391429, 1)]⟩,
  ⟨38745678640849, 7, [(2, 4), (3, 1), (3919, 1), (205971329, 1)]⟩,
  ⟨47500912144237, 2, [(2, 2), (3, 1), (599, 1), (1601, 1), (4127647, 1)]⟩,
  ⟨52727615188057, 5, [(2, 3), (3, 2), (732327988723, 1)]⟩,
  ⟨61303553524849, 7, [(2, 4), (3, 1), (293, 1), (487, 1), (8950511, 1)]⟩,
  ⟨70099348325843, 2, [(2, 1), (11, 1), (1163, 1), (2739754097, 1)]⟩
]
private def seen32 : List ℕ := addKnown seen31 batch32
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem decoded32 : ∀ p ∈ seen32, p.Prime :=
  checkChain_sound batch32 (seen := seen31) decoded31 (by decide +kernel)

private def batch33 : List LucasRow := [
  ⟨78042024192883, 3, [(2, 1), (3, 1), (827, 1), (15727937161, 1)]⟩,
  ⟨96949415904787, 2, [(2, 1), (3, 2), (19, 1), (1483, 1), (191151601, 1)]⟩,
  ⟨111113196467011, 7, [(2, 1), (3, 1), (5, 1), (41, 1), (59, 1), (1531117493, 1)]⟩,
  ⟨124191369611657, 3, [(2, 3), (457, 1), (77761, 1), (436841, 1)]⟩,
  ⟨124191369611669, 2, [(2, 2), (29, 1), (73, 1), (74287, 1), (197423, 1)]⟩,
  ⟨138965383979647, 3, [(2, 1), (3, 1), (7, 1), (433, 1), (7641338611, 1)]⟩,
  ⟨154312610975713, 10, [(2, 5), (3, 2), (7, 2), (17, 1), (643226503, 1)]⟩,
  ⟨188667600666893, 2, [(2, 2), (17, 1), (449, 1), (571, 1), (2657, 1), (4073, 1)]⟩,
  ⟨188667600666901, 6, [(2, 2), (3, 1), (5, 2), (227, 1), (2770449349, 1)]⟩,
  ⟨228785666543639, 7, [(2, 1), (193, 1), (592708980683, 1)]⟩,
  ⟨312168096771527, 5, [(2, 1), (563, 1), (21817, 1), (12707353, 1)]⟩,
  ⟨312168096771533, 2, [(2, 2), (78042024192883, 1)]⟩,
  ⟨407835172832953, 5, [(2, 3), (3, 1), (31, 1), (107, 1), (20113, 1), (254713, 1)]⟩,
  ⟨409707030105973, 2, [(2, 2), (3, 2), (11380750836277, 1)]⟩,
  ⟨409707030105979, 7, [(2, 1), (3, 1), (11, 1), (1249, 1), (4970121917, 1)]⟩,
  ⟨632213931501329, 3, [(2, 4), (11, 1), (90631, 1), (39634613, 1)]⟩,
  ⟨632213931501331, 3, [(2, 1), (3, 1), (5, 1), (21073797716711, 1)]⟩,
  ⟨695906912290021, 2, [(2, 2), (3, 1), (5, 1), (12011, 1), (13697, 1), (70501, 1)]⟩,
  ⟨695906912290033, 13, [(2, 4), (3, 3), (31, 1), (138403, 1), (375457, 1)]⟩,
  ⟨855016418596259, 2, [(2, 1), (564449, 1), (757390321, 1)]⟩,
  ⟨855016418596267, 2, [(2, 1), (3, 2), (47500912144237, 1)]⟩,
  ⟨2053649128146053, 2, [(2, 2), (163, 1), (3149768601451, 1)]⟩,
  ⟨2759317684446707, 2, [(2, 1), (67, 1), (20591923018259, 1)]⟩,
  ⟨8057306943001717, 2, [(2, 2), (3, 1), (79, 2), (2381, 1), (2677, 1), (16879, 1)]⟩
]
private def seen33 : List ℕ := addKnown seen32 batch33
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem decoded33 : ∀ p ∈ seen33, p.Prime :=
  checkChain_sound batch33 (seen := seen32) decoded32 (by decide +kernel)

private def batch34 : List LucasRow := [
  ⟨8057306943001721, 3, [(2, 3), (5, 1), (37, 1), (5444126312839, 1)]⟩,
  ⟨9438544090486829, 2, [(2, 2), (79, 1), (103, 1), (274973, 1), (1054607, 1)]⟩,
  ⟨12872930106821363, 2, [(2, 1), (32563079, 1), (197661439, 1)]⟩,
  ⟨12872930106821377, 5, [(2, 8), (3, 1), (137, 1), (122347647761, 1)]⟩,
  ⟨13206732046682519, 7, [(2, 1), (9465317, 1), (697638127, 1)]⟩,
  ⟨18730085806291931, 11, [(2, 1), (5, 1), (7, 1), (17, 1), (29, 1), (73, 1), (7434845491, 1)]⟩,
  ⟨18730085806291933, 5, [(2, 2), (3, 6), (173, 1), (1171, 1), (5419, 1), (5851, 1)]⟩,
  ⟨28269785077312447, 3, [(2, 1), (3, 3), (79, 1), (6626766309731, 1)]⟩,
  ⟨34535684997386863, 6, [(2, 1), (3, 1), (5087, 1), (1131501375971, 1)]⟩,
  ⟨59847994456942823, 5, [(2, 1), (13, 2), (83, 1), (1399, 1), (1524885007, 1)]⟩,
  ⟨78661510510855829, 2, [(2, 2), (23, 1), (855016418596259, 1)]⟩,
  ⟨522278020536926939, 2, [(2, 1), (5573, 1), (434297, 1), (107893649, 1)]⟩,
  ⟨522278020536926959, 3, [(2, 1), (3, 3), (17, 1), (3265153, 1), (174243077, 1)]⟩,
  ⟨733214931813156589, 7, [(2, 2), (3, 1), (443, 1), (739, 1), (6311, 1), (29573567, 1)]⟩,
  ⟨991215618225244991, 13, [(2, 1), (5, 1), (199, 1), (14251, 1), (18973, 1), (1842187, 1)]⟩,
  ⟨1174213289911153343, 5, [(2, 1), (17, 1), (34535684997386863, 1)]⟩,
  ⟨3484371375245367463, 3, [(2, 1), (3, 1), (9473, 1), (61303553524849, 1)]⟩,
  ⟨29936386976816287853, 2, [(2, 2), (19, 1), (1148261, 1), (343040326757, 1)]⟩,
  ⟨39170851540269520469, 2, [(2, 2), (23, 1), (1861, 1), (228785666543639, 1)]⟩,
  ⟨67623320047300945141, 2, [(2, 2), (3, 1), (5, 1), (37, 1), (443, 1), (1777, 1), (38694778117, 1)]⟩,
  ⟨109757698320229075087, 3, [(2, 1), (3, 1), (346933, 1), (52727615188057, 1)]⟩,
  ⟨439030793280916300339, 3, [(2, 1), (3, 2), (7, 1), (3484371375245367463, 1)]⟩,
  ⟨439030793280916300349, 2, [(2, 2), (109757698320229075087, 1)]⟩,
  ⟨2000029169390840923807, 3, [(2, 1), (3, 8), (18493, 1), (8241930093211, 1)]⟩
]
private def seen34 : List ℕ := addKnown seen33 batch34
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem decoded34 : ∀ p ∈ seen34, p.Prime :=
  checkChain_sound batch34 (seen := seen33) decoded33 (by decide +kernel)

private def batch35 : List LucasRow := [
  ⟨36000525049035136628527, 3, [(2, 1), (3, 2), (2000029169390840923807, 1)]⟩,
  ⟨80127613636598568802188373, 5, [(2, 2), (3, 1), (11, 1), (13009127, 1), (37316641, 1), (1250424803, 1)]⟩,
  ⟨80127613636598568802188389, 2, [(2, 2), (13, 1), (51473, 1), (29936386976816287853, 1)]⟩,
  ⟨7051230000020674054592578141, 2, [(2, 2), (3, 1), (5, 1), (107, 1), (2851, 1), (256440671, 1), (1502262169927, 1)]⟩,
  ⟨1063829787234043640945115066763, 3, [(2, 1), (3, 1), (17, 1), (757, 1), (40387, 1), (3273180887, 1), (104223221807, 1)]⟩,
  ⟨1063829787234043640945115066769, 13, [(2, 4), (3, 2), (541, 1), (201937, 1), (67623320047300945141, 1)]⟩,
  ⟨100000000000000102248840816275839, 3, [(2, 1), (3, 1), (37, 1), (166667, 1), (2301709, 1), (1174213289911153343, 1)]⟩
]
private def seen35 : List ℕ := addKnown seen34 batch35
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem decoded35 : ∀ p ∈ seen35, p.Prime :=
  checkChain_sound batch35 (seen := seen34) decoded34 (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case13 : (a 13).Prime :=
  fromWitness (seen := seen35) decoded35 13 8269 8273 107507
    (7) (3) (3)
    [2, 0, 2]
    [2, 3, 2, 193, 2, 11, 2, 3, 2]
    [2, 0, 2, 0, 2, 7, 2, 5, 2, 3, 2, 79, 2, 19, 2, 3, 2, 5, 2, 7, 2, 3, 2, 293, 2, 191, 2, 3, 2, 53, 2, 31, 2, 3, 2, 41, 2, 5, 2, 3, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case14 : (a 14).Prime :=
  fromWitness (seen := seen35) decoded35 14 2749 2753 38501
    (41) (3) (3)
    [2, 0, 2]
    [3, 2, 11, 2, 61, 2, 3, 2, 5, 2, 137, 2, 3, 2]
    [2, 0, 2, 3, 2, 7, 2, 97, 2, 3, 2, 19, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 59, 2, 3, 2, 53, 2, 11, 2, 3, 2, 89, 2, 17, 2, 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case15 : (a 15).Prime :=
  fromWitness (seen := seen35) decoded35 15 2953 2957 44351
    (13) (3) (3)
    [2, 0, 2]
    [2, 11, 2, 31, 2, 3, 2, 7, 2, 5, 2, 3, 2, 59, 2, 73, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2, 127, 2, 3, 2, 19, 2, 97, 2, 3, 2, 43, 2, 5, 2, 3, 2, 101, 2, 11, 2, 3, 2, 5, 2, 61, 2, 3, 2]
    [2, 0, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case16 : (a 16).Prime :=
  fromWitness (seen := seen35) decoded35 16 5413 5417 86627
    (7) (3) (3)
    [2, 0, 2]
    [257, 2, 7, 2, 3, 2, 5, 2, 37, 2, 3, 2, 19, 2, 29, 2, 3, 2]
    [2, 0, 2, 0, 2, 41, 2, 5, 2, 3, 2, 7, 2, 23, 2, 3, 2, 5, 2, 11, 2, 3, 2, 73, 2, 7, 2, 3, 2, 193, 2, 19, 2, 3, 2, 79, 2, 5, 2, 3, 2, 11, 2, 13]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case17 : (a 17).Prime :=
  fromWitness (seen := seen35) decoded35 17 7699 7703 130927
    (43) (3) (5)
    [2, 0, 2]
    [2, 5, 2, 3, 2, 11, 2, 19, 2, 3, 2, 5, 2, 13, 2, 3, 2, 223, 2, 79, 2, 3, 2, 7, 2, 109, 2, 3, 2, 31, 2, 5, 2, 3, 2, 89, 2, 7, 2, 3, 2, 5, 2]
    [2, 0, 2, 311, 2, 11, 2, 3, 2, 127, 2, 23, 2, 3, 2, 37, 2, 5, 2, 3, 2, 7, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case18 : (a 18).Prime :=
  fromWitness (seen := seen35) decoded35 18 2137 2141 38501
    (5) (3) (3)
    [2, 0, 2]
    [11, 2, 3, 2, 17, 2, 79, 2, 3, 2, 109, 2, 7, 2, 3, 2, 29, 2, 5, 2, 3, 2, 11, 2, 61, 2, 3, 2, 5, 2, 137, 2, 3, 2]
    [2, 0, 2, 3, 2, 7, 2, 97, 2, 3, 2, 19, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 59, 2, 3, 2, 53, 2, 11, 2, 3, 2, 89]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case19 : (a 19).Prime :=
  fromWitness (seen := seen35) decoded35 19 27103 27107 514967
    (41) (3) (3)
    [2, 0, 2]
    [2, 3, 2, 131, 2, 71, 2, 3, 2]
    [2, 0, 2, 3, 2, 97, 2, 5, 2, 3, 2, 47, 2, 17, 2, 3, 2, 5, 2, 11, 2, 3, 2, 107, 2, 23, 2, 3, 2, 7, 2, 101, 2, 3, 2, 31, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 241, 2, 3, 2, 13, 2, 61, 2, 3, 2, 353, 2, 67, 2, 3, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case20 : (a 20).Prime :=
  fromWitness (seen := seen35) decoded35 20 28513 28517 570329
    (7) (3) (3)
    [2, 0, 2]
    [3, 2, 97, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 487, 2, 3, 2, 37, 2, 7, 2, 3, 2, 383, 2, 61, 2, 3, 2, 83, 2, 5, 2, 3, 2, 17, 2, 79, 2, 3, 2, 5, 2, 31, 2, 3, 2, 7, 2, 331, 2, 3, 2, 11, 2, 563, 2, 3, 2, 13, 2, 5, 2, 3, 2]
    [2, 0, 2, 3, 2, 5, 2, 163, 2, 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case21 : (a 21).Prime :=
  fromWitness (seen := seen35) decoded35 21 74377 74381 1561919
    (5) (3) (3)
    [2, 0, 2]
    [2]
    [2, 0, 2, 3, 2, 5, 2, 709, 2, 3, 2, 7, 2, 19, 2, 3, 2, 13, 2, 577, 2, 3, 2, 17, 2, 5, 2, 3, 2, 193, 2, 47, 2, 3, 2, 5, 2, 263, 2, 3, 2, 1049, 2, 13, 2, 3, 2, 11, 2, 29, 2, 3, 2, 7, 2, 5, 2, 3, 2, 937, 2, 73, 2, 3, 2, 5, 2, 7, 2, 3, 2, 97, 2, 157, 2, 3, 2, 31, 2, 23, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case22 : (a 22).Prime :=
  fromWitness (seen := seen35) decoded35 22 45673 45677 1004873
    (109) (3) (3)
    [2, 0, 2]
    [397, 2, 13, 2, 3, 2, 47, 2, 5, 2, 3, 2, 17, 2, 29, 2, 3, 2, 5, 2, 53, 2, 3, 2, 139, 2, 911, 2, 3, 2, 107, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 101, 2, 191, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 71, 2, 3, 2, 43, 2, 41, 2, 3, 2]
    [2, 0, 2, 3, 2, 29, 2, 83, 2, 3, 2, 5, 2, 13, 2, 3, 2, 19, 2, 23]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case23 : (a 23).Prime :=
  fromWitness (seen := seen35) decoded35 23 56629 56633 1302491
    (17) (3) (3)
    [2, 0, 2]
    [2, 7, 2, 3, 2, 79, 2, 5, 2, 3, 2, 743, 2, 683, 2, 3, 2, 5, 2, 617, 2, 3, 2]
    [2, 0, 2, 0, 2, 7, 2, 11, 2, 3, 2, 211, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 173, 2, 3, 2, 11, 2, 17, 2, 3, 2, 31, 2, 41, 2, 3, 2, 61, 2, 5, 2, 3, 2, 7, 2, 733, 2, 3, 2, 5, 2, 67, 2, 3, 2, 113, 2, 7, 2, 3, 2, 17, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case24 : (a 24).Prime :=
  fromWitness (seen := seen35) decoded35 24 79147 79151 1899589
    (5) (3) (29)
    [2, 0, 2]
    [17, 2, 3, 2, 73, 2, 5, 2, 3, 2, 127, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 97, 2, 439, 2, 3, 2, 11, 2, 691, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 41, 2, 3, 2, 5, 2, 653, 2, 3, 2, 1063, 2, 7, 2, 3, 2, 29, 2]
    [2, 0, 2, 23, 2, 5, 2, 3, 2, 13, 2, 11, 2, 3, 2, 5, 2, 349, 2, 3, 2, 7, 2, 1069, 2, 3, 2, 37, 2, 827, 2, 3, 2, 11]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case25 : (a 25).Prime :=
  fromWitness (seen := seen35) decoded35 25 33529 33533 838247
    (13) (3) (3)
    [2, 0, 2]
    [2, 3, 2, 7, 2, 727, 2, 3, 2, 5, 2, 67, 2, 3, 2, 821, 2, 7, 2, 3, 2]
    [2, 0, 2, 0, 2, 13, 2, 5, 2, 3, 2, 73, 2, 19, 2, 3, 2, 5, 2, 607, 2, 3, 2, 7, 2, 293, 2, 3, 2, 11, 2, 13, 2, 3, 2, 449, 2, 5, 2, 3, 2, 521, 2, 89, 2, 3, 2, 5, 2, 71, 2, 3, 2, 53, 2, 29, 2, 3, 2, 563, 2, 37, 2, 3, 2, 7, 2, 5, 2, 3, 2, 109, 2, 11, 2, 3, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case26 : (a 26).Prime :=
  fromWitness (seen := seen35) decoded35 26 15259 15263 396833
    (11) (3) (3)
    [2, 0, 2]
    [0, 2, 11, 2, 7, 2, 3, 2, 113, 2, 5, 2, 3, 2, 29, 2, 37, 2, 3, 2, 5, 2, 41, 2, 3, 2, 43, 2, 17, 2, 3, 2, 7, 2, 31, 2, 3, 2, 13, 2, 5, 2, 3, 2, 619, 2, 7, 2, 3, 2, 5, 2, 149, 2, 3, 2, 463, 2, 419, 2, 3, 2, 17, 2, 13, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 53, 2, 3, 2, 5, 2, 79, 2, 3, 2, 47, 2, 7, 2, 3, 2, 97, 2, 101, 2, 3, 2]
    [2, 0, 2, 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case27 : (a 27).Prime :=
  fromWitness (seen := seen35) decoded35 27 96847 96851 2614883
    (5) (3) (3)
    [2, 0, 2]
    [2, 7, 2, 43, 2, 3, 2, 431, 2, 271, 2, 3, 2]
    [2, 0, 2, 3, 2, 17, 2, 131, 2, 3, 2, 5, 2, 1117, 2, 3, 2, 29, 2, 971, 2, 3, 2, 181, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 137, 2, 401, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 73, 2, 3, 2, 13, 2, 23, 2, 3, 2, 31, 2, 5, 2, 3, 2, 269, 2, 19, 2, 3, 2, 5, 2, 17, 2, 3, 2, 1187, 2, 13, 2, 3, 2, 53, 2, 7, 2, 3, 2, 107, 2, 5, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case28 : (a 28).Prime :=
  fromWitness (seen := seen35) decoded35 28 101599 101603 2844833
    (283) (3) (3)
    [2, 0, 2]
    [733, 2, 5, 2, 3, 2, 7, 2, 479, 2, 3, 2, 5, 2, 11, 2, 3, 2, 109, 2, 7, 2, 3, 2, 17, 2, 499, 2, 3, 2, 13, 2, 5, 2, 3, 2, 11, 2, 223, 2, 3, 2, 5, 2, 239, 2, 3, 2, 7, 2, 1289, 2, 3, 2, 353, 2, 13, 2, 3, 2]
    [2, 0, 2, 3, 2, 31, 2, 1231, 2, 3, 2, 5, 2, 23, 2, 3, 2, 19, 2, 11, 2, 3, 2, 61, 2, 647, 2, 3, 2, 7, 2, 5, 2, 3, 2, 79, 2, 29, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 73]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case29 : (a 29).Prime :=
  fromWitness (seen := seen35) decoded35 29 57649 57653 1671907
    (17) (3) (5)
    [2, 0, 2]
    [2, 191, 2, 3, 2, 61, 2, 19, 2, 3, 2, 1289, 2, 5, 2, 3, 2, 13, 2, 1223, 2, 3, 2, 5, 2, 23, 2, 3, 2, 67, 2, 101, 2, 3, 2, 11, 2, 7, 2, 3, 2, 359, 2, 5, 2, 3, 2, 83, 2, 487, 2, 3, 2, 5, 2, 79, 2, 3, 2, 331, 2, 43, 2, 3, 2, 7, 2, 521, 2, 3, 2, 23, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2]
    [2, 0, 2, 251, 2, 1009, 2, 3, 2, 13, 2, 37, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 47, 2, 3, 2, 5, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case30 : (a 30).Prime :=
  fromWitness (seen := seen35) decoded35 30 44983 44987 1349531
    (31) (3) (3)
    [2, 0, 2]
    [11, 2, 3, 2, 5, 2, 71, 2, 3, 2, 37, 2, 61, 2, 3, 2, 59, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 353, 2, 457, 2, 3, 2, 5, 2, 167, 2, 3, 2]
    [2, 0, 2, 0, 2, 7, 2, 53, 2, 3, 2, 13, 2, 5, 2, 3, 2, 503, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 97, 2, 719, 2, 3, 2, 1091, 2, 13, 2, 3, 2, 29, 2, 5, 2, 3, 2, 7, 2, 67, 2, 3, 2, 5, 2, 137, 2, 3, 2, 107, 2, 7, 2, 3, 2, 41, 2, 419, 2, 3, 2, 577, 2, 5, 2, 3, 2, 103]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case31 : (a 31).Prime :=
  fromWitness (seen := seen35) decoded35 31 300973 300977 9330239
    (11) (3) (3)
    [2, 0, 2]
    [2, 3, 2, 7, 2, 1571, 2, 3, 2, 53, 2, 5, 2, 3, 2, 37, 2, 7, 2, 3, 2, 5, 2, 619, 2, 3, 2, 13, 2, 467, 2, 3, 2, 19, 2, 29, 2, 3, 2, 23, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 13, 2, 3, 2, 2521, 2, 7, 2, 3, 2, 283, 2, 17, 2, 3, 2, 11, 2, 5, 2, 3, 2]
    [2, 0, 2, 3, 2, 5, 2, 41, 2, 3, 2, 7, 2, 37, 2, 3, 2, 29, 2, 271, 2, 3, 2, 17, 2, 5, 2, 3, 2, 13, 2, 2339, 2, 3, 2, 5, 2, 11, 2, 3, 2, 2027, 2, 163, 2, 3, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case32 : (a 32).Prime :=
  fromWitness (seen := seen35) decoded35 32 706309 706313 22601987
    (7) (3) (3)
    [2, 0, 2]
    [3, 2, 13, 2, 23, 2, 3, 2, 59, 2, 2161, 2, 3, 2, 53, 2, 5, 2, 3, 2, 11, 2, 2677, 2, 3, 2, 5, 2, 13, 2, 3, 2, 113, 2, 613, 2, 3, 2, 71, 2, 7, 2, 3, 2, 29, 2, 5, 2, 3, 2, 23, 2, 853, 2, 3, 2, 5, 2, 41, 2, 3, 2, 1307, 2, 11, 2, 3, 2, 7, 2, 17, 2, 3, 2, 19, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 1571, 2, 3, 2, 67, 2, 2549, 2, 3, 2]
    [2, 0, 2, 0, 2, 17, 2, 5, 2, 3, 2, 7, 2, 19, 2, 3, 2, 5, 2, 31, 2, 3, 2, 103, 2, 7, 2, 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case33 : (a 33).Prime :=
  fromWitness (seen := seen35) decoded35 33 715357 715361 23606827
    (5) (3) (5)
    [2, 0, 2]
    [2, 29, 2, 5, 2, 3, 2, 491, 2, 13, 2, 3, 2, 5, 2, 19, 2, 3, 2, 163, 2, 11, 2, 3, 2, 7, 2, 23, 2, 3, 2, 73, 2, 5, 2, 3, 2, 929, 2, 7, 2, 3, 2, 5, 2]
    [2, 0, 2, 47, 2, 1889, 2, 3, 2, 607, 2, 2417, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 37, 2, 3, 2, 5, 2, 41, 2, 3, 2, 71, 2, 7, 2, 3, 2, 941, 2, 11, 2, 3, 2, 19, 2, 5, 2, 3, 2, 103, 2, 137, 2, 3, 2, 5, 2, 127, 2, 3, 2, 7, 2, 109, 2, 3, 2, 17, 2, 29, 2, 3, 2, 31, 2, 5, 2, 3, 2, 2063, 2, 19, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case34 : (a 34).Prime :=
  fromWitness (seen := seen35) decoded35 34 351847 351851 11962823
    (5) (3) (3)
    [2, 0, 2]
    [19, 2, 397, 2, 3, 2, 5, 2, 31, 2, 3, 2, 7, 2, 2039, 2, 3, 2, 353, 2, 11, 2, 3, 2]
    [2, 0, 2, 3, 2, 23, 2, 2053, 2, 3, 2, 5, 2, 19, 2, 3, 2, 11, 2, 1303, 2, 3, 2, 13, 2, 17, 2, 3, 2, 7, 2, 5, 2, 3, 2, 109, 2, 71, 2, 3, 2, 5, 2, 7, 2, 3, 2, 757, 2, 13, 2, 3, 2, 29, 2, 1543, 2, 3, 2, 17, 2, 5, 2, 3, 2, 457, 2, 79, 2, 3, 2, 5, 2, 293, 2, 3, 2, 43, 2, 191, 2, 3, 2, 11, 2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 233, 2, 23, 2, 3, 2, 5, 2, 1549, 2, 3, 2, 31, 2, 941]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case35 : (a 35).Prime :=
  fromWitness (seen := seen35) decoded35 35 38557 38561 1349531
    (5) (3) (3)
    [2, 0, 2]
    [2, 71, 2, 3, 2, 37, 2, 61, 2, 3, 2, 59, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 353, 2, 457, 2, 3, 2, 5, 2, 167, 2, 3, 2]
    [2, 0, 2, 0, 2, 7, 2, 53, 2, 3, 2, 13, 2, 5, 2, 3, 2, 503, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 97, 2, 719, 2, 3, 2, 1091, 2, 13, 2, 3, 2, 29, 2, 5, 2, 3, 2, 7, 2, 67, 2, 3, 2, 5, 2, 137, 2, 3, 2, 107, 2, 7, 2, 3, 2, 41, 2, 419, 2, 3, 2, 577, 2, 5, 2, 3, 2, 103, 2, 557, 2, 3, 2, 5, 2, 23, 2, 3, 2, 7, 2, 11, 2, 3, 2, 19, 2, 127, 2, 3, 2, 239, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case36 : (a 36).Prime :=
  fromWitness (seen := seen35) decoded35 36 308809 308813 11117213
    (19) (3) (3)
    [2, 0, 2]
    [0, 2, 3, 2, 233, 2, 37, 2, 3, 2, 5, 2, 1103, 2, 3, 2, 7, 2, 919, 2, 3, 2, 19, 2, 853, 2, 3, 2, 173, 2, 5, 2, 3, 2, 701, 2, 11, 2, 3, 2, 5, 2, 17, 2, 3, 2, 13, 2, 1549, 2, 3, 2, 43, 2, 29, 2, 3, 2, 7, 2, 5, 2, 3, 2, 31, 2, 41, 2, 3, 2, 5, 2, 7, 2, 3, 2, 17, 2, 281, 2, 3, 2, 379, 2, 1669, 2, 3, 2]
    [2, 0, 2, 3, 2, 223, 2, 499, 2, 3, 2, 5, 2, 11, 2, 3, 2, 389, 2, 271, 2, 3, 2, 29, 2, 7, 2, 3, 2, 67, 2, 5, 2, 3, 2, 11, 2, 31, 2, 3, 2, 5, 2, 23, 2, 3, 2, 19, 2, 43, 2, 3, 2, 7]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case37 : (a 37).Prime :=
  fromWitness (seen := seen35) decoded35 37 720607 720611 26662591
    (5) (3) (23)
    [2, 0, 2]
    [2, 3, 2, 113, 2, 5, 2, 3, 2, 1583, 2, 11, 2, 3, 2, 5, 2, 17, 2, 3, 2, 659, 2, 1277, 2, 3, 2, 97, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 1171, 2, 859, 2, 3, 2, 5, 2, 127, 2, 3, 2, 17, 2, 29, 2, 3, 2, 7, 2, 13, 2, 3, 2, 151, 2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 2243, 2, 23, 2, 3, 2, 1861, 2, 223, 2, 3, 2, 241, 2, 5, 2, 3, 2, 7, 2, 131, 2, 3, 2, 5, 2, 19, 2, 3, 2, 13, 2, 7, 2, 3, 2, 479, 2, 17, 2, 3, 2, 47, 2, 5, 2, 3, 2, 23, 2]
    [2, 0, 2, 5, 2, 13, 2, 3, 2, 7, 2, 11, 2, 3, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case38 : (a 38).Prime :=
  fromWitness (seen := seen35) decoded35 38 901447 901451 34255079
    (5) (3) (3)
    [2, 0, 2]
    [3, 2, 1129, 2, 193, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 29, 2, 3, 2, 37, 2, 1361, 2, 3, 2, 13, 2, 5, 2, 3, 2, 103, 2, 139, 2, 3, 2, 5, 2, 23, 2, 3, 2, 31, 2, 313, 2, 3, 2, 1231, 2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 41, 2, 17, 2, 3, 2, 5, 2, 47, 2, 3, 2, 29, 2, 433, 2, 3, 2, 7, 2, 137, 2, 3, 2, 23, 2, 5, 2, 3, 2]
    [2, 0, 2, 3, 2, 5, 2, 107, 2, 3, 2, 13, 2, 31, 2, 3, 2, 631, 2, 61, 2, 3, 2, 109, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 13, 2, 3, 2, 89, 2, 7, 2, 3, 2, 2293, 2, 3643, 2, 3, 2, 11, 2, 5, 2, 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case39 : (a 39).Prime :=
  fromWitness (seen := seen35) decoded35 39 2229889 2229893 86965721
    (11) (3) (3)
    [2, 0, 2]
    [2, 971, 2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2, 61, 2, 3, 2, 23, 2, 17, 2, 3, 2, 7, 2, 71, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7937, 2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2]
    [2, 0, 2, 3, 2, 17, 2, 457, 2, 3, 2, 673, 2, 5, 2, 3, 2, 7, 2, 1129, 2, 3, 2, 5, 2, 11, 2, 3, 2, 29, 2, 7, 2, 3, 2, 31, 2, 109, 2, 3, 2, 223, 2, 5, 2, 3, 2, 11, 2, 6199, 2, 3, 2, 5, 2, 5167, 2, 3, 2, 7, 2, 23, 2, 3, 2, 149, 2, 857, 2, 3, 2, 19, 2, 5, 2, 3, 2, 37, 2, 13, 2, 3, 2, 5, 2, 79, 2, 3, 2, 587, 2, 11, 2, 3, 2, 113, 2, 31, 2, 3, 2, 7, 2, 5, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case40 : (a 40).Prime :=
  fromWitness (seen := seen35) decoded35 40 867253 867257 34690163
    (7) (3) (3)
    [2, 0, 2]
    [43, 2, 13, 2, 3, 2, 37, 2, 2579, 2, 3, 2, 173, 2, 5, 2, 3, 2, 11, 2, 23, 2, 3, 2, 5, 2, 31, 2, 3, 2, 61, 2, 89, 2, 3, 2, 677, 2, 7, 2, 3, 2]
    [2, 0, 2, 3, 2, 827, 2, 59, 2, 3, 2, 5, 2, 29, 2, 3, 2, 19, 2, 11, 2, 3, 2, 7, 2, 449, 2, 3, 2, 547, 2, 5, 2, 3, 2, 647, 2, 7, 2, 3, 2, 5, 2, 43, 2, 3, 2, 1871, 2, 4363, 2, 3, 2, 17, 2, 19, 2, 3, 2, 41, 2, 5, 2, 3, 2, 7, 2, 109, 2, 3, 2, 5, 2, 1907, 2, 3, 2, 131, 2, 7, 2, 3, 2, 2699, 2, 11, 2, 3, 2, 13, 2, 5, 2, 3, 2, 727, 2, 317, 2, 3, 2, 5, 2, 419, 2, 3, 2, 7, 2, 61, 2, 3, 2, 47, 2, 13]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case41 : (a 41).Prime :=
  fromWitness (seen := seen35) decoded35 41 2370937 2370941 97208539
    (5) (3) (107)
    [2, 0, 2]
    [2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 8461, 2, 17, 2, 3, 2, 5, 2, 227, 2, 3, 2, 11, 2, 71, 2, 3, 2, 7, 2, 13, 2, 3, 2, 97, 2, 5, 2, 3, 2, 59, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2, 1931, 2, 79, 2, 3, 2, 7477, 2, 73, 2, 3, 2, 3803, 2, 5, 2, 3, 2, 7, 2, 67, 2, 3, 2, 5, 2, 997, 2, 3, 2, 13, 2, 7, 2, 3, 2, 11, 2, 37, 2, 3, 2, 271, 2, 5, 2, 3, 2, 53, 2, 83, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 17, 2, 3, 2, 107, 2]
    [2, 0, 2, 9137, 2, 5, 2, 3, 2, 47, 2, 11, 2, 3, 2, 5, 2, 23, 2, 3, 2, 101, 2, 61, 2, 3, 2, 17, 2, 977, 2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case42 : (a 42).Prime :=
  fromWitness (seen := seen35) decoded35 42 1276867 1276871 53628559
    (5) (3) (17)
    [2, 0, 2]
    [0, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 547, 2, 3, 2, 19, 2, 23, 2, 3, 2, 1861, 2, 43, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 41, 2, 3, 2, 5, 2, 47, 2, 3, 2, 271, 2, 7, 2, 3, 2, 163, 2, 19, 2, 3, 2, 1871, 2, 5, 2, 3, 2, 23, 2, 31, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 239, 2, 3, 2, 13, 2, 2029, 2, 3, 2, 37, 2, 5, 2, 3, 2, 11, 2, 29, 2, 3, 2, 5, 2, 557, 2, 3, 2, 1301, 2, 13, 2, 3, 2, 53, 2, 311, 2, 3, 2, 7, 2, 5, 2, 3, 2, 1879, 2, 83, 2, 3, 2, 5, 2, 7, 2, 3, 2, 47, 2, 11, 2, 3, 2, 17, 2]
    [2, 0, 2, 139, 2, 5, 2, 3, 2, 29, 2, 23, 2, 3, 2, 5, 2, 37, 2, 3, 2, 59]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case43 : (a 43).Prime :=
  fromWitness (seen := seen35) decoded35 43 5038807 5038811 216668839
    (5) (3) (7)
    [2, 0, 2]
    [2, 3, 2, 5, 2, 37, 2, 3, 2, 7, 2, 2969, 2, 3, 2, 23, 2, 10037, 2, 3, 2, 17, 2, 5, 2, 3, 2, 1709, 2, 47, 2, 3, 2, 5, 2, 1721, 2, 3, 2, 823, 2, 13331, 2, 3, 2, 6803, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 503, 2, 19, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 29, 2, 3, 2, 13, 2, 7793, 2, 3, 2, 71, 2, 5, 2, 3, 2, 4421, 2, 17, 2, 3, 2, 5, 2, 79, 2, 3, 2, 1579, 2, 13, 2, 3, 2, 223, 2, 7, 2, 3, 2, 3851, 2, 5, 2, 3, 2, 1481, 2, 67, 2, 3, 2, 5, 2, 31, 2, 3, 2, 29, 2, 173, 2, 3, 2, 7, 2]
    [2, 0, 2, 103, 2, 5, 2, 3, 2, 2671, 2, 7, 2, 3, 2, 5, 2, 1489, 2, 3, 2, 563, 2, 8737, 2, 3, 2, 6869, 2, 7253, 2, 3, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case44 : (a 44).Prime :=
  fromWitness (seen := seen35) decoded35 44 76819507763 76819507769 3380058341827
    (3) (3) (5)
    [2, 0, 2, 3, 2]
    [17, 2, 5, 2, 3, 2, -2, 2, 31, 2, 3, 2, 5, 2, 37, 2, 3, 2, 83, 2, 29, 2, 3, 2, 7, 2, 73, 2, 3, 2, 167, 2, 5, 2, 3, 2, 163, 2, 7, 2, 3, 2, 5, 2, 641, 2, 3, 2, 13, 2, 53, 2, 3, 2, 11, 2, 3547, 2, 3, 2, 2539, 2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 5, 2, 13, 2, 3, 2, 29, 2, 7, 2, 3, 2, 15737, 2, 23, 2, 3, 2, 47, 2, 5, 2, 3, 2, -2, 2, 11, 2, 3, 2, 5, 2, 3001, 2, 3, 2, 7, 2, 19, 2, 3, 2, 317, 2, -2, 2, 3, 2, 11, 2, 5, 2, 3, 2, 13, 2, -2, 2, 3, 2, 5, 2, 61, 2, 3, 2, 5179, 2, 109, 2, 3, 2, 211, 2, 41, 2, 3, 2, 7, 2, 5, 2, 3, 2, 53, 2, 971, 2, 3, 2, 5, 2, 7, 2, 3, 2, 601, 2, 17, 2, 3, 2, -2, 2, 6089, 2, 3, 2, 1601, 2, 5, 2, 3, 2, 11, 2, 2557, 2, 3, 2, 5, 2, 29, 2, 3, 2, 1559, 2, 15241, 2, 3, 2, 13, 2, 7, 2, 3, 2, 59, 2, 5, 2, 3, 2, 67, 2, -2, 2, 3, 2, 5, 2, 19, 2, 3, 2, 41, 2, 11, 2, 3, 2, 7, 2, 37, 2, 3, 2, 281, 2, 5, 2, 3, 2, 4789, 2, 7, 2, 3, 2, 5, 2]
    [2, 0, 2, -2, 2, 463, 2, 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case45 : (a 45).Prime :=
  fromWitness (seen := seen35) decoded35 45 89438081 89438087 4024713659
    (3) (3) (3)
    [2, 0, 2, 3, 2]
    [2, 181, 2, 11, 2, 3, 2, 1033, 2, 5, 2, 3, 2]
    [2, 0, 2, 0, 2, 5, 2, 13, 2, 3, 2, 11, 2, 23, 2, 3, 2, 5563, 2, 7, 2, 3, 2, 151, 2, 5, 2, 3, 2, 701, 2, 5857, 2, 3, 2, 5, 2, 79, 2, 3, 2, 229, 2, 19, 2, 3, 2, 7, 2, 41, 2, 3, 2, 797, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 193, 2, 3, 2, -2, 2, 59, 2, 3, 2, 11, 2, 17, 2, 3, 2, 197, 2, 5, 2, 3, 2, 7, 2, 101, 2, 3, 2, 5, 2, 29, 2, 3, 2, 827, 2, 7, 2, 3, 2, 89, 2, 1433, 2, 3, 2, 17, 2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2, 31, 2, 3, 2, 7, 2, 14369, 2, 3, 2, 13, 2, 1709, 2, 3, 2, 11, 2, 5, 2, 3, 2, 6563, 2, 23, 2, 3, 2, 5, 2, 19, 2, 3, 2, 6971, 2, 13, 2, 3, 2, 337, 2, 617, 2, 3, 2, 7, 2, 5, 2, 3, 2, 21851, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 59, 2, 347, 2, 3, 2, 23, 2, 227, 2, 3, 2, 2789, 2, 5, 2, 3, 2, 11, 2, 43, 2, 3, 2, 5, 2, 467, 2, 3, 2, 71, 2, 10111, 2, 3, 2, 37, 2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 8087, 2, 13, 2, 3, 2, 5, 2, 83, 2, 3, 2, 31, 2, 11, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case46 : (a 46).Prime :=
  fromWitness (seen := seen35) decoded35 46 13195873 13195877 607010323
    (13) (3) (277)
    [2, 0, 2]
    [7, 2, 2447, 2, 3, 2, 5, 2, 79, 2, 3, 2, 89, 2, 7, 2, 3, 2, 17, 2, 15413, 2, 3, 2, 13, 2, 5, 2, 3, 2, 97, 2, 3677, 2, 3, 2, 5, 2, 37, 2, 3, 2, 7, 2, 1949, 2, 3, 2, 41, 2, 13, 2, 3, 2, 16661, 2, 5, 2, 3, 2, 53, 2, 397, 2, 3, 2, 5, 2, 23, 2, 3, 2, 43, 2, 19, 2, 3, 2, 223, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 2657, 2, 107, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 2339, 2, 3, 2, 1297, 2, 6661, 2, 3, 2, 23, 2, 5, 2, 3, 2, 17, 2, 29, 2, 3, 2, 5, 2, 13, 2, 3, 2, 83, 2, 367, 2, 3, 2, 199, 2, 7, 2, 3, 2, 101, 2, 5, 2, 3, 2, 19, 2, 47, 2, 3, 2, 5, 2, 43, 2, 3, 2, 277, 2]
    [2, 0, 2, 7, 2, 61, 2, 3, 2, 16561, 2, 5, 2, 3, 2, 13, 2, 7]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case47 : (a 47).Prime :=
  fromWitness (seen := seen35) decoded35 47 28496760653 28496760659 1339347750707
    (3) (3) (3)
    [2, 0, 2, 3, 2]
    [2, 3, 2, 5, 2, 11, 2, 3, 2, 19, 2, -2, 2, 3, 2]
    [2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 839, 2, 3, 2, 5, 2, 7, 2, 3, 2, 139, 2, 1747, 2, 3, 2, 263, 2, 19, 2, 3, 2, 31, 2, 5, 2, 3, 2, 173, 2, 41, 2, 3, 2, 5, 2, -2, 2, 3, 2, 359, 2, 11, 2, 3, 2, 13, 2, 7, 2, 3, 2, 43, 2, 5, 2, 3, 2, 67, 2, 659, 2, 3, 2, 5, 2, 17, 2, 3, 2, -2, 2, 13, 2, 3, 2, 7, 2, 73, 2, 3, 2, 523, 2, 5, 2, 3, 2, 6551, 2, 7, 2, 3, 2, 5, 2, 967, 2, 3, 2, 17, 2, 463, 2, 3, 2, 241, 2, 11, 2, 3, 2, 41, 2, 5, 2, 3, 2, 7, 2, -2, 2, 3, 2, 5, 2, 13711, 2, 3, 2, 11, 2, 7, 2, 3, 2, 37, 2, 43, 2, 3, 2, 557, 2, 5, 2, 3, 2, -2, 2, 13, 2, 3, 2, 5, 2, 457, 2, 3, 2, 7, 2, 59, 2, 3, 2, 29, 2, 17, 2, 3, 2, 53, 2, 5, 2, 3, 2, 307, 2, 5153, 2, 3, 2, 5, 2, 23, 2, 3, 2, 181, 2, 67, 2, 3, 2, 11, 2, -2, 2, 3, 2, 7, 2, 5, 2, 3, 2, 19, 2, 37, 2, 3, 2, 5, 2, 7, 2, 3, 2, 127, 2, 281, 2, 3, 2, 631, 2, 13, 2, 3, 2, 23, 2, 5, 2, 3, 2, 1433, 2, 11, 2, 3, 2, 5, 2, 19, 2, 3, 2, 167, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case48 : (a 48).Prime :=
  fromWitness (seen := seen35) decoded35 48 83848201 83848207 4024713659
    (17) (5) (3)
    [2, 0, 2, 5, 2]
    [11, 2, 3, 2, 1033, 2, 5, 2, 3, 2]
    [2, 0, 2, 0, 2, 5, 2, 13, 2, 3, 2, 11, 2, 23, 2, 3, 2, 5563, 2, 7, 2, 3, 2, 151, 2, 5, 2, 3, 2, 701, 2, 5857, 2, 3, 2, 5, 2, 79, 2, 3, 2, 229, 2, 19, 2, 3, 2, 7, 2, 41, 2, 3, 2, 797, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 193, 2, 3, 2, -2, 2, 59, 2, 3, 2, 11, 2, 17, 2, 3, 2, 197, 2, 5, 2, 3, 2, 7, 2, 101, 2, 3, 2, 5, 2, 29, 2, 3, 2, 827, 2, 7, 2, 3, 2, 89, 2, 1433, 2, 3, 2, 17, 2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2, 31, 2, 3, 2, 7, 2, 14369, 2, 3, 2, 13, 2, 1709, 2, 3, 2, 11, 2, 5, 2, 3, 2, 6563, 2, 23, 2, 3, 2, 5, 2, 19, 2, 3, 2, 6971, 2, 13, 2, 3, 2, 337, 2, 617, 2, 3, 2, 7, 2, 5, 2, 3, 2, 21851, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 59, 2, 347, 2, 3, 2, 23, 2, 227, 2, 3, 2, 2789, 2, 5, 2, 3, 2, 11, 2, 43, 2, 3, 2, 5, 2, 467, 2, 3, 2, 71, 2, 10111, 2, 3, 2, 37, 2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 8087, 2, 13, 2, 3, 2, 5, 2, 83, 2, 3, 2, 31, 2, 11, 2, 3, 2, 7, 2, 67, 2, 3, 2, 4591, 2, 5, 2, 3, 2, 109, 2, 7, 2, 3, 2, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case49 : (a 49).Prime :=
  fromWitness (seen := seen35) decoded35 49 63444776887 63444776891 3108794067653
    (5) (3) (3)
    [2, 0, 2]
    [2, 3, 2, 11, 2, 47, 2, 3, 2, 797, 2, 5, 2, 3, 2, 43, 2, 79, 2, 3, 2, 5, 2, -2, 2, 3, 2, 7, 2, 419, 2, 3, 2, 233, 2, 29, 2, 3, 2, 211, 2, 5, 2, 3, 2, 13, 2, 11, 2, 3, 2, 5, 2, 179, 2, 3, 2, 313, 2, 2731, 2, 3, 2, 71, 2, 421, 2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2, 853, 2, 3, 2, 5, 2, 7, 2, 3, 2, 8171, 2, 61, 2, 3, 2, 23, 2, -2, 2, 3, 2, 47, 2, 5, 2, 3, 2, 31, 2, 9403, 2, 3, 2, 5, 2, 11, 2, 3, 2, 19, 2, 101, 2, 3, 2, 13, 2, 7, 2, 3, 2, 617, 2, 5, 2, 3, 2, 11, 2, 239, 2, 3, 2, 5, 2, 17, 2, 3, 2, -2, 2, 13, 2, 3, 2, 7, 2, 19, 2, 3, 2, 6571, 2, 5, 2, 3, 2, -2, 2, 7, 2, 3, 2, 5, 2, 137, 2, 3, 2, 17, 2, 11, 2, 3, 2, 89, 2, 23, 2, 3, 2]
    [2, 0, 2, 3, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case50 : (a 50).Prime :=
  fromWitness (seen := seen35) decoded35 50 8197327 8197331 409866547
    (5) (3) (5)
    [2, 0, 2]
    [3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 6869, 2, 3, 2, 5, 2, 29, 2, 3, 2, 23, 2, 7, 2, 3, 2, 331, 2, 13, 2, 3, 2, 101, 2, 5, 2, 3, 2, 107, 2, 11, 2, 3, 2, 5, 2, 151, 2, 3, 2, 7, 2, 67, 2, 3, 2, 31, 2, 479, 2, 3, 2, 11, 2, 5, 2, 3, 2, 97, 2, 4327, 2, 3, 2, 5, 2, 37, 2, 3, 2, 13, 2, 227, 2, 3, 2, 53, 2, 929, 2, 3, 2, 7, 2, 5, 2, 3, 2, 89, 2, 59, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2, 23, 2, 3, 2, 9631, 2, 31, 2, 3, 2, 3967, 2, 5, 2, 3, 2, 11, 2, 17, 2, 3, 2, 5, 2, 109, 2, 3, 2, 3547, 2, 15919, 2, 3, 2, 43, 2, 7, 2, 3, 2, 61, 2, 5, 2, 3, 2, 13, 2, 401, 2, 3, 2, 5, 2, 619, 2, 3, 2, 2693, 2, 11, 2, 3, 2, 7, 2, 14669, 2, 3, 2, 83, 2, 5, 2, 3, 2, 4057, 2, 7, 2, 3, 2, 5, 2]
    [2, 0]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case51 : (a 51).Prime :=
  fromWitness (seen := seen35) decoded35 51 78915953 78915959 4024713659
    (3) (3) (3)
    [2, 0, 2, 3, 2]
    [2, 5, 2, 691, 2, 3, 2, 983, 2, 43, 2, 3, 2, 233, 2, 11743, 2, 3, 2, 7, 2, 5, 2, 3, 2, 53, 2, 919, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 2411, 2, 3, 2, 181, 2, 11, 2, 3, 2, 1033, 2, 5, 2, 3, 2]
    [2, 0, 2, 0, 2, 5, 2, 13, 2, 3, 2, 11, 2, 23, 2, 3, 2, 5563, 2, 7, 2, 3, 2, 151, 2, 5, 2, 3, 2, 701, 2, 5857, 2, 3, 2, 5, 2, 79, 2, 3, 2, 229, 2, 19, 2, 3, 2, 7, 2, 41, 2, 3, 2, 797, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 193, 2, 3, 2, -2, 2, 59, 2, 3, 2, 11, 2, 17, 2, 3, 2, 197, 2, 5, 2, 3, 2, 7, 2, 101, 2, 3, 2, 5, 2, 29, 2, 3, 2, 827, 2, 7, 2, 3, 2, 89, 2, 1433, 2, 3, 2, 17, 2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2, 31, 2, 3, 2, 7, 2, 14369, 2, 3, 2, 13, 2, 1709, 2, 3, 2, 11, 2, 5, 2, 3, 2, 6563, 2, 23, 2, 3, 2, 5, 2, 19, 2, 3, 2, 6971, 2, 13, 2, 3, 2, 337, 2, 617, 2, 3, 2, 7, 2, 5, 2, 3, 2, 21851, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 59, 2, 347, 2, 3, 2, 23, 2, 227, 2, 3, 2, 2789, 2, 5, 2, 3, 2, 11, 2, 43, 2, 3, 2, 5, 2, 467, 2, 3, 2, 71, 2, 10111, 2, 3, 2, 37, 2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 8087, 2, 13, 2, 3, 2, 5, 2, 83, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case52 : (a 52).Prime :=
  fromWitness (seen := seen35) decoded35 52 7842984092941 7842984092953 407835172832953
    (17) (7) (1321)
    [2, 0, 2, 5, 2, 23, 2, 3, 2, 7, 2]
    [1657, 2, 5, 2, 3, 2, 4421, 2, 7, 2, 3, 2, 5, 2, 17, 2, 3, 2, 1321, 2]
    [2, 0, 2, -2, 2, 601, 2, 3, 2, 47, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 167, 2, 3, 2, 17, 2, 7, 2, 3, 2, 19, 2, 11, 2, 3, 2, 389, 2, 5, 2, 3, 2, 43, 2, 379, 2, 3, 2, 5, 2, 2879, 2, 3, 2, 7, 2, -2, 2, 3, 2, 569, 2, 263, 2, 3, 2, 13, 2, 5, 2, 3, 2, 479, 2, 41, 2, 3, 2, 5, 2, 23, 2, 3, 2, 29, 2, 83, 2, 3, 2, 37, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 107, 2, 103, 2, 3, 2, 5, 2, 7, 2, 3, 2, 4679, 2, -2, 2, 3, 2, 11, 2, 67, 2, 3, 2, 17, 2, 5, 2, 3, 2, 79, 2, 1531, 2, 3, 2, 5, 2, 977, 2, 3, 2, 13, 2, 127, 2, 3, 2, 31, 2, 7, 2, 3, 2, 41, 2, 5, 2, 3, 2, -2, 2, 11, 2, 3, 2, 5, 2, 13, 2, 3, 2, -2, 2, -2, 2, 3, 2, 7, 2, 19, 2, 3, 2, 11, 2, 5, 2, 3, 2, 101, 2, 7, 2, 3, 2, 5, 2, 29, 2, 3, 2, -2, 2, 3253, 2, 3, 2, -2, 2, 31, 2, 3, 2, -2, 2, 5, 2, 3, 2, 7, 2, -2, 2, 3, 2, 5, 2, 11, 2, 3, 2, 443, 2, 7, 2, 3, 2, -2, 2, -2, 2, 3, 2, -2, 2, 5, 2, 3, 2, 11, 2, 229, 2, 3, 2, 5, 2, 109, 2, 3, 2, 7, 2, 211, 2, 3, 2, -2, 2, 113, 2, 3, 2, 271, 2, 5, 2, 3, 2, -2, 2, -2, 2, 3, 2, 5, 2, 79, 2, 3, 2, -2, 2, 11, 2, 3, 2, 13, 2, 631, 2, 3, 2, 7, 2, 5, 2, 3, 2, 37, 2, -2, 2, 3, 2, 5, 2, 7, 2, 3, 2, 73, 2, 13, 2, 3, 2, 17, 2, 1823, 2, 3, 2, 31, 2, 5, 2, 3, 2, 181, 2, -2, 2, 3, 2, 5, 2, -2, 2, 3, 2, 167, 2, 23, 2, 3, 2, 3767, 2, 7, 2, 3, 2, 59, 2, 5, 2, 3, 2, 19, 2, 29, 2, 3, 2, 5, 2, -2, 2, 3, 2, 11, 2, 37, 2, 3, 2, 7, 2, -2, 2, 3, 2, 233, 2, 5, 2, 3, 2, 23, 2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2, 53, 2, 139, 2, 3, 2, 151, 2, 10303, 2, 3, 2, -2, 2, 5, 2, 3, 2, 7, 2, 269, 2, 3, 2, 5, 2, 449, 2, 3, 2, 3701, 2, 7, 2, 3, 2, 11, 2, 7559, 2, 3, 2, 13, 2, 5, 2, 3, 2, 23003, 2, 71, 2, 3, 2, 5, 2, 73, 2, 3, 2, 7, 2, 47, 2, 3, 2, -2, 2, 13, 2, 3, 2, 19, 2, 5, 2, 3, 2, 137, 2, 11, 2, 3, 2, 5, 2, 17, 2, 3, 2, -2, 2, -2, 2, 3, 2, 347, 2, 797, 2, 3, 2, 7, 2, 5, 2, 3, 2, 31, 2, 19, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 17581, 2, 3, 2, 23, 2, 6113, 2, 3, 2, 313, 2, 5, 2, 3, 2, 2389, 2, -2, 2, 3, 2, 5, 2, 11, 2, 3, 2, -2, 2, 41, 2, 3, 2, 47, 2, 7, 2, 3, 2, -2, 2, 5, 2, 3, 2, 11, 2, 31, 2, 3, 2, 5, 2, -2, 2, 3, 2, 677, 2, 101, 2, 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case53 : (a 53).Prime :=
  fromWitness (seen := seen35) decoded35 53 731050540393 731050540397 38745678640847
    (173) (3) (3)
    [2, 0, 2]
    [2, 109, 2, 3, 2, 5, 2, 7, 2, 3, 2, 2221, 2, 29, 2, 3, 2]
    [2, 0, 2, 0, 2, 17, 2, 5, 2, 3, 2, 37, 2, 6833, 2, 3, 2, 5, 2, 11, 2, 3, 2, -2, 2, 293, 2, 3, 2, 13, 2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 11, 2, 23, 2, 3, 2, 5, 2, 41, 2, 3, 2, 29, 2, 13, 2, 3, 2, 7, 2, 359, 2, 3, 2, 2777, 2, 5, 2, 3, 2, 1723, 2, 7, 2, 3, 2, 5, 2, -2, 2, 3, 2, -2, 2, 11, 2, 3, 2, 23, 2, 107, 2, 3, 2, 349, 2, 5, 2, 3, 2, 7, 2, 31, 2, 3, 2, 5, 2, 73, 2, 3, 2, 1783, 2, 7, 2, 3, 2, 967, 2, 599, 2, 3, 2, 103, 2, 5, 2, 3, 2, 41, 2, 13, 2, 3, 2, 5, 2, 641, 2, 3, 2, 7, 2, 79, 2, 3, 2, 19, 2, 11, 2, 3, 2, 179, 2, 5, 2, 3, 2, 839, 2, 43, 2, 3, 2, 5, 2, 29, 2, 3, 2, 11, 2, 17, 2, 3, 2, 5569, 2, 23, 2, 3, 2, 7, 2, 5, 2, 3, 2, 3529, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case54 : (a 54).Prime :=
  fromWitness (seen := seen35) decoded35 54 242349281 242349287 13086861181
    (3) (3) (7)
    [2, 0, 2, 3, 2]
    [5, 2, 3, 2, 7, 2]
    [2, 0, 2, 5, 2, 37, 2, 3, 2, -2, 2, 7, 2, 3, 2, 14387, 2, 23459, 2, 3, 2, 13, 2, 5, 2, 3, 2, 79, 2, 19, 2, 3, 2, 5, 2, 41, 2, 3, 2, 7, 2, 109, 2, 3, 2, 11, 2, 13, 2, 3, 2, 29, 2, 5, 2, 3, 2, 17, 2, 23, 2, 3, 2, 5, 2, 563, 2, 3, 2, -2, 2, 823, 2, 3, 2, 3461, 2, 139, 2, 3, 2, 7, 2, 5, 2, 3, 2, 19681, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 53, 2, 3, 2, 19, 2, 241, 2, 3, 2, 11, 2, 5, 2, 3, 2, 41, 2, 21101, 2, 3, 2, 5, 2, 13, 2, 3, 2, -2, 2, 167, 2, 3, 2, 2027, 2, 7, 2, 3, 2, -2, 2, 5, 2, 3, 2, 73, 2, 59, 2, 3, 2, 5, 2, 11, 2, 3, 2, 17, 2, 26209, 2, 3, 2, 7, 2, 29, 2, 3, 2, 4637, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 79, 2, 3, 2, 61, 2, 47, 2, 3, 2, 1031, 2, 23, 2, 3, 2, -2, 2, 5, 2, 3, 2, 7, 2, 307, 2, 3, 2, 5, 2, 3067, 2, 3, 2, 19, 2, 7, 2, 3, 2, 29, 2, 17, 2, 3, 2, 577, 2, 5, 2, 3, 2, 2521, 2, 103, 2, 3, 2, 5, 2, 359, 2, 3, 2, 7, 2, 383, 2, 3, 2, 13, 2, 19, 2, 3, 2, 17, 2, 5, 2, 3, 2, 59, 2, 31, 2, 3, 2, 5, 2, 1427, 2, 3, 2, 4621, 2, 13, 2, 3, 2, 47, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 619, 2, -2, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 61, 2, 3, 2, 67]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case55 : (a 55).Prime :=
  fromWitness (seen := seen35) decoded35 55 2448447427 2448447433 134664608797
    (5) (59) (5)
    [2, 0, 2, 59, 2]
    [2, 3, 2, 14009, 2, 7, 2, 3, 2, 5, 2, 10343, 2, 3, 2, 97, 2, 17, 2, 3, 2, 11, 2, -2, 2, 3, 2, 61, 2, 5, 2, 3, 2, 7, 2, 89, 2, 3, 2, 5, 2, 41, 2, 3, 2, 149, 2, 7, 2, 3, 2, 17, 2, 29, 2, 3, 2, 4423, 2, 5, 2, 3, 2, -2, 2, 11, 2, 3, 2, 5, 2, 389, 2, 3, 2, 7, 2, 19, 2, 3, 2, -2, 2, 43, 2, 3, 2, 11, 2, 5, 2, 3, 2, -2, 2, -2, 2, 3, 2, 5, 2, 59, 2, 3, 2, 647, 2, -2, 2, 3, 2, 29, 2, 509, 2, 3, 2, 7, 2, 5, 2, 3, 2, 23, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 79, 2, 31, 2, 3, 2, 991, 2, 37, 2, 3, 2, 47, 2, 5, 2, 3, 2, 11, 2, 21799, 2, 3, 2, 5, 2, 317, 2, 3, 2, -2, 2, -2, 2, 3, 2, 101, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 53, 2, 839, 2, 3, 2, 5, 2, 19, 2, 3, 2, -2, 2, 11, 2, 3, 2, 7, 2, 13, 2, 3, 2, 2129, 2, 5, 2, 3, 2, 89, 2, 7, 2, 3, 2, 5, 2, 17, 2, 3, 2, 67, 2, 29, 2, 3, 2, 2293, 2, 2089, 2, 3, 2, 281, 2, 5, 2, 3, 2, 7, 2, 1433, 2, 3, 2, 5, 2, 13913, 2, 3, 2, 13, 2, 7, 2, 3, 2, 23, 2, 11, 2, 3, 2, 19, 2, 5, 2, 3, 2, 4937, 2, 887, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 41, 2, 3, 2, 37, 2, 79, 2, 3, 2, -2, 2, 5, 2, 3, 2, 26669, 2, 19, 2, 3, 2, 5, 2]
    [2, 0, 2, 71, 2, 131, 2, 3, 2, 16871, 2, 17, 2, 3, 2, 7, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case56 : (a 56).Prime :=
  fromWitness (seen := seen35) decoded35 56 38646549731 38646549737 2164206785267
    (3) (3) (3)
    [2, 0, 2, 3, 2]
    [47, 2, 17, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 73, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, -2, 2, 3, 2, -2, 2, 5153, 2, 3, 2, 17, 2, 5, 2, 3, 2, 23, 2, 41, 2, 3, 2, 5, 2, 13, 2, 3, 2, 5081, 2, 11, 2, 3, 2, 19, 2, 7, 2, 3, 2, 2281, 2, 5, 2, 3, 2, -2, 2, 131, 2, 3, 2, 5, 2, 29, 2, 3, 2, 10069, 2, 691, 2, 3, 2, 7, 2, 22079, 2, 3, 2, 22541, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 59, 2, 3, 2, 101, 2, -2, 2, 3, 2, 467, 2, 11, 2, 3, 2, 41, 2, 5, 2, 3, 2, 7, 2, 23, 2, 3, 2, 5, 2, -2, 2, 3, 2, 11, 2, 7, 2, 3, 2, 271, 2, 2447, 2, 3, 2, 43, 2, 5, 2, 3, 2, 2473, 2, 37, 2, 3, 2, 5, 2, 1553, 2, 3, 2, 7, 2, 2521, 2, 3, 2, 13, 2, -2, 2, 3, 2, -2, 2, 5, 2, 3, 2, 619, 2, 31, 2, 3, 2, 5, 2, 8893, 2, 3, 2, 5393, 2, 13, 2, 3, 2, 11, 2, 19, 2, 3, 2, 7, 2, 5, 2, 3, 2, 107, 2, 3319, 2, 3, 2, 5, 2, 7, 2, 3, 2, 311, 2, -2, 2, 3, 2, 17, 2, 43, 2, 3, 2, 103, 2, 5, 2, 3, 2, 109, 2, 11, 2, 3, 2, 5, 2, 71, 2, 3, 2, 593, 2, 67, 2, 3, 2, 191, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 47, 2, 13, 2, 3, 2, 5, 2, 41, 2, 3, 2, 661, 2, 1367, 2, 3, 2, 7, 2, -2, 2, 3, 2, 73, 2, 5, 2, 3, 2, 29, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 631, 2, 19, 2, 3, 2]
    [2, 0, 2, 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case57 : (a 57).Prime :=
  fromWitness (seen := seen35) decoded35 57 1530557381 1530557387 87241771051
    (3) (3) (31)
    [2, 0, 2, 3, 2]
    [2, -2, 2, 7, 2, 3, 2, 5, 2, 43, 2, 3, 2, 487, 2, 13, 2, 3, 2, 11, 2, 17, 2, 3, 2, 61, 2, 5, 2, 3, 2, 7, 2, 257, 2, 3, 2, 5, 2, 277, 2, 3, 2, 9277, 2, 7, 2, 3, 2, 29, 2, 223, 2, 3, 2, 17, 2, 5, 2, 3, 2, 59, 2, 11, 2, 3, 2, 5, 2, 23, 2, 3, 2, 7, 2, 19, 2, 3, 2, 113, 2, -2, 2, 3, 2, 11, 2, 5, 2, 3, 2, 101, 2, 13, 2, 3, 2, 5, 2, 1609, 2, 3, 2, 139, 2, 73, 2, 3, 2, 79, 2, 41, 2, 3, 2, 7, 2, 5, 2, 3, 2, 137, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 379, 2, 587, 2, 3, 2, -2, 2, 83, 2, 3, 2, 13, 2, 5, 2, 3, 2, 11, 2, 107, 2, 3, 2, 5, 2, 47, 2, 3, 2, -2, 2, 29, 2, 3, 2, -2, 2, 7, 2, 3, 2, 193, 2, 5, 2, 3, 2, 43, 2, -2, 2, 3, 2, 5, 2, 19, 2, 3, 2, 41, 2, 11, 2, 3, 2, 7, 2, 269, 2, 3, 2, -2, 2, 5, 2, 3, 2, 349, 2, 7, 2, 3, 2, 5, 2, 37, 2, 3, 2, 13, 2, 17, 2, 3, 2, 283, 2, 5381, 2, 3, 2, 1069, 2, 5, 2, 3, 2, 7, 2, 2017, 2, 3, 2, 5, 2, 13, 2, 3, 2, 23, 2, 7, 2, 3, 2, 17, 2, 11, 2, 3, 2, 19, 2, 5, 2, 3, 2, 11261, 2, 2381, 2, 3, 2, 5, 2, 97, 2, 3, 2, 7, 2, 53, 2, 3, 2, 163, 2, 191, 2, 3, 2, -2, 2, 5, 2, 3, 2, 13, 2, 19, 2, 3, 2, 5, 2, 251, 2, 3, 2, 5653, 2, 127, 2, 3, 2, 1487, 2, 313, 2, 3, 2, 7, 2, 5, 2, 3, 2, 31, 2]
    [2, 0, 2, 5, 2, 7, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case58 : (a 58).Prime :=
  fromWitness (seen := seen35) decoded35 58 582512540887 582512540891 33785727371453
    (5) (3) (3)
    [2, 0, 2]
    [-2, 2, 367, 2, 3, 2]
    [2, 0, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, -2, 2, 3, 2, -2, 2, 7, 2, 3, 2, 9547, 2, 61, 2, 3, 2, 73, 2, 5, 2, 3, 2, 37, 2, 103, 2, 3, 2, 5, 2, 283, 2, 3, 2, 7, 2, 131, 2, 3, 2, 757, 2, -2, 2, 3, 2, 13, 2, 5, 2, 3, 2, 149, 2, 23, 2, 3, 2, 5, 2, 1259, 2, 3, 2, 19, 2, 29, 2, 3, 2, -2, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 457, 2, 3469, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 17, 2, 3, 2, 23, 2, 19, 2, 3, 2, 173, 2, 5, 2, 3, 2, 18523, 2, 211, 2, 3, 2, 5, 2, 31, 2, 3, 2, 13, 2, 53, 2, 3, 2, 17, 2, 7, 2, 3, 2, 71, 2, 5, 2, 3, 2, 461, 2, 1153, 2, 3, 2, 5, 2, 13, 2, 3, 2, -2, 2, 229, 2, 3, 2, 7, 2, 73, 2, 3, 2, -2, 2, 5, 2, 3, 2, 163, 2, 7, 2, 3, 2, 5, 2, -2, 2, 3, 2, 157, 2, 97, 2, 3, 2, 1999, 2, 23, 2, 3, 2, 5417, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 43]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case59 : (a 59).Prime :=
  fromWitness (seen := seen35) decoded35 59 75289998733 75289998743 4442109925787
    (-2) (3) (3)
    [2, 0, 2, 29, 2, 499, 2, 3, 2]
    [2, 673, 2, 3, 2, 7, 2, 5, 2, 3, 2, 37, 2, 401, 2, 3, 2, 5, 2, 7, 2, 3, 2, -2, 2, -2, 2, 3, 2, 379, 2, 13, 2, 3, 2, 239, 2, 5, 2, 3, 2, 23, 2, -2, 2, 3, 2, 5, 2, 11, 2, 3, 2, 53, 2, 109, 2, 3, 2, 461, 2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 11, 2, -2, 2, 3, 2, 5, 2, 311, 2, 3, 2, 13, 2, 37, 2, 3, 2, 7, 2, 6607, 2, 3, 2, 137, 2, 5, 2, 3, 2, 283, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 41, 2, 11, 2, 3, 2, 29, 2, 421, 2, 3, 2, 1693, 2, 5, 2, 3, 2, 7, 2, 23, 2, 3, 2, 5, 2, 103, 2, 3, 2, 31, 2, 7, 2, 3, 2, -2, 2, 17, 2, 3, 2, 953, 2, 5, 2, 3, 2, 13, 2, -2, 2, 3, 2, 5, 2, 71, 2, 3, 2, 7, 2, 1163, 2, 3, 2, 19, 2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 47, 2, 43, 2, 3, 2, 5, 2, 67, 2, 3, 2, 11, 2, 31, 2, 3, 2, 139, 2, 2879, 2, 3, 2, 7, 2, 5, 2, 3, 2, 389, 2, 617, 2, 3, 2, 5, 2, 7, 2, 3, 2, 37, 2, 29, 2, 3, 2, 13, 2, 1367, 2, 3, 2, 179, 2, 5, 2, 3, 2, 397, 2, 17, 2, 3, 2, 5, 2, 1873, 2, 3, 2, 1187, 2, 13, 2, 3, 2, 11, 2, 7, 2, 3, 2, -2, 2, 5, 2, 3, 2, 61, 2, 107, 2, 3, 2, 5, 2, 383, 2, 3, 2, 19, 2, -2, 2, 3, 2, 7, 2, -2, 2, 3, 2, 367, 2, 5, 2, 3, 2, 71, 2, 7, 2, 3, 2, 5, 2, 4373, 2, 3, 2, 557, 2, 223, 2, 3, 2, 31, 2, 19, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 293, 2, 3, 2, 59, 2, 7, 2, 3, 2, 41, 2, 4967, 2, 3, 2, 43, 2, 5, 2, 3, 2, 53, 2, -2, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 17443, 2, 3, 2, 17, 2, 31, 2, 3, 2, 13, 2, 5, 2, 3, 2, 11, 2, 61, 2, 3, 2, 5, 2, 23, 2, 3, 2, 2543, 2, 613, 2, 3, 2, 337, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 163, 2, 2087, 2, 3, 2, 5, 2, 7, 2, 3, 2, 113, 2, 11, 2, 3, 2, -2, 2, 43, 2, 3, 2, 23, 2, 5, 2, 3, 2, 1091, 2, 167, 2, 3, 2, 5, 2, 5323, 2, 3, 2, 13, 2, 2647, 2, 3, 2, 2473, 2, 7, 2, 3, 2, -2, 2, 5, 2, 3, 2, 17, 2, 4421, 2, 3, 2, 5, 2, 13, 2, 3, 2, 173, 2, 197, 2, 3, 2, 7, 2, 11, 2, 3, 2, 31, 2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2, 37, 2, 3, 2, 11, 2, 821, 2, 3, 2]
    [2, 0, 2, 0, 2, 79, 2, 5, 2, 3, 2, 7, 2, 1879, 2, 3, 2, 5, 2, 17, 2, 3, 2, 227, 2, 7, 2, 3, 2, -2, 2, 19681, 2, 3, 2, -2, 2, 5, 2, 3, 2, 12601, 2, 29, 2, 3, 2, 5, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case60 : (a 60).Prime :=
  fromWitness (seen := seen35) decoded35 60 312168096771527 312168096771533 18730085806291931
    (3) (3) (3)
    [2, 0, 2, 3, 2]
    [149, 2, 3, 2, 5, 2, 6011, 2, 3, 2, 131, 2, 79, 2, 3, 2, 19, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, -2, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 409, 2, 419, 2, 3, 2, -2, 2, 29, 2, 3, 2, 11, 2, 5, 2, 3, 2, 239, 2, 263, 2, 3, 2, 5, 2, -2, 2, 3, 2, 13, 2, 23, 2, 3, 2, 37, 2, 7, 2, 3, 2, -2, 2, 5, 2, 3, 2, 17, 2, 73, 2, 3, 2, 5, 2, 11, 2, 3, 2, 31, 2, 499, 2, 3, 2, 7, 2, 61, 2, 3, 2, 331, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 41, 2, 3, 2, 19, 2, 3187, 2, 3, 2, 1423, 2, 71, 2, 3, 2, 109, 2, 5, 2, 3, 2, 7, 2, 37, 2, 3, 2, 5, 2, 17, 2, 3, 2, -2, 2, 7, 2, 3, 2, 137, 2, 19, 2, 3, 2, -2, 2, 5, 2, 3, 2, 2659, 2, 101, 2, 3, 2, 5, 2, 59, 2, 3, 2, 7, 2, 2347, 2, 3, 2, 6353, 2, 1033, 2, 3, 2, -2, 2, 5, 2, 3, 2, 41, 2, 23, 2, 3, 2, 5, 2, -2, 2, 3, 2, 653, 2, 29, 2, 3, 2, 13, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 613, 2, 197, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 13, 2, 3, 2, 23, 2, 17, 2, 3, 2, 1601, 2, 5, 2, 3, 2, -2, 2, 7229, 2, 3, 2, 5, 2, 8147, 2, 3, 2, 29, 2, 19, 2, 3, 2, 31, 2, 7, 2, 3, 2, 17, 2, 5, 2, 3, 2, 37, 2, -2, 2, 3, 2, 5, 2, 1231, 2, 3, 2]
    [2, 0, 2, 0, 2, 7, 2, 347, 2, 3, 2, 89, 2, 5, 2, 3, 2, 79, 2, 7, 2, 3, 2, 5, 2, 43, 2, 3, 2, 113, 2, 7577, 2, 3, 2, 857, 2, 23, 2, 3, 2, 47, 2, 5, 2, 3, 2, 7]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case61 : (a 61).Prime :=
  fromWitness (seen := seen35) decoded35 61 175850897 175850903 10726905041
    (3) (3) (3)
    [2, 0, 2, 3, 2]
    [2, 631, 2, 3, 2, 1453, 2, 5, 2, 3, 2, 7243, 2, 283, 2, 3, 2, 5, 2, 53, 2, 3, 2, 7, 2, 29, 2, 3, 2, 13, 2, 11, 2, 3, 2, 257, 2, 5, 2, 3, 2, 97, 2, 9733, 2, 3, 2, 5, 2, 773, 2, 3, 2, 11, 2, 13, 2, 3, 2, 613, 2, 1523, 2, 3, 2, 7, 2, 5, 2, 3, 2, 653, 2, 229, 2, 3, 2, 5, 2, 7, 2, 3, 2, 29, 2, 19, 2, 3, 2, -2, 2, 769, 2, 3, 2, 12637, 2, 5, 2, 3, 2, 67, 2, 103, 2, 3, 2, 5, 2, 5573, 2, 3, 2, 12043, 2, 239, 2, 3, 2, 11, 2, 7, 2, 3, 2, 53, 2, 5, 2, 3, 2, 557, 2, 13, 2, 3, 2, 5, 2, 71, 2, 3, 2, 2729, 2, 6247, 2, 3, 2, 7, 2, 89, 2, 3, 2, 59, 2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2, 967, 2, 47, 2, 3, 2, 179, 2, 389, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 19979, 2, 3, 2, 5, 2, 19, 2, 3, 2, 31, 2, 7, 2, 3, 2, 7283, 2, 13, 2, 3, 2, 23, 2, 5, 2, 3, 2, 241, 2, 1987, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 17, 2, 3, 2, 12037, 2, 281, 2, 3, 2, 173, 2, 5, 2, 3, 2, 11, 2, 12413, 2, 3, 2, 5, 2, 83, 2, 3, 2, 13, 2, 31, 2, 3, 2, 17, 2, 41, 2, 3, 2, 7, 2, 5, 2, 3, 2, 71, 2, 43, 2, 3, 2, 5, 2, 7, 2, 3, 2, 2297, 2, 11, 2, 3, 2, 17539, 2, 113, 2, 3, 2, 1301, 2, 5, 2, 3, 2, 1459, 2, 19, 2, 3, 2, 5, 2, 347, 2, 3, 2]
    [2, 0, 2, 3, 2, 89, 2, 7, 2, 3, 2, 277, 2, 5, 2, 3, 2, 13, 2, 37, 2, 3, 2, 5, 2, 193, 2, 3, 2, 23, 2, -2, 2, 3, 2, 7, 2, 11, 2, 3, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case62 : (a 62).Prime :=
  fromWitness (seen := seen35) decoded35 62 687945457 687945463 42652618343
    (5) (7) (3)
    [2, 0, 2, 7, 2]
    [3, 2, 7, 2, 73, 2, 3, 2]
    [2, 0, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 8663, 2, 3, 2, -2, 2, 733, 2, 3, 2, 17, 2, 19, 2, 3, 2, 103, 2, 5, 2, 3, 2, 7, 2, 223, 2, 3, 2, 5, 2, 23, 2, 3, 2, 739, 2, 7, 2, 3, 2, 137, 2, 15991, 2, 3, 2, 127, 2, 5, 2, 3, 2, 1321, 2, 13, 2, 3, 2, 5, 2, 131, 2, 3, 2, 7, 2, 1777, 2, 3, 2, 31, 2, 23143, 2, 3, 2, 23, 2, 5, 2, 3, 2, 193, 2, 1051, 2, 3, 2, 5, 2, 41, 2, 3, 2, 827, 2, 101, 2, 3, 2, -2, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2, 3671, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 19, 2, 3, 2, 47, 2, 13, 2, 3, 2, 421, 2, 5, 2, 3, 2, 317, 2, 37, 2, 3, 2, 5, 2, 683, 2, 3, 2, 53, 2, 113, 2, 3, 2, 1669, 2, 7, 2, 3, 2, 43, 2, 5, 2, 3, 2, 41, 2, 3187, 2, 3, 2, 5, 2, 17, 2, 3, 2, 13, 2, 109, 2, 3, 2, 7, 2, 67, 2, 3, 2, 3391, 2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 17, 2, 487, 2, 3, 2, 307, 2, 29, 2, 3, 2, 7349, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 19, 2, 3, 2, 59, 2, 7, 2, 3, 2, 491, 2, 43, 2, 3, 2, 11, 2, 5, 2, 3, 2, 13, 2, 743, 2, 3, 2, 5, 2, -2, 2, 3, 2, 7, 2, 199, 2, 3, 2, 29, 2, 17, 2, 3, 2, 349, 2, 5, 2, 3, 2, 37, 2, -2, 2, 3, 2, 5, 2, 11, 2, 3, 2, 283, 2, 23, 2, 3, 2, 9643, 2, 433, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 1613, 2, 3, 2, 5, 2, 7, 2, 3, 2, 2857, 2, 41, 2, 3, 2, 13, 2, 983, 2, 3, 2, 5701, 2, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case63 : (a 63).Prime :=
  fromWitness (seen := seen35) decoded35 63 2137533467 2137533473 134664608797
    (3) (3) (5)
    [2, 0, 2, 3, 2]
    [2, 29, 2, 5, 2, 3, 2, 13, 2, 307, 2, 3, 2, 5, 2, 31, 2, 3, 2, 11, 2, 67, 2, 3, 2, -2, 2, 7, 2, 3, 2, 523, 2, 5, 2, 3, 2, 283, 2, -2, 2, 3, 2, 5, 2, 167, 2, 3, 2, 23, 2, 349, 2, 3, 2, 7, 2, 353, 2, 3, 2, 43, 2, 5, 2, 3, 2, 14009, 2, 7, 2, 3, 2, 5, 2, 10343, 2, 3, 2, 97, 2, 17, 2, 3, 2, 11, 2, -2, 2, 3, 2, 61, 2, 5, 2, 3, 2, 7, 2, 89, 2, 3, 2, 5, 2, 41, 2, 3, 2, 149, 2, 7, 2, 3, 2, 17, 2, 29, 2, 3, 2, 4423, 2, 5, 2, 3, 2, -2, 2, 11, 2, 3, 2, 5, 2, 389, 2, 3, 2, 7, 2, 19, 2, 3, 2, -2, 2, 43, 2, 3, 2, 11, 2, 5, 2, 3, 2, -2, 2, -2, 2, 3, 2, 5, 2, 59, 2, 3, 2, 647, 2, -2, 2, 3, 2, 29, 2, 509, 2, 3, 2, 7, 2, 5, 2, 3, 2, 23, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 79, 2, 31, 2, 3, 2, 991, 2, 37, 2, 3, 2, 47, 2, 5, 2, 3, 2, 11, 2, 21799, 2, 3, 2, 5, 2, 317, 2, 3, 2, -2, 2, -2, 2, 3, 2, 101, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 53, 2, 839, 2, 3, 2, 5, 2, 19, 2, 3, 2, -2, 2, 11, 2, 3, 2, 7, 2, 13, 2, 3, 2, 2129, 2, 5, 2, 3, 2, 89, 2, 7, 2, 3, 2, 5, 2, 17, 2, 3, 2, 67, 2, 29, 2, 3, 2, 2293, 2, 2089, 2, 3, 2, 281, 2, 5, 2, 3, 2, 7, 2, 1433, 2, 3, 2, 5, 2, 13913, 2, 3, 2, 13, 2, 7, 2, 3, 2, 23, 2, 11, 2, 3, 2, 19, 2, 5, 2, 3, 2, 4937, 2, 887, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 41, 2, 3, 2, 37, 2, 79, 2, 3, 2, -2, 2, 5, 2, 3, 2, 26669, 2, 19, 2, 3, 2, 5, 2]
    [2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case64 : (a 64).Prime :=
  fromWitness (seen := seen35) decoded35 64 1736143694797 1736143694801 111113196467011
    (5) (3) (11)
    [2, 0, 2]
    [11, 2]
    [2, 0, 2, 5, 2, 71, 2, 3, 2, 7, 2, -2, 2, 3, 2, 241, 2, -2, 2, 3, 2, 131, 2, 5, 2, 3, 2, 13, 2, 349, 2, 3, 2, 5, 2, 419, 2, 3, 2, 41, 2, 11, 2, 3, 2, 1471, 2, 109, 2, 3, 2, 7, 2, 5, 2, 3, 2, 19, 2, -2, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2, 2417, 2, 3, 2, 883, 2, 17, 2, 3, 2, 73, 2, 5, 2, 3, 2, 31, 2, 83, 2, 3, 2, 5, 2, 19, 2, 3, 2, 191, 2, 167, 2, 3, 2, 13, 2, 7, 2, 3, 2, 17, 2, 5, 2, 3, 2, 617, 2, 43, 2, 3, 2, 5, 2, 293, 2, 3, 2, 11, 2, 13, 2, 3, 2, 7, 2, 37, 2, 3, 2, 431, 2, 5, 2, 3, 2, 71, 2, 7, 2, 3, 2, 5, 2, -2, 2, 3, 2, -2, 2, 23, 2, 3, 2, 173, 2, 29, 2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 5, 2, -2, 2, 3, 2, 1753, 2, 7, 2, 3, 2, 11, 2, 677, 2, 3, 2, -2, 2, 5, 2, 3, 2, 23, 2, 13, 2, 3, 2, 5, 2, 79, 2, 3, 2, 7, 2, -2, 2, 3, 2, 29, 2, 73, 2, 3, 2, 29327, 2, 5, 2, 3, 2, 211, 2, 11, 2, 3, 2, 5, 2, 337, 2, 3, 2, 9181, 2, 149]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case65 : (a 65).Prime :=
  fromWitness (seen := seen35) decoded35 65 165029303 165029309 10726905041
    (3) (3) (3)
    [2, 0, 2, 3, 2]
    [2, 3, 2, 7, 2, 149, 2, 3, 2, 5, 2, 6269, 2, 3, 2, 617, 2, 7, 2, 3, 2, 61, 2, 631, 2, 3, 2, 1453, 2, 5, 2, 3, 2, 7243, 2, 283, 2, 3, 2, 5, 2, 53, 2, 3, 2, 7, 2, 29, 2, 3, 2, 13, 2, 11, 2, 3, 2, 257, 2, 5, 2, 3, 2, 97, 2, 9733, 2, 3, 2, 5, 2, 773, 2, 3, 2, 11, 2, 13, 2, 3, 2, 613, 2, 1523, 2, 3, 2, 7, 2, 5, 2, 3, 2, 653, 2, 229, 2, 3, 2, 5, 2, 7, 2, 3, 2, 29, 2, 19, 2, 3, 2, -2, 2, 769, 2, 3, 2, 12637, 2, 5, 2, 3, 2, 67, 2, 103, 2, 3, 2, 5, 2, 5573, 2, 3, 2, 12043, 2, 239, 2, 3, 2, 11, 2, 7, 2, 3, 2, 53, 2, 5, 2, 3, 2, 557, 2, 13, 2, 3, 2, 5, 2, 71, 2, 3, 2, 2729, 2, 6247, 2, 3, 2, 7, 2, 89, 2, 3, 2, 59, 2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2, 967, 2, 47, 2, 3, 2, 179, 2, 389, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 19979, 2, 3, 2, 5, 2, 19, 2, 3, 2, 31, 2, 7, 2, 3, 2, 7283, 2, 13, 2, 3, 2, 23, 2, 5, 2, 3, 2, 241, 2, 1987, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 17, 2, 3, 2, 12037, 2, 281, 2, 3, 2, 173, 2, 5, 2, 3, 2, 11, 2, 12413, 2, 3, 2, 5, 2, 83, 2, 3, 2, 13, 2, 31, 2, 3, 2, 17, 2, 41, 2, 3, 2, 7, 2, 5, 2, 3, 2, 71, 2, 43, 2, 3, 2, 5, 2, 7, 2, 3, 2, 2297, 2, 11, 2, 3, 2, 17539, 2, 113, 2, 3, 2, 1301, 2, 5, 2, 3, 2, 1459, 2, 19, 2, 3, 2, 5, 2, 347, 2, 3, 2]
    [2, 0, 2, 3, 2, 89, 2, 7, 2, 3, 2, 277, 2, 5, 2, 3, 2, 13, 2, 37, 2, 3, 2, 5, 2, 193, 2, 3, 2, 23, 2, -2, 2, 3, 2, 7, 2, 11, 2, 3, 2, 61, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case66 : (a 66).Prime :=
  fromWitness (seen := seen35) decoded35 66 167915061607 167915061617 11082394066097
    (5) (3) (3)
    [2, 0, 2, 11, 2, 13, 2, 3, 2]
    [359, 2, 3, 2, 61, 2, 47, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 31, 2, 3, 2, 1657, 2, 7, 2, 3, 2]
    [2, 0, 2, 3, 2, 21317, 2, 5, 2, 3, 2, 29, 2, 173, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 19, 2, 3, 2, 1193, 2, -2, 2, 3, 2, 13, 2, 5, 2, 3, 2, 11, 2, 23, 2, 3, 2, 5, 2, -2, 2, 3, 2, 17, 2, 67, 2, 3, 2, 199, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 293, 2, 601, 2, 3, 2, 5, 2, 7, 2, 3, 2, 127, 2, 11, 2, 3, 2, 23, 2, 61, 2, 3, 2, -2, 2, 5, 2, 3, 2, 19, 2, 6217, 2, 3, 2, 5, 2, 7541, 2, 3, 2, 13, 2, 109, 2, 3, 2, 59, 2, 7, 2, 3, 2, 101, 2, 5, 2, 3, 2, -2, 2, 503, 2, 3, 2, 5, 2, 13, 2, 3, 2, 71, 2, 97, 2, 3, 2, 7, 2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 41, 2, 7, 2, 3, 2, 5, 2, 4663, 2, 3, 2, 11, 2, 31, 2, 3, 2, 13997, 2, 23, 2, 3, 2, 29, 2, 5, 2, 3, 2, 7, 2, 719, 2, 3, 2, 5, 2, 131, 2, 3, 2, 2351, 2, 7, 2, 3, 2, 1621, 2, 9739, 2, 3, 2, 19, 2, 5, 2, 3, 2, 181, 2, 17, 2, 3, 2, 5, 2, 179, 2, 3, 2, 7, 2, -2, 2, 3, 2, 11, 2, -2, 2, 3, 2, -2, 2, 5, 2, 3, 2, 113, 2, 19, 2, 3, 2, 5, 2, 269, 2, 3, 2, 53, 2, -2, 2, 3, 2, 13, 2, 1559, 2, 3, 2, 7, 2, 5, 2, 3, 2, -2, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 83, 2, 13, 2, 3, 2, 31, 2, 29, 2, 3, 2, 11, 2, 5, 2, 3, 2, 37, 2, -2, 2, 3, 2, 5, 2, 23, 2, 3, 2, 67, 2, 17, 2, 3, 2, 19, 2, 7, 2, 3, 2, 61, 2, 5, 2, 3, 2, -2, 2, -2, 2, 3, 2, 5, 2, 11, 2, 3, 2, -2, 2, 59, 2, 3, 2, 7, 2, 31, 2, 3, 2, 23, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 73, 2, 3, 2, 2281, 2, 37, 2, 3, 2, 1811, 2, 389, 2, 3, 2, -2, 2, 5, 2, 3, 2, 7, 2, 331, 2, 3, 2, 5, 2, 1373, 2, 3, 2, -2, 2, 7, 2, 3, 2, 223, 2, 1237, 2, 3, 2, 13, 2, 5, 2, 3, 2, 10957, 2, -2, 2, 3, 2, 5, 2, -2, 2, 3, 2, 7, 2, 2243, 2, 3, 2, 13063, 2, 13, 2, 3, 2, 43, 2, 5, 2, 3, 2, 17, 2, 107, 2, 3, 2, 5, 2, 1061, 2, 3, 2, 59, 2, 29, 2, 3, 2, -2, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 239, 2, -2, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 2441, 2, 3, 2, 7127, 2, -2, 2, 3, 2, 1993, 2, 5, 2, 3, 2, 541, 2, -2, 2, 3, 2, 5, 2, 13, 2, 3, 2, 29, 2, 47, 2, 3, 2, -2, 2, 7, 2, 3, 2, 487, 2, 5, 2, 3, 2, 109, 2, -2, 2, 3, 2, 5, 2, 1549, 2, 3, 2, 17, 2, 139, 2, 3, 2, 7, 2, 41, 2, 3, 2, -2, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, -2, 2, 3, 2, -2, 2, 19, 2, 3, 2, 19577, 2, -2, 2, 3, 2, 19403, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 6823, 2, 3, 2, 79]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case67 : (a 67).Prime :=
  fromWitness (seen := seen35) decoded35 67 6511537 6511541 436273009
    (5) (3) (941)
    [2, 0, 2]
    [2, 3, 2, 83, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 79, 2, 3, 2, 5939, 2, 19, 2, 3, 2, 941, 2]
    [2, 0, 2, 11, 2, 5, 2, 3, 2, 7, 2, 5903, 2, 3, 2, 5, 2, 2089, 2, 3, 2, 37, 2, 7, 2, 3, 2, 61, 2, 23, 2, 3, 2, 149, 2, 5, 2, 3, 2, 16231, 2, 53, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 2251, 2, 3, 2, 127, 2, 1747, 2, 3, 2, 199, 2, 5, 2, 3, 2, 11, 2, 59, 2, 3, 2, 5, 2, 41, 2, 3, 2, 17, 2, 4507, 2, 3, 2, 13, 2, 131, 2, 3, 2, 7, 2, 5, 2, 3, 2, 373, 2, 4789, 2, 3, 2, 5, 2, 7, 2, 3, 2, 571, 2, 11, 2, 3, 2, 2671, 2, 29, 2, 3, 2, 107, 2, 5, 2, 3, 2, 2207, 2, 43, 2, 3, 2, 5, 2, 1123, 2, 3, 2, 9283, 2, 9257, 2, 3, 2, 53, 2, 7, 2, 3, 2, 401, 2, 5, 2, 3, 2, 41, 2, 1567, 2, 3, 2, 5, 2, 23, 2, 3, 2, 1607, 2, 2447, 2, 3, 2, 7, 2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 31, 2, 7, 2, 3, 2, 5, 2, 6367, 2, 3, 2, 11, 2, 971, 2, 3, 2, 1583, 2, 193, 2, 3, 2, 23, 2, 5, 2, 3, 2, 7, 2, 19, 2, 3, 2, 5, 2, 101, 2, 3, 2, 13411, 2, 7, 2, 3, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case68 : (a 68).Prime :=
  fromWitness (seen := seen35) decoded35 68 2650957123 2650957129 180265084403
    (19) (7) (3)
    [2, 0, 2, 7, 2]
    [3, 2, 59, 2, 47, 2, 3, 2, 11, 2, 5, 2, 3, 2, -2, 2, 17, 2, 3, 2, 5, 2, -2, 2, 3, 2, 7, 2, 449, 2, 3, 2, 29, 2, 19, 2, 3, 2]
    [2, 0, 2, 3, 2, 3673, 2, 809, 2, 3, 2, 5, 2, 11, 2, 3, 2, 71, 2, 211, 2, 3, 2, 1889, 2, 139, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 283, 2, 103, 2, 3, 2, 41, 2, 61, 2, 3, 2, 47, 2, 5, 2, 3, 2, 179, 2, 25643, 2, 3, 2, 5, 2, 53, 2, 3, 2, 43, 2, 11, 2, 3, 2, 23, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 2333, 2, 97, 2, 3, 2, 5, 2, 37, 2, 3, 2, 383, 2, 19, 2, 3, 2, 7, 2, 13, 2, 3, 2, 457, 2, 5, 2, 3, 2, -2, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2, 853, 2, 389, 2, 3, 2, 3257, 2, 11, 2, 3, 2, -2, 2, 5, 2, 3, 2, 7, 2, -2, 2, 3, 2, 5, 2, 43, 2, 3, 2, 11, 2, 7, 2, 3, 2, 2447, 2, 23, 2, 3, 2, 53, 2, 5, 2, 3, 2, 19, 2, -2, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 59, 2, 3, 2, -2, 2, 15737, 2, 3, 2, 797, 2, 5, 2, 3, 2, 17, 2, 41, 2, 3, 2, 5, 2, 19, 2, 3, 2, 9817, 2, 73, 2, 3, 2, 11, 2, 2297, 2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2, 47, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31, 2, 5413, 2, 3, 2, 149, 2, 1571, 2, 3, 2, 5099, 2, 5, 2, 3, 2, 421, 2, 11, 2, 3, 2, 5, 2, 17, 2, 3, 2, 257, 2, 3061, 2, 3, 2, 1741, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 877, 2, -2, 2, 3, 2, 5, 2, 23, 2, 3, 2, 17, 2, 31, 2, 3, 2, 7, 2, 37, 2, 3, 2, 13591, 2, 5, 2, 3, 2, 43, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 67, 2, 13, 2, 3, 2, -2, 2, -2, 2, 3, 2, 23, 2, 5, 2, 3, 2, 7, 2, 4999]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case69 : (a 69).Prime :=
  fromWitness (seen := seen35) decoded35 69 409707030105973 409707030105979 28269785077312447
    (13) (7211) (5)
    [2, 0, 2, 7211, 2]
    [2, 43, 2, 11, 2, 3, 2, 5, 2, 31, 2, 3, 2, 2141, 2, 227, 2, 3, 2, 37, 2, 10391, 2, 3, 2, 7, 2, 5, 2, 3, 2, 199, 2, -2, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 23, 2, 3, 2, 71, 2, -2, 2, 3, 2, 271, 2, 5, 2, 3, 2, 29, 2, 47, 2, 3, 2, 5, 2, 11, 2, 3, 2, 5653, 2, 389, 2, 3, 2, 103, 2, 7, 2, 3, 2, 83, 2, 5, 2, 3, 2, 11, 2, 17, 2, 3, 2, 5, 2, 4649, 2, 3, 2, 479, 2, 19, 2, 3, 2, 7, 2, 719, 2, 3, 2, 821, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 9721, 2, 3, 2, 31, 2, 11, 2, 3, 2, -2, 2, 53, 2, 3, 2, -2, 2, 5, 2, 3, 2, 7, 2, -2, 2, 3, 2, 5, 2, -2, 2, 3, 2, -2, 2, 7, 2, 3, 2, 101, 2, -2, 2, 3, 2, -2, 2, 5, 2, 3, 2, 19, 2, 23, 2, 3, 2, 5, 2, 89, 2, 3, 2, 7, 2, 17, 2, 3, 2, 13, 2, 11, 2, 3, 2, 557, 2, 5, 2, 3, 2, 109, 2, -2, 2, 3, 2, 5, 2, 19, 2, 3, 2, 11, 2, 13, 2, 3, 2, 17, 2, -2, 2, 3, 2, 7, 2, 5, 2, 3, 2, 37, 2, 73, 2, 3, 2, 5, 2, 7, 2, 3, 2, 4027, 2, 461, 2, 3, 2, 43, 2, -2, 2, 3, 2, 457, 2, 5, 2, 3, 2, 107, 2, 4519, 2, 3, 2, 5, 2, 193, 2, 3, 2, 41, 2, 103, 2, 3, 2, 11, 2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, -2, 2, 13, 2, 3, 2, 5, 2]
    [2, 0, 2, 151, 2, 37, 2, 3, 2, 7, 2, 23, 2, 3, 2, 1171, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, -2, 2, 3, 2, -2, 2, 43, 2, 3, 2, 1699, 2, 29, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 229, 2, 3, 2, 5, 2, -2, 2, 3, 2, 97, 2, 7, 2, 3, 2, -2, 2, 13, 2, 3, 2, 13099, 2, 5, 2, 3, 2, 197, 2, 137, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 4801, 2, 3, 2, 19, 2, 223, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case70 : (a 70).Prime :=
  fromWitness (seen := seen35) decoded35 70 188667600666893 188667600666901 13206732046682519
    (3) (467) (3)
    [2, 0, 2, 3, 2, 467, 2]
    [3, 2, -2, 2, 5, 2, 3, 2]
    [2, 0, 2, 3, 2, 5, 2, -2, 2, 3, 2, 7, 2, 173, 2, 3, 2, 11, 2, 977, 2, 3, 2, 67, 2, 5, 2, 3, 2, 29, 2, 13, 2, 3, 2, 5, 2, 809, 2, 3, 2, -2, 2, 619, 2, 3, 2, 109, 2, -2, 2, 3, 2, 7, 2, 5, 2, 3, 2, -2, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 79, 2, 17, 2, 3, 2, 61, 2, 23, 2, 3, 2, 11, 2, 5, 2, 3, 2, 379, 2, -2, 2, 3, 2, 5, 2, 1619, 2, 3, 2, 1117, 2, 19, 2, 3, 2, 17, 2, 7, 2, 3, 2, -2, 2, 5, 2, 3, 2, 139, 2, 181, 2, 3, 2, 5, 2, 11, 2, 3, 2, -2, 2, 769, 2, 3, 2, 7, 2, 179, 2, 3, 2, 229, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 67, 2, 3, 2, 13, 2, 47, 2, 3, 2, 233, 2, 31, 2, 3, 2, -2, 2, 5, 2, 3, 2, 7, 2, -2, 2, 3, 2, 5, 2, 13, 2, 3, 2, 431, 2, 7, 2, 3, 2, -2, 2, 61, 2, 3, 2, 29, 2, 5, 2, 3, 2, 17, 2, 307, 2, 3, 2, 5, 2, 19, 2, 3, 2, 7, 2, 73, 2, 3, 2, -2, 2, 79, 2, 3, 2, 83, 2, 5, 2, 3, 2, 13, 2, 43, 2, 3, 2, 5, 2, -2, 2, 3, 2, 103, 2, 227, 2, 3, 2, 47, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 59, 2, 41, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 8297, 2, 3, 2, 349, 2, -2, 2, 3, 2, 19, 2, 5, 2, 3, 2, 631, 2, -2, 2, 3, 2, 5, 2, 199, 2, 3, 2, 17, 2, -2, 2, 3, 2, 13, 2, 7, 2, 3, 2, 149, 2, 5, 2, 3, 2, -2, 2, 19, 2, 3, 2, 5, 2, -2, 2, 3, 2, 113, 2, 13, 2, 3, 2, 7, 2, -2, 2, 3, 2, 41, 2, 5, 2, 3, 2, 173, 2, 7, 2, 3, 2, 5, 2, 659, 2, 3, 2, 131, 2, -2, 2, 3, 2, 29, 2, 17, 2, 3, 2, -2, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 139, 2, 3, 2, 23, 2, 7, 2, 3, 2, 19, 2, 523, 2, 3, 2, 11, 2, 5, 2, 3, 2, -2, 2, 13, 2, 3, 2, 5, 2, 2687, 2, 3, 2, 7, 2, -2, 2, 3, 2, 1601, 2, 22691, 2, 3, 2, 61, 2, 5, 2, 3, 2, 569, 2, 89, 2, 3, 2, 5, 2, 11, 2, 3, 2, 191, 2, 167, 2, 3, 2, 2269, 2, 241, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 571, 2, 23, 2, 3, 2, 179, 2, 13, 2, 3, 2, -2, 2, 5, 2, 3, 2, 709, 2, 1613, 2, 3, 2, 5, 2, 41, 2, 3, 2, 19, 2, 11, 2, 3, 2, 3203, 2, 7, 2, 3, 2, 1471, 2, 5, 2, 3, 2, 23, 2, 31, 2, 3, 2, 5, 2, 877, 2, 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case71 : (a 71).Prime :=
  fromWitness (seen := seen35) decoded35 71 62564928529 62564928533 4442109925787
    (18211) (3) (3)
    [2, 0, 2]
    [2, 7, 2, 3, 2, 5, 2, 4373, 2, 3, 2, 557, 2, 223, 2, 3, 2, 31, 2, 19, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 293, 2, 3, 2, 59, 2, 7, 2, 3, 2, 41, 2, 4967, 2, 3, 2, 43, 2, 5, 2, 3, 2, 53, 2, -2, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 17443, 2, 3, 2, 17, 2, 31, 2, 3, 2, 13, 2, 5, 2, 3, 2, 11, 2, 61, 2, 3, 2, 5, 2, 23, 2, 3, 2, 2543, 2, 613, 2, 3, 2, 337, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 163, 2, 2087, 2, 3, 2, 5, 2, 7, 2, 3, 2, 113, 2, 11, 2, 3, 2, -2, 2, 43, 2, 3, 2, 23, 2, 5, 2, 3, 2, 1091, 2, 167, 2, 3, 2, 5, 2, 5323, 2, 3, 2, 13, 2, 2647, 2, 3, 2, 2473, 2, 7, 2, 3, 2, -2, 2, 5, 2, 3, 2, 17, 2, 4421, 2, 3, 2, 5, 2, 13, 2, 3, 2, 173, 2, 197, 2, 3, 2, 7, 2, 11, 2, 3, 2, 31, 2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2, 37, 2, 3, 2, 11, 2, 821, 2, 3, 2]
    [2, 0, 2, 0, 2, 79, 2, 5, 2, 3, 2, 7, 2, 1879, 2, 3, 2, 5, 2, 17, 2, 3, 2, 227, 2, 7, 2, 3, 2, -2, 2, 19681, 2, 3, 2, -2, 2, 5, 2, 3, 2, 12601, 2, 29, 2, 3, 2, 5, 2, 59, 2, 3, 2, 7, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case72 : (a 72).Prime :=
  fromWitness (seen := seen35) decoded35 72 306936229091 306936229099 22099408495121
    (3) (23) (3)
    [2, 0, 2, 3, 2, 23, 2]
    [13, 2, 3, 2, 89, 2, 11, 2, 3, 2, -2, 2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 5, 2, 61, 2, 3, 2, 11, 2, 7, 2, 3, 2, 19, 2, 59, 2, 3, 2, 23, 2, 5, 2, 3, 2, 101, 2, -2, 2, 3, 2, 5, 2, 79, 2, 3, 2, 7, 2, -2, 2, 3, 2, 947, 2, 43, 2, 3, 2, 14087, 2, 5, 2, 3, 2, 223, 2, 13, 2, 3, 2, 5, 2, 2347, 2, 3, 2, 53, 2, 127, 2, 3, 2, 11, 2, 29, 2, 3, 2, 7, 2, 5, 2, 3, 2, 31, 2, 1847, 2, 3, 2, 5, 2, 7, 2, 3, 2, 28541, 2, 17, 2, 3, 2, 67, 2, 37, 2, 3, 2, 13, 2, 5, 2, 3, 2, 1103, 2, 11, 2, 3, 2, 5, 2, 163, 2, 3, 2, 19, 2, 293, 2, 3, 2, 17, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 557, 2, 31, 2, 3, 2, 5, 2, 113, 2, 3, 2, 23, 2, 47, 2, 3, 2, 7, 2, 19, 2, 3, 2, -2, 2, 5, 2, 3, 2, 181, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 13, 2, 2939, 2, 3, 2, 41, 2, 541, 2, 3, 2, 787, 2, 5, 2, 3, 2, 7, 2, 103, 2, 3, 2, 5, 2, 13, 2, 3, 2, 43, 2, 7, 2, 3, 2, -2, 2, 307, 2, 3, 2, -2, 2, 5, 2, 3, 2, 17, 2, 67, 2, 3, 2, 5, 2, 521, 2, 3, 2, 7, 2, 11, 2, 3, 2, 37, 2, 2543, 2, 3, 2, 8293, 2, 5, 2, 3, 2, 13, 2, 73, 2, 3, 2, 5, 2, 233, 2, 3, 2, 1223, 2, 19, 2, 3, 2, -2, 2, 83, 2, 3, 2, 7, 2, 5, 2, 3, 2, 23, 2, 739, 2, 3, 2, 5, 2, 7, 2, 3, 2, 29, 2, -2, 2, 3, 2, 179, 2, 11, 2, 3, 2, -2, 2, 5, 2, 3, 2, 4349, 2, 37, 2, 3, 2, 5, 2, 31, 2, 3, 2, 11, 2, 89, 2, 3, 2, 13, 2, 7, 2, 3, 2, 79, 2, 5, 2, 3, 2, 19, 2, 41, 2, 3, 2, 5, 2, 613, 2, 3, 2, 197, 2, 13, 2, 3, 2, 7, 2, -2, 2, 3, 2, 113, 2, 5, 2, 3, 2, 53, 2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2, 563, 2, -2, 2, 3, 2, 11, 2, 17, 2, 3, 2, 229, 2, 5, 2, 3, 2, 7, 2, 1439, 2, 3, 2, 5, 2, 29, 2, 3, 2, 131, 2, 7, 2, 3, 2, 23, 2, 5711, 2, 3, 2, 17, 2, 5, 2, 3, 2, 593, 2, 11, 2, 3, 2, 5, 2, -2, 2, 3, 2, 7, 2, 271, 2, 3, 2, 107, 2, -2, 2, 3, 2, 11, 2, 5, 2, 3, 2, 37, 2, 463, 2, 3, 2, 5, 2, 829, 2, 3, 2, 59, 2, 953, 2, 3, 2, 8147, 2, 27239, 2, 3, 2, 7, 2, 5, 2, 3, 2, 67, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 89, 2, 31, 2, 3, 2, 431, 2, 13, 2, 3, 2, 1061, 2, 5, 2, 3, 2, 11, 2, 181, 2, 3, 2, 5, 2, 27743, 2, 3, 2]
    [2, 0, 2, 3, 2, -2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case73 : (a 73).Prime :=
  fromWitness (seen := seen35) decoded35 73 1328074190473 1328074190477 96949415904787
    (7) (3) (5)
    [2, 0, 2]
    [2, 3, 2, 107, 2, 5, 2, 3, 2, 11, 2, 2791, 2, 3, 2, 5, 2, 271, 2, 3, 2, 7, 2, -2, 2, 3, 2, 139, 2, 37, 2, 3, 2, 367, 2, 5, 2, 3, 2, 401, 2, 211, 2, 3, 2, 5, 2, 19, 2, 3, 2, 31, 2, 11, 2, 3, 2, 3583, 2, 17, 2, 3, 2, 7, 2, 5, 2, 3, 2, 59, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 43, 2, 15511, 2, 3, 2, 3041, 2, 23, 2, 3, 2, 17, 2, 5, 2, 3, 2, 83, 2, 6451, 2, 3, 2, 5, 2, 257, 2, 3, 2, 223, 2, 31, 2, 3, 2, 547, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 137, 2, 28837, 2, 3, 2, 5, 2, 563, 2, 3, 2, 11, 2, 10831, 2, 3, 2, 7, 2, 13, 2, 3, 2, 1993, 2, 5, 2, 3, 2, 47, 2, 7, 2, 3, 2, 5, 2, 43, 2, 3, 2, 3833, 2, -2, 2, 3, 2, 37, 2, 53, 2, 3, 2, 149, 2, 5, 2, 3, 2, 7, 2, 163, 2, 3, 2, 5, 2, 3889, 2, 3, 2, 13, 2, 7, 2, 3, 2, 11, 2, -2, 2, 3, 2, 61, 2, 5, 2, 3, 2, -2, 2, -2, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 71, 2, 3, 2, 19, 2, 29, 2, 3, 2, 929, 2, 5, 2, 3, 2, -2, 2, 11, 2, 3, 2, 5, 2]
    [2, 0, 2, 521, 2, 17, 2, 3, 2, 41, 2, 593, 2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2, -2, 2, 3, 2, 5, 2, 7, 2, 3, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case74 : (a 74).Prime :=
  fromWitness (seen := seen35) decoded35 74 19637407 19637411 1453168141
    (5) (3) (1283)
    [2, 0, 2]
    [3, 2, 31, 2, 11, 2, 3, 2, 19, 2, 7, 2, 3, 2, 139, 2, 5, 2, 3, 2, 1283, 2]
    [2, 0, 2, 5, 2, 71, 2, 3, 2, 53, 2, 577, 2, 3, 2, 7, 2, 67, 2, 3, 2, 29, 2, 5, 2, 3, 2, 61, 2, 7, 2, 3, 2, 5, 2, 17, 2, 3, 2, 2459, 2, 31, 2, 3, 2, 43, 2, 11, 2, 3, 2, 829, 2, 5, 2, 3, 2, 7, 2, 4091, 2, 3, 2, 5, 2, 41, 2, 3, 2, 11, 2, 7, 2, 3, 2, 193, 2, 6653, 2, 3, 2, 13, 2, 5, 2, 3, 2, 37, 2, 47, 2, 3, 2, 5, 2, 89, 2, 3, 2, 7, 2, 149, 2, 3, 2, 199, 2, 13, 2, 3, 2, 1493, 2, 5, 2, 3, 2, 317, 2, 401, 2, 3, 2, 5, 2, 23, 2, 3, 2, 109, 2, 43, 2, 3, 2, 11, 2, 17, 2, 3, 2, 7, 2, 5, 2, 3, 2, 41, 2, 61, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 37, 2, 3, 2, 31, 2, 163, 2, 3, 2, 17, 2, 5, 2, 3, 2, 607, 2, 11, 2, 3, 2, 5, 2, 13, 2, 3, 2, 3821, 2, 197, 2, 3, 2, 29, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 97, 2, 433, 2, 3, 2, 5, 2, 2069, 2, 3, 2, 113, 2, 53, 2, 3, 2, 7, 2, 31, 2, 3, 2, 24407, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 107, 2, 19, 2, 3, 2, 269, 2, 83, 2, 3, 2, 6871, 2, 5, 2, 3, 2, 7, 2, 139, 2, 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case75 : (a 75).Prime :=
  fromWitness (seen := seen35) decoded35 75 522278020536926939 522278020536926959 39170851540269520469
    (3) (12277) (3)
    [2, 0, 2, 3, 2, 5, 2, 709, 2, 3, 2, 11, 2, 13, 2, 3, 2, 12277, 2]
    [2, 29, 2, 3253, 2, 3, 2, 47, 2, 5, 2, 3, 2, 17, 2, 20681, 2, 3, 2, 5, 2, 193, 2, 3, 2, -2, 2, 107, 2, 3, 2, 97, 2, 167, 2, 3, 2, 7, 2, 5, 2, 3, 2]
    [2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 317, 2, 463, 2, 3, 2, 13, 2, 11, 2, 3, 2, -2, 2, 5, 2, 3, 2, 41, 2, 43, 2, 3, 2, 5, 2, 17, 2, 3, 2, 11, 2, 13, 2, 3, 2, -2, 2, 7, 2, 3, 2, 727, 2, 5, 2, 3, 2, 491, 2, 263, 2, 3, 2, 5, 2, 23, 2, 3, 2, 17, 2, 29, 2, 3, 2, 7, 2, 4091, 2, 3, 2, 19, 2, 5, 2, 3, 2, 29629, 2, 7, 2, 3, 2, 5, 2, -2, 2, 3, 2, 37, 2, -2, 2, 3, 2, 11, 2, 29173, 2, 3, 2, 23, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 28927, 2, 3, 2, 29, 2, 7, 2, 3, 2, -2, 2, 17, 2, 3, 2, 433, 2, 5, 2, 3, 2, 59, 2, 11, 2, 3, 2, 5, 2, 179, 2, 3, 2, 7, 2, 223, 2, 3, 2, -2, 2, -2, 2, 3, 2, 11, 2, 5, 2, 3, 2, 281, 2, 89, 2, 3, 2, 5, 2, 1231, 2, 3, 2, -2, 2, 31, 2, 3, 2, 19, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 71, 2, 199, 2, 3, 2, 5, 2, 7, 2, 3, 2, 12899, 2, 163, 2, 3, 2, -2, 2, 2377, 2, 3, 2, -2, 2, 5, 2, 3, 2, 11, 2, 17, 2, 3, 2, 5, 2, 29, 2, 3, 2, 13, 2, 269, 2, 3, 2, 313, 2, 7, 2, 3, 2, 1259, 2, 5, 2, 3, 2, 103, 2, -2, 2, 3, 2, 5, 2, 13, 2, 3, 2, 251, 2, 11, 2, 3, 2, 7, 2, 43, 2, 3, 2, 337, 2, 5, 2, 3, 2, 26347, 2, 7, 2, 3, 2, 5, 2, -2, 2, 3, 2, 19, 2, -2, 2, 3, 2, 31, 2, 307, 2, 3, 2, 37, 2, 5, 2, 3, 2, 7, 2, -2, 2, 3, 2, 5, 2, -2, 2, 3, 2, 6047, 2, 7, 2, 3, 2, -2, 2, 11, 2, 3, 2, -2, 2, 5, 2, 3, 2, 89, 2, 571, 2, 3, 2, 5, 2, 631, 2, 3, 2, 7, 2, 7673, 2, 3, 2, 17, 2, 31, 2, 3, 2, -2, 2, 5, 2, 3, 2, 23, 2, 601, 2, 3, 2, 5, 2, 37, 2, 3, 2, -2, 2, 4729, 2, 3, 2, 13, 2, 1453, 2, 3, 2, 7, 2, 5, 2, 3, 2, -2, 2, 29, 2, 3, 2, 5, 2, 7, 2, 3, 2, 211, 2, 13, 2, 3, 2, 11, 2, 41, 2, 3, 2, -2, 2, 5, 2, 3, 2, 27901, 2, 353, 2, 3, 2, 5, 2, 541, 2, 3, 2, 43, 2, 19, 2, 3, 2, -2, 2, 7, 2, 3, 2, 911, 2, 5, 2, 3, 2, 17, 2, 11, 2, 3, 2, 5, 2, 101, 2, 3, 2, 53, 2, 71, 2, 3, 2, 7, 2, 1571, 2, 3, 2, 11, 2, 5, 2, 3, 2, 1579, 2, 7, 2, 3, 2, 5, 2, -2, 2, 3, 2, 41, 2, -2, 2, 3, 2, 23, 2, 5077, 2, 3, 2, 229, 2, 5, 2, 3, 2, 7, 2, 197, 2, 3, 2, 5, 2, 11, 2, 3, 2, -2, 2, 7, 2, 3, 2, 79, 2, 1949, 2, 3, 2, 13, 2, 5, 2, 3, 2, 11, 2, -2, 2, 3, 2, 5, 2, 19, 2, 3, 2, 7, 2, -2, 2, 3, 2, 263, 2, 13, 2, 3, 2, -2, 2, 5, 2, 3, 2, 277, 2, 10939, 2, 3, 2, 5, 2, 151, 2, 3, 2, -2, 2, 11, 2, 3, 2, 137, 2, 23, 2, 3, 2, 7, 2, 5, 2, 3, 2, 1093, 2, -2, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 61, 2, 3, 2, 233, 2, 17, 2, 3, 2, 19, 2, 5, 2, 3, 2, -2, 2, -2, 2, 3, 2, 5, 2, 13, 2, 3, 2, 887, 2, 2879, 2, 3, 2, -2, 2, 7, 2, 3, 2, 17, 2, 5, 2, 3, 2, 31, 2, 19, 2, 3, 2, 5, 2, 67, 2, 3, 2, 11, 2, 53, 2, 3, 2, 7, 2, 883, 2, 3, 2, -2, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, -2, 2, 3, 2, 12821, 2, 5519, 2, 3, 2, -2, 2, 59, 2, 3, 2, -2, 2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 5, 2, 23, 2, 3, 2, -2, 2, 7, 2, 3, 2, 11, 2, 29, 2, 3, 2, 23539, 2, 5, 2, 3, 2, -2, 2, 8933, 2, 3, 2, 5, 2, 659, 2, 3, 2, 7, 2, 8693, 2, 3, 2, 13, 2, 21221, 2, 3, 2, 23, 2, 5, 2, 3, 2, 47, 2, 11, 2, 3, 2, 5, 2, 7901, 2, 3, 2, -2, 2, 13, 2, 3, 2, 29, 2, 1303, 2, 3, 2, 7, 2, 5, 2, 3, 2, 107, 2, 37, 2, 3, 2, 5, 2, 7, 2, 3, 2, 109, 2, 17, 2, 3, 2, 59, 2, 653, 2, 3, 2, 421, 2, 5, 2, 3, 2, -2, 2, -2, 2, 3, 2, 5, 2, 11, 2, 3, 2, 19, 2, 313, 2, 3, 2, 17, 2, 7, 2, 3, 2, 89, 2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2, 919, 2, 3, 2, -2, 2, -2, 2, 3, 2, 7, 2, 19, 2, 3, 2, 16087, 2, 5, 2, 3, 2, 23761, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2, 23, 2, 11, 2, 3, 2, 1283, 2, -2, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, -2, 2, 3, 2, 5, 2, 337, 2, 3, 2, -2, 2, 7, 2, 3, 2, 43, 2, 13, 2, 3, 2, 499, 2, 5, 2, 3, 2, 17, 2, 167, 2, 3, 2, 5, 2, 47, 2, 3, 2, 7, 2, -2, 2, 3, 2, 73, 2, 11, 2, 3, 2, 41, 2, 5, 2, 3, 2, 271, 2, 53, 2, 3, 2, 5, 2, 131, 2, 3, 2, 11, 2, 19, 2, 3, 2, 26699, 2, 977, 2, 3, 2, 7, 2, 5, 2, 3, 2, -2, 2, -2, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31, 2, 37, 2, 3, 2, -2, 2, 109, 2, 3, 2, 239, 2, 5, 2, 3, 2, 23, 2, -2, 2, 3, 2, 5, 2, 907, 2, 3, 2, 17, 2, 59, 2, 3, 2, 11, 2, 7, 2, 3, 2, 83, 2, 5, 2, 3, 2, 13, 2, -2, 2, 3, 2, 5, 2, 29, 2, 3, 2, 2333, 2, 31, 2, 3, 2, 7, 2, 283, 2, 3, 2, -2, 2, 5, 2, 3, 2, -2, 2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2, 97, 2, 73, 2, 3, 2, 353, 2, 17, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 23, 2, 3, 2, 5, 2, 41, 2, 3, 2, 2131, 2, 7, 2, 3, 2, 13, 2, 79, 2, 3, 2, 17, 2, 5, 2, 3, 2, -2, 2, 163, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 13, 2, 3, 2, 23, 2, -2, 2, 3, 2, 19, 2, 5, 2, 3, 2, 11, 2, 179, 2, 3, 2, 5, 2, -2, 2, 3, 2, 3527, 2, 181, 2, 3, 2, 31, 2, 89, 2, 3, 2, 7, 2, 5, 2, 3, 2, 41, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 191, 2, 11, 2, 3, 2, 15269, 2, 47, 2, 3, 2, 547, 2, 5, 2, 3, 2, 131, 2, 13, 2, 3, 2, 5, 2, -2, 2, 3, 2, -2, 2, 281, 2, 3, 2, -2, 2, 7, 2, 3, 2, 3169, 2, 5, 2, 3, 2, 2081, 2, 43, 2, 3, 2, 5, 2, 2113, 2, 3, 2, 569, 2, 719, 2, 3, 2, 7, 2, 11, 2, 3, 2, 13, 2, 5, 2, 3, 2, 29, 2, 7, 2, 3, 2, 5, 2, -2, 2, 3, 2, 11, 2, 17, 2, 3, 2, 67, 2, 13, 2, 3, 2, 47, 2, 5, 2, 3, 2, 7, 2, 3923, 2, 3, 2, 5, 2, 419, 2, 3, 2, -2, 2, 7, 2, 3, 2, 17, 2, 827, 2, 3, 2, 127, 2, 5, 2, 3, 2, 1889, 2, 27791, 2, 3, 2, 5, 2, -2, 2, 3, 2, 7, 2, 41, 2, 3, 2, 11, 2, 1693, 2, 3, 2, 31, 2, 5, 2, 3, 2, 137, 2, 857, 2, 3, 2, 5, 2, 13, 2, 3, 2, 19, 2, 4111, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case76 : (a 76).Prime :=
  fromWitness (seen := seen35) decoded35 76 124191369611657 124191369611669 9438544090486829
    (3) (3) (3)
    [2, 0, 2, 3, 2, 17, 2, 5, 2, 3, 2]
    [3, 2, 5, 2, 7, 2, 3, 2, 359, 2, 23, 2, 3, 2, 293, 2, 10139, 2, 3, 2, 61, 2, 5, 2, 3, 2, 79, 2, 11, 2, 3, 2, 5, 2, 53, 2, 3, 2, 67, 2, 853, 2, 3, 2, 43, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 19, 2, 13, 2, 3, 2, 5, 2, 17, 2, 3, 2, 97, 2, 191, 2, 3, 2, 7, 2, -2, 2, 3, 2, 491, 2, 5, 2, 3, 2, 2099, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 17, 2, -2, 2, 3, 2, 31, 2, 41, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 439, 2, 3, 2, 5, 2, 173, 2, 3, 2, 37, 2, 7, 2, 3, 2, 113, 2, 13, 2, 3, 2, 53, 2, 5, 2, 3, 2, 127, 2, 23, 2, 3, 2, 5, 2, -2, 2, 3, 2, 7, 2, 11, 2, 3, 2, 89, 2, 17, 2, 3, 2, 19, 2, 5, 2, 3, 2, -2, 2, 73, 2, 3, 2, 5, 2, 79, 2, 3, 2, 13, 2, 2887, 2, 3, 2, 23, 2, 349, 2, 3, 2, 7, 2, 5, 2, 3, 2, -2, 2, 19, 2, 3, 2, 5, 2, 7, 2, 3, 2, 109, 2, 11321, 2, 3, 2, -2, 2, 11, 2, 3, 2, -2, 2, 5, 2, 3, 2, 5651, 2, 9461, 2, 3, 2, 5, 2, 331, 2, 3, 2, 11, 2, 71, 2, 3, 2, 47, 2, 7, 2, 3, 2, 487, 2, 5, 2, 3, 2, 13, 2, 17, 2, 3, 2, 5, 2, 443, 2, 3, 2, -2, 2, -2, 2, 3, 2, 7, 2, 23, 2, 3, 2, 31, 2, 5, 2, 3, 2, 8087, 2, 7, 2, 3, 2, 5, 2, 1327, 2, 3, 2, 1801, 2, 13411, 2, 3, 2, 11, 2, -2, 2, 3, 2, 311, 2, 5, 2, 3, 2, 7, 2, 15647, 2, 3, 2, 5, 2, 27631, 2, 3, 2, 1123, 2, 7, 2, 3, 2, 13, 2, 5113, 2, 3, 2, 37, 2, 5, 2, 3, 2, 373, 2, 11, 2, 3, 2, 5, 2, 367, 2, 3, 2, 7, 2, 13, 2, 3, 2, -2, 2, -2, 2, 3, 2, 11, 2, 5, 2, 3, 2, 61, 2, 43, 2, 3, 2, 5, 2, 3643, 2, 3, 2, 19, 2, 29, 2, 3, 2, 17, 2, 1217, 2, 3, 2, 7, 2, 5, 2, 3, 2, -2, 2, -2, 2, 3, 2, 5, 2, 7, 2, 3, 2, 199, 2, 313, 2, 3, 2, 41, 2, 19, 2, 3, 2, 67, 2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2, 593, 2, 3, 2, 29, 2, 3947, 2, 3, 2, 83, 2, 7, 2, 3, 2, 23, 2, 5, 2, 3, 2, 31, 2, -2, 2, 3, 2, 5, 2, 14767, 2, 3, 2, -2, 2, 11, 2, 3, 2, 7, 2, 251, 2, 3, 2, 13, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 21617, 2, 3, 2, 1613, 2, 59, 2, 3, 2, 283, 2, 13, 2, 3, 2, -2, 2, 5, 2, 3, 2, 7, 2, 31, 2, 3, 2, 5, 2, -2, 2, 3, 2, 227, 2, 7, 2, 3, 2, 181, 2, 11, 2, 3, 2, 43, 2, 5, 2, 3, 2, 9067, 2, -2, 2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2, 27179, 2, 3, 2, 5881, 2, 103, 2, 3, 2, -2, 2, 5, 2, 3, 2, 563, 2, 41, 2, 3, 2, 5, 2, 13, 2, 3, 2, 17, 2, -2, 2, 3, 2, -2, 2, 73, 2, 3, 2, 7, 2, 5, 2, 3, 2, 19, 2, -2, 2, 3, 2, 5, 2, 7, 2, 3, 2, 59, 2, 347, 2, 3, 2, 11, 2, 37, 2, 3, 2, 97, 2, 5, 2, 3, 2, 13, 2, 79, 2, 3, 2, 5, 2, 19, 2, 3, 2, -2, 2, 53, 2, 3, 2, 137, 2, 7, 2, 3, 2, 41, 2, 5, 2, 3, 2, 13103, 2, 11, 2, 3, 2, 5, 2, -2, 2, 3, 2, 89, 2, 23, 2, 3, 2, 7, 2, -2, 2, 3, 2, 11, 2, 5, 2, 3, 2, -2, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2, 769, 2, 7001, 2, 3, 2, 13, 2, -2, 2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2, 29, 2, 3, 2, 5, 2, 11, 2, 3, 2, 2999, 2, 7, 2, 3, 2, -2, 2, 449, 2, 3, 2, 29251, 2, 5, 2, 3, 2, 11, 2, 17, 2, 3, 2, 5, 2, 881, 2, 3, 2, 7, 2, 29243, 2, 3, 2, 37, 2, 83, 2, 3, 2, 709, 2, 5, 2, 3, 2, 29, 2, 2731, 2, 3, 2, 5, 2, 337, 2, 3, 2, 43, 2, 11, 2, 3, 2, -2, 2, 199, 2, 3, 2, 7, 2, 5, 2, 3, 2, 701, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31, 2, 761, 2, 3, 2, 19, 2, 2347, 2, 3, 2, 229, 2, 5, 2, 3, 2, -2, 2, 37, 2, 3, 2, 5, 2, 59, 2, 3, 2, -2, 2, 17, 2, 3, 2, 23, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2]
    [2, 0, 2, 3, 2, 5, 2, 43, 2, 3, 2, 11, 2, 31]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case77 : (a 77).Prime :=
  fromWitness (seen := seen35) decoded35 77 12872930106821363 12872930106821377 991215618225244991
    (3) (5) (3)
    [2, 0, 2, 3, 2, 13, 2, 43, 2, 3, 2, 5, 2]
    [2, 3, 2, 5, 2, 19603, 2, 3, 2, 17, 2, 19, 2, 3, 2, 89, 2, 41, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, -2, 2, 3, 2, 5, 2, 31, 2, 3, 2]
    [2, 0, 2, 3, 2, 13, 2, 197, 2, 3, 2, 223, 2, 5, 2, 3, 2, 47, 2, 71, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 13, 2, 3, 2, 397, 2, 17, 2, 3, 2, -2, 2, 5, 2, 3, 2, 11, 2, 23, 2, 3, 2, 5, 2, 2803, 2, 3, 2, 41, 2, 2213, 2, 3, 2, 1409, 2, 241, 2, 3, 2, 7, 2, 5, 2, 3, 2, -2, 2, 13967, 2, 3, 2, 5, 2, 7, 2, 3, 2, 1669, 2, 11, 2, 3, 2, 23, 2, -2, 2, 3, 2, 3613, 2, 5, 2, 3, 2, 5387, 2, 13, 2, 3, 2, 5, 2, 3967, 2, 3, 2, 31, 2, 29, 2, 3, 2, -2, 2, 7, 2, 3, 2, 73, 2, 5, 2, 3, 2, 2221, 2, 17, 2, 3, 2, 5, 2, 43, 2, 3, 2, 61, 2, 211, 2, 3, 2, 7, 2, 11, 2, 3, 2, 13, 2, 5, 2, 3, 2, -2, 2, 7, 2, 3, 2, 5, 2, 2917, 2, 3, 2, 11, 2, 31, 2, 3, 2, -2, 2, 13, 2, 3, 2, 67, 2, 5, 2, 3, 2, 7, 2, 19, 2, 3, 2, 5, 2, 47, 2, 3, 2, 17747, 2, 7, 2, 3, 2, 1231, 2, 457, 2, 3, 2, 2311, 2, 5, 2, 3, 2, 53, 2, 283, 2, 3, 2, 5, 2, 293, 2, 3, 2, 7, 2, 17, 2, 3, 2, 11, 2, 107, 2, 3, 2, 151, 2, 5, 2, 3, 2, 257, 2, 2063, 2, 3, 2, 5, 2, 13, 2, 3, 2, 701, 2, 61, 2, 3, 2, 17, 2, 73, 2, 3, 2, 7, 2, 5, 2, 3, 2, 139, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 47, 2, 179, 2, 3, 2, 31, 2, -2, 2, 3, 2, 11, 2, 5, 2, 3, 2, 13, 2, 191, 2, 3, 2, 5, 2, 23, 2, 3, 2, 229, 2, 89, 2, 3, 2, 79, 2, 7, 2, 3, 2, 37, 2, 5, 2, 3, 2, 127, 2, -2, 2, 3, 2, 5, 2, 11, 2, 3, 2, -2, 2, 109, 2, 3, 2, 7, 2, 31, 2, 3, 2, 23, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 593, 2, 3, 2, 19, 2, 173, 2, 3, 2, 13, 2, 421, 2, 3, 2, 197, 2, 5, 2, 3, 2, 7, 2, 827, 2, 3, 2, 5, 2, 37, 2, 3, 2, 709, 2, 7, 2, 3, 2, 10141, 2, 19, 2, 3, 2, 4787, 2, 5, 2, 3, 2, 431, 2, 53, 2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2, 5743, 2, 3, 2, 761, 2, 223, 2, 3, 2, 107, 2, 5, 2, 3, 2, 1801, 2, 29, 2, 3, 2, 5, 2, -2, 2, 3, 2, 17, 2, -2, 2, 3, 2, 337, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 997, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, -2, 2, 3, 2, 61, 2, -2, 2, 3, 2, -2, 2, 5, 2, 3, 2, 29, 2, 3851, 2, 3, 2, 5, 2, -2, 2, 3, 2, 587, 2, 19, 2, 3, 2, 53, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, -2, 2, 5393, 2, 3, 2, 5, 2, 139, 2, 3, 2, 73, 2, 8689, 2, 3, 2, 7, 2, 13, 2, 3, 2, 17, 2, 5, 2, 3, 2, 71, 2, 7, 2, 3, 2, 5, 2, 199, 2, 3, 2, 20789, 2, 23, 2, 3, 2, 379, 2, 349, 2, 3, 2, -2, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, -2, 2, 3, 2, 13, 2, 7, 2, 3, 2, -2, 2, 37, 2, 3, 2, 11, 2, 5, 2, 3, 2, 23, 2, 17, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 43, 2, 3, 2, -2, 2, 1109, 2, 3, 2, 1663, 2, 5, 2, 3, 2, 31, 2, 509, 2, 3, 2, 5, 2, 11, 2, 3, 2, 11681, 2, 503, 2, 3, 2, -2, 2, -2, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 181, 2, 3, 2, 5, 2, 7, 2, 3, 2, 2381, 2, -2, 2, 3, 2, 113, 2, 67, 2, 3, 2, 19, 2, 5, 2, 3, 2, 59, 2, 23, 2, 3, 2, 5, 2, 3931, 2, 3, 2, 239, 2, 11, 2, 3, 2, 131, 2, 7, 2, 3, 2, -2, 2, 5, 2, 3, 2, 4549, 2, 19, 2, 3, 2, 5, 2, 12671, 2, 3, 2, 5801, 2, 823, 2, 3, 2, 7, 2, 229, 2, 3, 2, 1129, 2, 5, 2, 3, 2, 41, 2, 7, 2, 3, 2, 5, 2, -2, 2, 3, 2, 79, 2, 13, 2, 3, 2, 2903, 2, 11, 2, 3, 2, 293, 2, 5, 2, 3, 2, 7, 2, 359, 2, 3, 2, 5, 2, 449, 2, 3, 2, 11, 2, 7, 2, 3, 2, 19, 2, -2, 2, 3, 2, -2, 2, 5, 2, 3, 2, -2, 2, 37, 2, 3, 2, 5, 2, 89, 2, 3, 2, 7, 2, 71, 2, 3, 2, 29, 2, 23, 2, 3, 2, 61, 2, 5, 2, 3, 2, 17, 2, 13, 2, 3, 2, 5, 2, 5171, 2, 3, 2, 2087, 2, 1033, 2, 3, 2, 11, 2, -2, 2, 3, 2, 7, 2, 5, 2, 3, 2, 167, 2, 43, 2, 3, 2, 5, 2, 7, 2, 3, 2, 5399, 2, 269, 2, 3, 2, -2, 2, 499, 2, 3, 2, 13, 2, 5, 2, 3, 2, -2, 2, 11, 2, 3, 2, 5, 2, 17, 2, 3, 2, 19, 2, 41, 2, 3, 2, 1601, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, -2, 2, 13109, 2, 3, 2, 5, 2, 2207, 2, 3, 2, 17, 2, 29, 2, 3, 2, 7, 2, 19, 2, 3, 2, 2551, 2, 5, 2, 3, 2, 37, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 13, 2, 13033, 2, 3, 2, 461, 2, 643, 2, 3, 2, 241, 2, 5, 2, 3, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case78 : (a 78).Prime :=
  fromWitness (seen := seen35) decoded35 78 5165031727 5165031733 402872474743
    (5) (23) (11)
    [2, 0, 2, 23, 2]
    [47, 2, 3, 2, 7, 2, 401, 2, 3, 2, 43, 2, 11, 2, 3, 2, 27409, 2, 5, 2, 3, 2, 29, 2, 37, 2, 3, 2, 5, 2, 67, 2, 3, 2, 11, 2]
    [2, 0, 2, -2, 2, -2, 2, 3, 2, 7, 2, 5, 2, 3, 2, 19, 2, 41, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 17, 2, 3, 2, 14551, 2, 9413, 2, 3, 2, 12437, 2, 5, 2, 3, 2, 2441, 2, 701, 2, 3, 2, 5, 2, 13, 2, 3, 2, 47, 2, 43, 2, 3, 2, 11, 2, 7, 2, 3, 2, 997, 2, 5, 2, 3, 2, 16561, 2, 229, 2, 3, 2, 5, 2, -2, 2, 3, 2, 499, 2, 1907, 2, 3, 2, 7, 2, 71, 2, 3, 2, 41, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2, 61, 2, 137, 2, 3, 2, 4339, 2, 89, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 16267, 2, 3, 2, 5, 2, -2, 2, 3, 2, -2, 2, 7, 2, 3, 2, 31, 2, 79, 2, 3, 2, 23, 2, 5, 2, 3, 2, 17, 2, 19, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 5471, 2, 3, 2, 13, 2, -2, 2, 3, 2, 113, 2, 5, 2, 3, 2, 11, 2, 12641, 2, 3, 2, 5, 2, 59, 2, 3, 2, 431, 2, 13, 2, 3, 2, 1259, 2, 31, 2, 3, 2, 7, 2, 5, 2, 3, 2, 643, 2, 73, 2, 3, 2, 5, 2, 7, 2, 3, 2, 71, 2, 11, 2, 3, 2, 19, 2, 47, 2, 3, 2, 26641, 2, 5, 2, 3, 2, 181, 2, 199, 2, 3, 2, 5, 2, 41, 2, 3, 2, 17, 2, 1049, 2, 3, 2, 3323, 2, 7, 2, 3, 2, 881, 2, 5, 2, 3, 2, 271, 2, 13, 2, 3, 2, 5, 2, 1607, 2, 3, 2, 23, 2, 587, 2, 3, 2, 7, 2, 11, 2, 3, 2, 211, 2, 5, 2, 3, 2, 103, 2, 7, 2, 3, 2, 5, 2, 3613, 2, 3, 2, 11, 2, -2, 2, 3, 2, 29, 2, 17, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, -2, 2, 3, 2, 5, 2, 331, 2, 3, 2, 19, 2, 7, 2, 3, 2, 19073, 2, 13, 2, 3, 2, 17, 2, 5, 2, 3, 2, 379, 2, 2179, 2, 3, 2, 5, 2, 1549, 2, 3, 2, 7, 2, 23, 2, 3, 2, 11, 2, 19, 2, 3, 2, 193, 2, 5, 2, 3, 2, 4261, 2, 163, 2, 3, 2, 5, 2, 349, 2, 3, 2, 13, 2, 173, 2, 3, 2, 6287, 2, 83, 2, 3, 2, 7]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case79 : (a 79).Prime :=
  fromWitness (seen := seen35) decoded35 79 50945743 50945747 4024713971
    (7) (3) (3)
    [2, 0, 2]
    [2, 3, 2, 229, 2, 19, 2, 3, 2, 7, 2, 41, 2, 3, 2, 797, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 193, 2, 3, 2, -2, 2, 59, 2, 3, 2, 11, 2, 17, 2, 3, 2, 197, 2, 5, 2, 3, 2, 7, 2, 101, 2, 3, 2, 5, 2, 29, 2, 3, 2, 827, 2, 7, 2, 3, 2, 89, 2, 1433, 2, 3, 2, 17, 2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2, 31, 2, 3, 2, 7, 2, 14369, 2, 3, 2, 13, 2, 1709, 2, 3, 2, 11, 2, 5, 2, 3, 2, 6563, 2, 23, 2, 3, 2, 5, 2, 19, 2, 3, 2, 6971, 2, 13, 2, 3, 2, 337, 2, 617, 2, 3, 2, 7, 2, 5, 2, 3, 2, 21851, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 59, 2, 347, 2, 3, 2, 23, 2, 227, 2, 3, 2, 2789, 2, 5, 2, 3, 2, 11, 2, 43, 2, 3, 2, 5, 2, 467, 2, 3, 2, 71, 2, 10111, 2, 3, 2, 37, 2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 8087, 2, 13, 2, 3, 2, 5, 2, 83, 2, 3, 2, 31, 2, 11, 2, 3, 2, 7, 2, 67, 2, 3, 2, 4591, 2, 5, 2, 3, 2, 109, 2, 7, 2, 3, 2, 5, 2, 61, 2, 3, 2, 367, 2, 17, 2, 3, 2, 53, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 37, 2, 3, 2, 5, 2, 251, 2, 3, 2]
    [2, 0, 2, 3, 2, 17, 2, 11, 2, 3, 2, 4441, 2, 5, 2, 3, 2, 29, 2, 191, 2, 3, 2, 5, 2, 157, 2, 3, 2, 7, 2, 139, 2, 3, 2, 19, 2, 97, 2, 3, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case80 : (a 80).Prime :=
  fromWitness (seen := seen35) decoded35 80 53252492081 53252492087 4260199366933
    (3) (3) (-2)
    [2, 0, 2, 3, 2]
    [131, 2, -2, 2, 3, 2, 1523, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 23, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 83, 2, 3, 2, 137, 2, 53, 2, 3, 2, 1063, 2, 5, 2, 3, 2, 17, 2, -2, 2, 3, 2, 5, 2, 443, 2, 3, 2, 13313, 2, 41, 2, 3, 2, 283, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 27701, 2, 3109, 2, 3, 2, 5, 2, 19, 2, 3, 2, -2, 2, 6481, 2, 3, 2, 7, 2, 13, 2, 3, 2, 2707, 2, 5, 2, 3, 2, 31, 2, 7, 2, 3, 2, 5, 2, 17, 2, 3, 2, 1453, 2, 97, 2, 3, 2, 307, 2, 73, 2, 3, 2, 4523, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, -2, 2, 3, 2, 13, 2, 7, 2, 3, 2, 23, 2, 277, 2, 3, 2, 11, 2, 5, 2, 3, 2, 101, 2, 31, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 113, 2, 3, 2, 587, 2, 733, 2, 3, 2, 29, 2, 5, 2, 3, 2, 83, 2, 19, 2, 3, 2, 5, 2, 11, 2, 3, 2, -2, 2, 59, 2, 3, 2, 431, 2, 17, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 43, 2, 3, 2, 5, 2, 7, 2, 3, 2, -2, 2, 269, 2, 3, 2, -2, 2, 23, 2, 3, 2, 17, 2, 5, 2, 3, 2, 409, 2, 61, 2, 3, 2, 5, 2, 2659, 2, 3, 2, -2, 2, 11, 2, 3, 2, 19, 2, 7, 2, 3, 2, -2, 2, 5, 2, 3, 2, -2, 2, 107, 2, 3, 2, 5, 2, 79, 2, 3, 2, 199, 2, 167, 2, 3, 2, 7, 2, 29, 2, 3, 2, 47, 2, 5, 2, 3, 2, 37, 2, 7, 2, 3, 2, 5, 2, -2, 2, 3, 2, 59, 2, 13, 2, 3, 2, 311, 2, 11, 2, 3, 2, 18367, 2, 5, 2, 3, 2, 7, 2, -2, 2, 3, 2, 5, 2, 31, 2, 3, 2, 11, 2, 7, 2, 3, 2, 29, 2, 109, 2, 3, 2, 9319, 2, 5, 2, 3, 2, 67, 2, 313, 2, 3, 2, 5, 2, 23, 2, 3, 2, 7, 2, 37, 2, 3, 2, 179, 2, 1367, 2, 3, 2, 43, 2, 5, 2, 3, 2, 113, 2, 13, 2, 3, 2, 5, 2, 613, 2, 3, 2, 73, 2, 17, 2, 3, 2, 11, 2, 19, 2, 3, 2, 7, 2, 5, 2, 3, 2, -2, 2, 1033, 2, 3, 2, 5, 2, 7, 2, 3, 2, -2, 2]
    [2, 0, 2, 17, 2, 4517, 2, 3, 2, 13, 2, 5, 2, 3, 2, 3739, 2, 11, 2, 3, 2, 5, 2, 271, 2, 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case81 : (a 81).Prime :=
  fromWitness (seen := seen35) decoded35 81 27228300893 27228300899 2205492372371
    (3) (3) (3)
    [2, 0, 2, 3, 2]
    [2, 5, 2, 53, 2, 3, 2, 43, 2, 13, 2, 3, 2, 11, 2, 7, 2, 3, 2, 23, 2, 5, 2, 3, 2, 9059, 2, 17, 2, 3, 2, 5, 2, 41, 2, 3, 2]
    [2, 0, 2, 3, 2, 7, 2, 173, 2, 3, 2, 227, 2, 5, 2, 3, 2, -2, 2, 7, 2, 3, 2, 5, 2, 89, 2, 3, 2, 67, 2, 1229, 2, 3, 2, 269, 2, 31, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 43, 2, 3, 2, 257, 2, 7, 2, 3, 2, -2, 2, -2, 2, 3, 2, 53, 2, 5, 2, 3, 2, 41, 2, 29, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 17, 2, 3, 2, 193, 2, 47, 2, 3, 2, 13, 2, 5, 2, 3, 2, 11, 2, 557, 2, 3, 2, 5, 2, 859, 2, 3, 2, 23, 2, 109, 2, 3, 2, 17, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 29, 2, 229, 2, 3, 2, 5, 2, 7, 2, 3, 2, 15973, 2, 11, 2, 3, 2, 59, 2, 457, 2, 3, 2, 31, 2, 5, 2, 3, 2, 139, 2, 443, 2, 3, 2, 5, 2, 3491, 2, 3, 2, 13, 2, 241, 2, 3, 2, 37, 2, 7, 2, 3, 2, 47, 2, 5, 2, 3, 2, 1237, 2, 7541, 2, 3, 2, 5, 2, 13, 2, 3, 2, 179, 2, 23, 2, 3, 2, 7, 2, 11, 2, 3, 2, 97, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 3257, 2, 3, 2, 11, 2, 19, 2, 3, 2, -2, 2, 439, 2, 3, 2, 2251, 2, 5, 2, 3, 2, 7, 2, 37, 2, 3, 2, 5, 2, -2, 2, 3, 2, 647, 2, 7, 2, 3, 2, 601, 2, -2, 2, 3, 2, 593, 2, 5, 2, 3, 2, 73, 2, 617, 2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2, 181, 2, 3, 2, 11, 2, -2, 2, 3, 2, 29, 2, 5, 2, 3, 2, 19, 2, 353, 2, 3, 2, 5, 2, -2, 2, 3, 2, 17, 2, 151, 2, 3, 2, 13, 2, 79, 2, 3, 2, 7, 2, 5, 2, 3, 2, 31, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 379, 2, 13, 2, 3, 2, -2, 2, -2, 2, 3, 2, 11, 2, 5, 2, 3, 2, 10627, 2, 47, 2, 3, 2, 5, 2, 211, 2, 3, 2, 53, 2, 59, 2, 3, 2, 23, 2, 7, 2, 3, 2, 2467, 2, 5, 2, 3, 2, 37, 2, 31, 2, 3, 2, 5, 2, 11, 2, 3, 2, -2, 2, 419, 2, 3, 2, 7, 2, 29, 2, 3, 2, 17, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 139, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case82 : (a 82).Prime :=
  fromWitness (seen := seen35) decoded35 82 439030793280916300339 439030793280916300349 36000525049035136628527
    (-2) (3) (5)
    [2, 0, 2, 11, 2, 5, 2, 3, 2]
    [31, 2, 3631, 2, 3, 2, 5, 2, 7, 2, 3, 2, -2, 2, 151, 2, 3, 2, 13, 2, -2, 2, 3, 2, -2, 2, 5, 2, 3, 2, 11, 2, 173, 2, 3, 2, 5, 2, -2, 2, 3, 2, 17, 2, 13, 2, 3, 2, 1153, 2, 7, 2, 3, 2, 23209, 2, 5, 2, 3, 2, 701, 2, 23, 2, 3, 2, 5, 2, 47, 2, 3, 2, -2, 2, 11, 2, 3, 2, 7, 2, 19, 2, 3, 2, -2, 2, 5, 2, 3, 2, -2, 2, 7, 2, 3, 2, 5, 2, 53, 2, 3, 2, -2, 2, 163, 2, 3, 2, 23, 2, 17, 2, 3, 2, -2, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 2441, 2, 3, 2, -2, 2, 7, 2, 3, 2, -2, 2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 199, 2, 181, 2, 3, 2, 5, 2, -2, 2, 3, 2, 7, 2, -2, 2, 3, 2, 1511, 2, 761, 2, 3, 2, 13, 2, 5, 2, 3, 2, 29, 2, -2, 2, 3, 2, 5, 2, -2, 2, 3, 2, 97, 2, 19, 2, 3, 2, 37, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 6043, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 839, 2, 193, 2, 3, 2, 11, 2, -2, 2, 3, 2, -2, 2, 5, 2, 3, 2, 59, 2, 463, 2, 3, 2, 5, 2, 31, 2, 3, 2, 13, 2, 109, 2, 3, 2, 4561, 2, 7, 2, 3, 2, 1583, 2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2, 13, 2, 3, 2, 83, 2, -2, 2, 3, 2, 7, 2, 15187, 2, 3, 2, 11, 2, 5, 2, 3, 2, 103, 2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2, 139, 2, 17, 2, 3, 2, 257, 2, 991, 2, 3, 2, -2, 2, 5, 2, 3, 2, 7, 2, 641, 2, 3, 2, 5, 2, 11, 2, 3, 2, 13037, 2, 7, 2, 3, 2, 17, 2, 47, 2, 3, 2, 29, 2, 5, 2, 3, 2, 11, 2, 3083, 2, 3, 2, 5, 2, 41, 2, 3, 2, 7, 2, 79, 2, 3, 2, 173, 2, 43, 2, 3, 2, 19, 2, 5, 2, 3, 2, 229, 2, 733, 2, 3, 2, 5, 2, 1249, 2, 3, 2, 101, 2, 11, 2, 3, 2, 13, 2, 239, 2, 3, 2, 7, 2, 5, 2, 3, 2, 37, 2, 19, 2, 3, 2, 5, 2, 7, 2, 3, 2, -2, 2, 13, 2, 3, 2, 1087, 2, -2, 2, 3, 2, 47, 2, 5, 2, 3, 2, 17, 2, 7591, 2, 3, 2, 5, 2, 137, 2, 3, 2, 61, 2, 131, 2, 3, 2, 127, 2, 7, 2, 3, 2, -2, 2, 5, 2, 3, 2, -2, 2, -2, 2, 3, 2, 5, 2, -2, 2, 3, 2, 11, 2, 37, 2, 3, 2, 7, 2, -2, 2, 3, 2, 73, 2, 5, 2, 3, 2, 13799, 2, 7, 2, 3, 2, 5, 2, 17, 2, 3, 2, 23, 2, 11657, 2, 3, 2, 29, 2, 113, 2, 3, 2, -2, 2, 5, 2, 3, 2, 7, 2, 673, 2, 3, 2, 5, 2, 199, 2, 3, 2, 17, 2, 7, 2, 3, 2, 11, 2, -2, 2, 3, 2, 13, 2, 5, 2, 3, 2, 2711, 2, 373, 2, 3, 2, 5, 2, -2, 2, 3, 2, 7, 2, 61, 2, 3, 2, 461, 2, 13, 2, 3, 2, 59, 2, 5, 2, 3, 2, -2, 2, 11, 2, 3, 2, 5, 2, 167, 2, 3, 2, 19, 2, 23, 2, 3, 2, 151, 2, 17, 2, 3, 2, 7, 2, 5, 2, 3, 2, 2713, 2, 47, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 29, 2, 3, 2, 379, 2, 19, 2, 3, 2, 17, 2, 5, 2, 3, 2, 23, 2, 67, 2, 3, 2, 5, 2, 11, 2, 3, 2, 677, 2, -2, 2, 3, 2, 157, 2, 7, 2, 3, 2, 15767, 2, 5, 2, 3, 2, 11, 2, 3229, 2, 3, 2, 5, 2, -2, 2, 3, 2, 29, 2, -2, 2, 3, 2, 7, 2, -2, 2, 3, 2, 691, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2]
    [2, 0, 2, 137, 2, 11, 2, 3, 2, 331, 2, -2, 2, 3, 2, 31, 2, 5, 2, 3, 2, 7, 2, 23, 2, 3, 2, 5, 2, 1289, 2, 3, 2, -2, 2, 7, 2, 3, 2, -2, 2, -2, 2, 3, 2, 97, 2, 5, 2, 3, 2, 83, 2, -2, 2, 3, 2, 5, 2, 1009, 2, 3, 2, 7, 2, 179, 2, 3, 2, 13, 2, 11, 2, 3, 2, 89, 2, 5, 2, 3, 2, 43, 2, 5351, 2, 3, 2, 5, 2, 29]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case83 : (a 83).Prime :=
  fromWitness (seen := seen35) decoded35 83 24742760580067 24742760580073 2053649128146053
    (5) (7741) (3)
    [2, 0, 2, 7741, 2]
    [2, 13, 2, 3, 2, 811, 2, -2, 2, 3, 2, 7, 2, 5, 2, 3, 2, 499, 2, 109, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2, 11, 2, 3, 2, -2, 2, -2, 2, 3, 2, 31, 2, 5, 2, 3, 2, 59, 2, 12739, 2, 3, 2, 5, 2, 3083, 2, 3, 2, -2, 2, 17, 2, 3, 2, 1091, 2, 7, 2, 3, 2, 23, 2, 5, 2, 3, 2, -2, 2, 13, 2, 3, 2, 5, 2, 397, 2, 3, 2, 37, 2, 1493, 2, 3, 2, 7, 2, 11, 2, 3, 2, 541, 2, 5, 2, 3, 2, 61, 2, 7, 2, 3, 2, 5, 2, -2, 2, 3, 2, 11, 2, 277, 2, 3, 2, 251, 2, -2, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 1889, 2, 3, 2, 5, 2, 1699, 2, 3, 2, 101, 2, 7, 2, 3, 2, 79, 2, 13, 2, 3, 2, 433, 2, 5, 2, 3, 2, -2, 2, 29, 2, 3, 2, 5, 2, -2, 2, 3, 2, 7, 2, 19, 2, 3, 2, 11, 2, 73, 2, 3, 2, 3889, 2, 5, 2, 3, 2, 17, 2, -2, 2, 3, 2, 5, 2, -2, 2, 3, 2, 13, 2, 419, 2, 3, 2, 71, 2, 1307, 2, 3, 2, 7, 2, 5, 2, 3, 2, 29, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 89, 2, -2, 2, 3, 2, 1831, 2, 151, 2, 3, 2, 11, 2, 5, 2, 3, 2, 19, 2, 1013, 2, 3, 2, 5, 2, 17, 2, 3, 2, 2833, 2, -2, 2, 3, 2, 563, 2, 7, 2, 3, 2, -2, 2, 5, 2, 3, 2, 13, 2, 31, 2, 3, 2, 5, 2, 11, 2, 3, 2, 17, 2, 23, 2, 3, 2, 7, 2, 41, 2, 3, 2, 37, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 131, 2, 3, 2, 8219, 2, 83, 2, 3, 2, 139, 2, 271, 2, 3, 2, 233, 2, 5, 2, 3, 2, 7, 2, 137, 2, 3, 2, 5, 2, 3547, 2, 3, 2, 14947, 2, 7, 2, 3, 2, 13, 2, 17, 2, 3, 2, 19, 2, 5, 2, 3, 2, -2, 2, -2, 2, 3, 2, 5, 2, 37, 2, 3, 2, 7, 2, 13, 2, 3, 2, -2, 2, 107, 2, 3, 2, 17, 2, 5, 2, 3, 2, -2, 2, 19, 2, 3, 2, 5, 2, 239, 2, 3, 2, 1249, 2, 103, 2, 3, 2, 191, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, -2, 2, 23, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 47, 2, 3, 2, 109, 2, 223, 2, 3, 2, 13163, 2, 5, 2, 3, 2, 1741, 2, 13, 2, 3, 2, 5, 2, 31, 2, 3, 2, 73, 2, -2, 2, 3, 2, 19, 2, 7, 2, 3, 2]
    [2, 0, 2, 3, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case84 : (a 84).Prime :=
  fromWitness (seen := seen35) decoded35 84 131933262691 131933262697 11082394066097
    (19) (5) (3)
    [2, 0, 2, 5, 2]
    [5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, -2, 2, 3, 2, -2, 2, 359, 2, 3, 2, 61, 2, 47, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 31, 2, 3, 2, 1657, 2, 7, 2, 3, 2]
    [2, 0, 2, 3, 2, 21317, 2, 5, 2, 3, 2, 29, 2, 173, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 19, 2, 3, 2, 1193, 2, -2, 2, 3, 2, 13, 2, 5, 2, 3, 2, 11, 2, 23, 2, 3, 2, 5, 2, -2, 2, 3, 2, 17, 2, 67, 2, 3, 2, 199, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 293, 2, 601, 2, 3, 2, 5, 2, 7, 2, 3, 2, 127, 2, 11, 2, 3, 2, 23, 2, 61, 2, 3, 2, -2, 2, 5, 2, 3, 2, 19, 2, 6217, 2, 3, 2, 5, 2, 7541, 2, 3, 2, 13, 2, 109, 2, 3, 2, 59, 2, 7, 2, 3, 2, 101, 2, 5, 2, 3, 2, -2, 2, 503, 2, 3, 2, 5, 2, 13, 2, 3, 2, 71, 2, 97, 2, 3, 2, 7, 2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 41, 2, 7, 2, 3, 2, 5, 2, 4663, 2, 3, 2, 11, 2, 31, 2, 3, 2, 13997, 2, 23, 2, 3, 2, 29, 2, 5, 2, 3, 2, 7, 2, 719, 2, 3, 2, 5, 2, 131, 2, 3, 2, 2351, 2, 7, 2, 3, 2, 1621, 2, 9739, 2, 3, 2, 19, 2, 5, 2, 3, 2, 181, 2, 17, 2, 3, 2, 5, 2, 179, 2, 3, 2, 7, 2, -2, 2, 3, 2, 11, 2, -2, 2, 3, 2, -2, 2, 5, 2, 3, 2, 113, 2, 19, 2, 3, 2, 5, 2, 269, 2, 3, 2, 53, 2, -2, 2, 3, 2, 13, 2, 1559, 2, 3, 2, 7, 2, 5, 2, 3, 2, -2, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 83, 2, 13, 2, 3, 2, 31, 2, 29, 2, 3, 2, 11, 2, 5, 2, 3, 2, 37, 2, -2, 2, 3, 2, 5, 2, 23, 2, 3, 2, 67, 2, 17, 2, 3, 2, 19, 2, 7, 2, 3, 2, 61, 2, 5, 2, 3, 2, -2, 2, -2, 2, 3, 2, 5, 2, 11, 2, 3, 2, -2, 2, 59, 2, 3, 2, 7, 2, 31, 2, 3, 2, 23, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 73, 2, 3, 2, 2281, 2, 37, 2, 3, 2, 1811, 2, 389, 2, 3, 2, -2, 2, 5, 2, 3, 2, 7, 2, 331, 2, 3, 2, 5, 2, 1373, 2, 3, 2, -2, 2, 7, 2, 3, 2, 223, 2, 1237, 2, 3, 2, 13, 2, 5, 2, 3, 2, 10957, 2, -2, 2, 3, 2, 5, 2, -2, 2, 3, 2, 7, 2, 2243, 2, 3, 2, 13063]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case85 : (a 85).Prime :=
  fromWitness (seen := seen35) decoded35 85 1634886870341 1634886870349 138965383979647
    (3) (37) (5)
    [2, 0, 2, 3, 2, 37, 2]
    [2, 293, 2, 3, 2, 29, 2, 11, 2, 3, 2, -2, 2, 103, 2, 3, 2, 179, 2, 5, 2, 3, 2, 7, 2, 307, 2, 3, 2, 5, 2, 19, 2, 3, 2, 83, 2, 7, 2, 3, 2, 557, 2, 73, 2, 3, 2, 1877, 2, 5, 2, 3, 2, 53, 2, -2, 2, 3, 2, 5, 2, -2, 2, 3, 2, 7, 2, 17, 2, 3, 2, 61, 2, 11, 2, 3, 2, 23, 2, 5, 2, 3, 2, 47, 2, 13, 2, 3, 2, 5, 2, 2591, 2, 3, 2, 11, 2, -2, 2, 3, 2, 17, 2, 59, 2, 3, 2, 7, 2, 5, 2, 3, 2, 43, 2, -2, 2, 3, 2, 5, 2, 7, 2, 3, 2, 223, 2, 337, 2, 3, 2, 31, 2, 97, 2, 3, 2, 13, 2, 5, 2, 3, 2, 107, 2, 19, 2, 3, 2, 5, 2, -2, 2, 3, 2, 127, 2, 1423, 2, 3, 2, 11, 2, 7, 2, 3, 2, 79, 2, 5, 2, 3, 2, 6359, 2, 389, 2, 3, 2, 5, 2, 269, 2, 3, 2, 3319, 2, 1699, 2, 3, 2, 7, 2, 31, 2, 3, 2, 101, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 149, 2, 3, 2, 13, 2, 1429, 2, 3, 2, 19, 2, 41, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, -2, 2, 3, 2, 5, 2, 13, 2, 3, 2, 601, 2, 7, 2, 3, 2, -2, 2, 4483, 2, 3, 2, 2237, 2, 5, 2, 3, 2, -2, 2, 53, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, -2, 2, 3, 2, 131, 2, -2, 2, 3, 2, 37, 2, 5, 2, 3, 2, 11, 2, 29, 2, 3, 2, 5, 2, 991, 2, 3, 2, 17, 2, 23, 2, 3, 2, -2, 2, 191, 2, 3, 2, 7, 2, 5, 2, 3, 2, 9839, 2, 79, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2, 11, 2, 3, 2, -2, 2, 229, 2, 3, 2, 227, 2, 5, 2, 3, 2, 23, 2, 199, 2, 3, 2, 5, 2, 37, 2, 3, 2, 47, 2, 83, 2, 3, 2, 13, 2, 7, 2, 3, 2, -2, 2, 5, 2, 3, 2, 233, 2, 12281, 2, 3, 2, 5, 2, 71, 2, 3, 2, -2, 2, 13, 2, 3, 2, 7, 2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 761, 2, 7, 2, 3, 2, 5, 2, 15511, 2, 3, 2, 11, 2, -2, 2, 3, 2, 241, 2, -2, 2, 3, 2, 61, 2, 5, 2, 3, 2, 7, 2, 23, 2, 3, 2, 5, 2, 3853, 2, 3, 2, 4357, 2, 7, 2, 3, 2, 613, 2, -2, 2, 3, 2, 617, 2, 5, 2, 3, 2, 139, 2, 13, 2, 3, 2, 5, 2, 73, 2, 3, 2, 7, 2, 19, 2, 3, 2, 11, 2, 24473, 2, 3, 2, 67, 2, 5, 2, 3, 2, 31, 2, 1237, 2, 3, 2, 5, 2, -2, 2, 3, 2, 1031, 2, -2, 2, 3, 2, 97, 2, -2, 2, 3, 2, 7, 2, 5, 2, 3, 2, 71, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 193, 2, 3203, 2, 3, 2, 41, 2, 13, 2, 3, 2, 11, 2, 5, 2, 3, 2, 19, 2, 31, 2, 3, 2, 5, 2, 107, 2, 3, 2, 59, 2, 17, 2, 3, 2, 10739, 2, 7, 2, 3, 2, 211, 2, 5, 2, 3, 2, -2, 2, 5413, 2, 3, 2, 5, 2, 11, 2, 3, 2, 13, 2, -2, 2, 3, 2, 7, 2, 163, 2, 3, 2, 5623, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 9631, 2, 1097, 2, 3, 2, 79, 2, 29, 2, 3, 2, 47, 2, 5, 2, 3, 2, 7, 2, 4153, 2, 3, 2, 5, 2]
    [2, 0, 2, -2, 2, 7, 2, 3, 2, 2017, 2, 3089, 2, 3, 2, 19, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case86 : (a 86).Prime :=
  fromWitness (seen := seen35) decoded35 86 695906912290021 695906912290033 59847994456942823
    (15737) (13) (3)
    [2, 0, 2, 5, 2, 41, 2, 3, 2, 13, 2]
    [3, 2, 79, 2, 673, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 11, 2, 3, 2, 541, 2, 1471, 2, 3, 2, 17, 2, 5, 2, 3, 2, 853, 2, 10883, 2, 3, 2, 5, 2, 13, 2, 3, 2, -2, 2, 23, 2, 3, 2, 19, 2, 7, 2, 3, 2, 16061, 2, 5, 2, 3, 2, 73, 2, 29, 2, 3, 2, 5, 2, 53, 2, 3, 2, 101, 2, 151, 2, 3, 2, 7, 2, 11, 2, 3, 2, 137, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 599, 2, 3, 2, 11, 2, 1493, 2, 3, 2, 2287, 2, 139, 2, 3, 2, 397, 2, 5, 2, 3, 2, 7, 2, 227, 2, 3, 2, 5, 2, 97, 2, 3, 2, 179, 2, 7, 2, 3, 2, 809, 2, 9173, 2, 3, 2, 41, 2, 5, 2, 3, 2, -2, 2, -2, 2, 3, 2, 5, 2, 79, 2, 3, 2, 7, 2, -2, 2, 3, 2, 11, 2, 71, 2, 3, 2, 53, 2, 5, 2, 3, 2, 1499, 2, 23, 2, 3, 2, 5, 2, 977, 2, 3, 2, 127, 2, 13, 2, 3, 2, -2, 2, 19, 2, 3, 2, 7, 2, 5, 2, 3, 2, 17827, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, -2, 2, 89, 2, 3, 2, 17, 2, 31, 2, 3, 2, 11, 2, 5, 2, 3, 2, 2339, 2, -2, 2, 3, 2, 5, 2, -2, 2, 3, 2, -2, 2, -2, 2, 3, 2, 12781, 2, 7, 2, 3, 2, 17903, 2, 5, 2, 3, 2, 47, 2, 13, 2, 3, 2, 5, 2, 11, 2, 3, 2, -2, 2, 113, 2, 3, 2, 7, 2, 61, 2, 3, 2, 29, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 41, 2, 3, 2, 71, 2, 19, 2, 3, 2, -2, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 59, 2, 3, 2, 5, 2, -2, 2, 3, 2, -2, 2, 7, 2, 3, 2, -2, 2, 13, 2, 3, 2, 31, 2, 5, 2, 3, 2, 24179, 2, -2, 2, 3, 2, 5, 2, 1009, 2, 3, 2, 7, 2, 6131, 2, 3, 2, 2113, 2, 167, 2, 3, 2, 43, 2, 5, 2, 3, 2, 19, 2, 277, 2, 3, 2, 5, 2, 17, 2, 3, 2, 13, 2, -2, 2, 3, 2, 37, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, -2, 2, 571, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 157, 2, 3, 2, -2, 2, 181, 2, 3, 2, 1171, 2, 5, 2, 3, 2, 59, 2, 929, 2, 3, 2, 5, 2, 23, 2, 3, 2, 191, 2, 2473, 2, 3, 2, 29, 2, 7, 2, 3, 2, 79, 2, 5, 2, 3, 2, 13, 2, 37, 2, 3, 2, 5, 2, 3457, 2, 3, 2, 53, 2, 509, 2, 3, 2, 7, 2, 17, 2, 3, 2, 19, 2, 5, 2, 3, 2, 113, 2, 7, 2, 3, 2, 5, 2, 107, 2, 3, 2, 401, 2, 577, 2, 3, 2, 857, 2, -2, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, -2, 2, 3, 2, 47, 2, 7, 2, 3, 2, 13, 2, -2, 2, 3, 2, 11, 2, 5, 2, 3, 2, 859, 2, 103, 2, 3, 2, 5, 2, 271, 2, 3, 2, 7, 2, 13, 2, 3, 2, -2, 2, -2, 2, 3, 2, 631, 2, 5, 2, 3, 2, 8753, 2, 17, 2, 3, 2, 5, 2, 11, 2, 3, 2, -2, 2, 109, 2, 3, 2, 19, 2, 5843, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 79, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2, 73, 2, 3, 2, -2, 2, 25169, 2, 3, 2, -2, 2, 5, 2, 3, 2, 2311, 2, 13, 2, 3, 2, 5, 2, 149, 2, 3, 2, 173, 2, 11, 2, 3, 2, 101, 2, 7, 2, 3, 2, 863, 2, 5, 2, 3, 2, -2, 2, 811, 2, 3, 2, 5, 2, 269, 2, 3, 2, 641, 2, 17, 2, 3, 2, 7, 2, 97, 2, 3, 2, 13, 2, 5, 2, 3, 2, 953, 2, 7, 2, 3, 2, 5, 2, 43, 2, 3, 2, 19, 2, 23, 2, 3, 2, 17, 2, 11, 2, 3, 2, -2, 2, 5, 2, 3, 2, 7, 2, 67, 2, 3, 2, 5, 2, 29, 2, 3, 2, 11, 2, 7, 2, 3, 2, -2, 2, 19, 2, 3, 2, -2, 2, 5, 2, 3, 2, 23, 2, 281, 2, 3, 2, 5, 2, 31, 2, 3, 2, 7, 2, 3593, 2, 3, 2, 1091, 2, 41, 2, 3, 2, 59, 2, 5, 2, 3, 2, 53, 2, 3719, 2, 3, 2, 5, 2, 13, 2, 3, 2, -2, 2, 9209, 2, 3, 2, 11, 2, 263, 2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2, 4111, 2, 3, 2, 5, 2, 7, 2, 3, 2, 37, 2, -2, 2, 3, 2, 7639, 2, -2, 2, 3, 2, 1609, 2, 5, 2, 3, 2, 13, 2, 11, 2, 3, 2, 5, 2, 10433, 2, 3, 2, 41, 2, 19, 2, 3, 2, -2, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 43, 2, 233, 2, 3, 2, 5, 2, 17, 2, 3, 2, 31, 2, 1229, 2, 3, 2, 7, 2, -2, 2, 3, 2, -2, 2, 5, 2, 3, 2, 83, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 17, 2, 139, 2, 3, 2, 13, 2, 163, 2, 3, 2, 127, 2, 5, 2, 3, 2, 7, 2, 113, 2, 3, 2, 5, 2, 11353, 2, 3, 2, 12107, 2, 7, 2, 3, 2, -2, 2, 151, 2, 3, 2, 103, 2, 5, 2, 3, 2, 29, 2, 1951, 2, 3, 2, 5, 2, 19, 2, 3, 2, 7, 2, 11, 2, 3, 2, 373, 2, 17, 2, 3, 2]
    [2, 0, 2, 3, 2, 67, 2, 47, 2, 3, 2, 5, 2, -2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case87 : (a 87).Prime :=
  fromWitness (seen := seen35) decoded35 87 265112203 265112207 23064761663
    (53) (3) (3)
    [2, 0, 2]
    [2]
    [2, 0, 2, 3, 2, 37, 2, 7, 2, 3, 2, 5, 2, 101, 2, 3, 2, 13, 2, 41, 2, 3, 2, 11, 2, 379, 2, 3, 2, -2, 2, 5, 2, 3, 2, 7, 2, 31, 2, 3, 2, 5, 2, 13, 2, 3, 2, 79, 2, 7, 2, 3, 2, 47, 2, 29, 2, 3, 2, 947, 2, 5, 2, 3, 2, 71, 2, 11, 2, 3, 2, 5, 2, 211, 2, 3, 2, 7, 2, 37, 2, 3, 2, 17, 2, 12637, 2, 3, 2, 11, 2, 5, 2, 3, 2, 13, 2, 1061, 2, 3, 2, 5, 2, 23, 2, 3, 2, 109, 2, 197, 2, 3, 2, 29, 2, 1097, 2, 3, 2, 7, 2, 5, 2, 3, 2, 19, 2, 149, 2, 3, 2, 5, 2, 7, 2, 3, 2, -2, 2, 89, 2, 3, 2, 4721, 2, 523, 2, 3, 2, 23, 2, 5, 2, 3, 2, 11, 2, 269, 2, 3, 2, 5, 2, 19, 2, 3, 2, 1201, 2, 1381, 2, 3, 2, 13, 2, 7, 2, 3, 2, 281, 2, 5, 2, 3, 2, 17, 2, 83, 2, 3, 2, 5, 2, 23831, 2, 3, 2, 10321, 2, 11, 2, 3, 2, 7, 2, 79, 2, 3, 2, 43, 2, 5, 2, 3, 2, 101, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2, 37, 2, 29, 2, 3, 2, -2, 2, 673, 2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2, 53, 2, 3, 2, 5, 2, 17, 2, 3, 2, 139, 2, 7, 2, 3, 2, 1171, 2, 11, 2, 3, 2, -2, 2, 5, 2, 3, 2, 73, 2, 13, 2, 3, 2, 5, 2, 97, 2, 3, 2, 7, 2, 10867, 2, 3, 2, 353, 2, 43, 2, 3, 2, 22073, 2, 5, 2, 3, 2, 14153, 2, 59, 2, 3, 2, 5, 2, -2, 2, 3, 2, 89, 2, 733, 2, 3, 2, 227, 2, 109, 2, 3, 2, 7, 2, 5, 2, 3, 2, 47, 2, 179, 2, 3, 2, 5, 2, 7, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case88 : (a 88).Prime :=
  fromWitness (seen := seen35) decoded35 88 80127613636598568802188373 80127613636598568802188389 7051230000020674054592578141
    (7) (3) (7)
    [2, 0, 2, 173, 2, 19, 2, 3, 2, 11, 2, 5, 2, 3, 2]
    [5, 2, 409, 2, 3, 2, 13, 2, -2, 2, 3, 2, 7, 2, 19, 2, 3, 2, 43, 2, 5, 2, 3, 2, -2, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 79, 2, -2, 2, 3, 2, 37, 2, 103, 2, 3, 2, 2693, 2, 5, 2, 3, 2, 7, 2, 23, 2, 3, 2, 5, 2, 31, 2, 3, 2, 1367, 2, 7, 2, 3, 2, 83, 2, 59, 2, 3, 2, 2837, 2, 5, 2, 3, 2, 13, 2, -2, 2, 3, 2, 5, 2, -2, 2, 3, 2, 7, 2, 11, 2, 3, 2, 23, 2, 29, 2, 3, 2, 2971, 2, 5, 2, 3, 2, 1103, 2, 37, 2, 3, 2, 5, 2, -2, 2, 3, 2, 47, 2, 17, 2, 3, 2, 1399, 2, 19087, 2, 3, 2, 7, 2, 5, 2, 3, 2, 73, 2, 2039, 2, 3, 2, 5, 2, 7, 2, 3, 2, 967, 2, -2, 2, 3, 2, 13, 2, 11, 2, 3, 2, -2, 2, 5, 2, 3, 2, -2, 2, -2, 2, 3, 2, 5, 2, -2, 2, 3, 2, 11, 2, 13, 2, 3, 2, 59, 2, 7, 2, 3, 2, -2, 2, 5, 2, 3, 2, 19, 2, 163, 2, 3, 2, 5, 2, 101, 2, 3, 2, 127, 2, 89, 2, 3, 2, 7, 2, 229, 2, 3, 2, 199, 2, 5, 2, 3, 2, -2, 2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2, 53, 2, 31, 2, 3, 2, 11, 2, 23371, 2, 3, 2, 71, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 61, 2, 3, 2, 43, 2, 7, 2, 3, 2, 3659, 2, 2237, 2, 3, 2, 239, 2, 5, 2, 3, 2, 9491, 2, 11, 2, 3, 2, 5, 2, 15443, 2, 3, 2, 7, 2, 2129, 2, 3, 2, 149, 2, 47, 2, 3, 2, 11, 2, 5, 2, 3, 2, -2, 2, 461, 2, 3, 2, 5, 2, 17, 2, 3, 2, 29, 2, 37, 2, 3, 2, -2, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 4919, 2, 19, 2, 3, 2, 5, 2, 7, 2, 3, 2, 17, 2, 211, 2, 3, 2, 31, 2, -2, 2, 3, 2, 23, 2, 5, 2, 3, 2, 11, 2, 67, 2, 3, 2, 5, 2, -2, 2, 3, 2, 13, 2, -2, 2, 3, 2, -2, 2, 7, 2, 3, 2, 47, 2, 5, 2, 3, 2, 101, 2, 709, 2, 3, 2, 5, 2, 13, 2, 3, 2, 41, 2, 11, 2, 3, 2, 7, 2, 17, 2, 3, 2, -2, 2, 5, 2, 3, 2, 353, 2, 7, 2, 3, 2, 5, 2, 29, 2, 3, 2, 103, 2, 53, 2, 3, 2, 373, 2, 3373, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 683, 2, 3, 2, 5, 2, -2, 2, 3, 2, 37, 2, 7, 2, 3, 2, 3407, 2, 11, 2, 3, 2, 2969, 2, 5, 2, 3, 2, -2, 2, 593, 2, 3, 2, 5, 2, 2539, 2, 3, 2, 7, 2, -2, 2, 3, 2, 2593, 2, 173, 2, 3, 2, -2, 2, 5, 2, 3, 2, 43, 2, 17, 2, 3, 2, 5, 2, 71, 2, 3, 2, 19, 2, 137, 2, 3, 2, 13, 2, -2, 2, 3, 2, 7, 2, 5, 2, 3, 2, 53, 2, 107, 2, 3, 2, 5, 2, 7, 2, 3, 2, 293, 2, 13, 2, 3, 2, 11, 2, 19, 2, 3, 2, -2, 2, 5, 2, 3, 2, -2, 2, 47, 2, 3, 2, 5, 2, 97, 2, 3, 2, 4657, 2, 23, 2, 3, 2, 271, 2, 7, 2, 3, 2, -2, 2, 5, 2, 3, 2, -2, 2, 11, 2, 3, 2, 5, 2, 2579, 2, 3, 2, -2, 2, 17, 2, 3, 2, 7, 2, -2, 2, 3, 2, 11, 2, 5, 2, 3, 2, 23, 2, 7, 2, 3, 2, 5, 2, 103, 2, 3, 2, 331, 2, 79, 2, 3, 2, 17, 2, -2, 2, 3, 2, 5749, 2, 5, 2, 3, 2, 7, 2, -2, 2, 3, 2, 5, 2, 11, 2, 3, 2, 911, 2, 7, 2, 3, 2, 1291, 2, 599, 2, 3, 2, 13, 2, 5, 2, 3, 2, 11, 2, 21341, 2, 3, 2, 5, 2, 10559, 2, 3, 2, 7, 2, 73, 2, 3, 2, -2, 2, 13, 2, 3, 2, 3491, 2, 5, 2, 3, 2, 31, 2, 23, 2, 3, 2, 5, 2, 89, 2, 3, 2, 7297, 2, 11, 2, 3, 2, 439, 2, 109, 2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2, 53, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 67, 2, 3, 2, 23, 2, 1823, 2, 3, 2, -2, 2, 5, 2, 3, 2, -2, 2, 31, 2, 3, 2, 5, 2, 13, 2, 3, 2, -2, 2, 101, 2, 3, 2, 137, 2, 7, 2, 3, 2, -2, 2, 5, 2, 3, 2, -2, 2, 41, 2, 3, 2, 5, 2, 17, 2, 3, 2, 11, 2, 1907, 2, 3, 2, 7, 2, -2, 2, 3, 2, 29, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 619, 2, 3, 2, 17, 2, 43, 2, 3, 2, 53, 2, 23, 2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2, 359, 2, 3, 2, 5, 2, 83, 2, 3, 2, -2, 2, 7, 2, 3, 2, 11, 2, -2, 2, 3, 2, 41, 2, 5, 2, 3, 2, 10333, 2, 19, 2, 3, 2, 5, 2, -2, 2, 3, 2, 7, 2, 311, 2, 3, 2, 13, 2, 17, 2, 3, 2, 157, 2, 5, 2, 3, 2, 27883, 2, 11, 2, 3, 2, 5, 2, 223, 2, 3, 2, 641, 2, 13, 2, 3, 2, 47, 2, 29, 2, 3, 2, 7, 2, 5, 2, 3, 2, 79, 2, 457, 2, 3, 2, 5, 2, 7, 2, 3, 2, -2, 2, 8147, 2, 3, 2, 19, 2, 37, 2, 3, 2, -2, 2, 5, 2, 3, 2, 4813, 2, 3511, 2, 3, 2, 5, 2, 11, 2, 3, 2, 5417, 2, 3323, 2, 3, 2, 29, 2, 7, 2, 3, 2, -2, 2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2, 241, 2, 3, 2, 67, 2, 26111, 2, 3, 2, 7, 2, -2, 2, 3, 2, 23, 2, 5, 2, 3, 2, 103, 2, 7, 2, 3, 2, 5, 2, 41, 2, 3, 2, -2, 2, 11, 2, 3, 2, 499, 2, 53, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, -2, 2, 3, 2, 5, 2, 10321, 2, 3, 2, 19, 2, 7, 2, 3, 2, 277, 2, 13, 2, 3, 2, 14071, 2, 5, 2, 3, 2, -2, 2, 43, 2, 3, 2, 5, 2, 79, 2, 3, 2, 7, 2, 17, 2, 3, 2, 37, 2, 11, 2, 3, 2, 523, 2, 5, 2, 3, 2, 41, 2, 73, 2, 3, 2, 5, 2, -2, 2, 3, 2, 11, 2, 31, 2, 3, 2, 17, 2, 97, 2, 3, 2, 7, 2, 5, 2, 3, 2, 337, 2, -2, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2, 107, 2, 3, 2, 211, 2, -2, 2, 3, 2, 433, 2, 5, 2, 3, 2, 197, 2, 37, 2, 3, 2, 5, 2, 127, 2, 3, 2, 5737, 2, -2, 2, 3, 2, 11, 2, 7, 2, 3, 2, 61, 2, 5, 2, 3, 2, 13, 2, 139, 2, 3, 2, 5, 2, 157, 2, 3, 2, 2663, 2, 19, 2, 3, 2, 7, 2, -2, 2, 3, 2, -2, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 113, 2, 3, 2, 421, 2, 23, 2, 3, 2, 31, 2, 431, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2]
    [2, 0, 2, 5, 2, 29, 2, 3, 2, -2, 2, 7, 2, 3, 2, 13, 2, 797, 2, 3, 2, 20857, 2, 5, 2, 3, 2, 19, 2, -2, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 13, 2, 3, 2, 151, 2, 31, 2, 3, 2, 167, 2, 5, 2, 3, 2, 11, 2, 2293, 2, 3, 2, 5, 2, 19, 2, 3, 2, 17, 2, -2, 2, 3, 2, -2, 2, 43, 2, 3, 2, 7, 2, 5, 2, 3, 2, 2393, 2, -2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case89 : (a 89).Prime :=
  fromWitness (seen := seen35) decoded35 89 1452816793 1452816797 129300694603
    (43) (3) (13)
    [2, 0, 2]
    [2, 7, 2, 3, 2, 467, 2, 5, 2, 3, 2, 11, 2, 53, 2, 3, 2, 5, 2, 101, 2, 3, 2, 13, 2]
    [2, 0, 2, 7, 2, -2, 2, 3, 2, 23, 2, 5, 2, 3, 2, 31, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 6763, 2, 11, 2, 3, 2, 1447, 2, 41, 2, 3, 2, 907, 2, 5, 2, 3, 2, 7, 2, 787, 2, 3, 2, 5, 2, 43, 2, 3, 2, 19, 2, 7, 2, 3, 2, 137, 2, 1171, 2, 3, 2, 1289, 2, 5, 2, 3, 2, 13, 2, 31, 2, 3, 2, 5, 2, -2, 2, 3, 2, 7, 2, 313, 2, 3, 2, 53, 2, 11, 2, 3, 2, 5503, 2, 5, 2, 3, 2, 2293, 2, 211, 2, 3, 2, 5, 2, 47, 2, 3, 2, 11, 2, 17, 2, 3, 2, 37, 2, 1381, 2, 3, 2, 7, 2, 5, 2, 3, 2, -2, 2, 59, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2, 103, 2, 3, 2, 13, 2, 317, 2, 3, 2, 29, 2, 5, 2, 3, 2, -2, 2, 311, 2, 3, 2, 5, 2, 727, 2, 3, 2, 61, 2, 13, 2, 3, 2, 11, 2, 7, 2, 3, 2, -2, 2, 5, 2, 3, 2, 101, 2, 37, 2, 3, 2, 5, 2, 15227, 2, 3, 2, 47, 2, 19, 2, 3, 2, 7, 2, 337, 2, 3, 2, 401, 2, 5, 2, 3, 2, 43, 2, 7, 2, 3, 2, 5, 2, 71, 2, 3, 2, 8951, 2, 23, 2, 3, 2, 4513, 2, 263, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 31, 2, 3, 2, 499, 2, 7, 2, 3, 2, -2, 2, 29, 2, 3, 2, -2, 2, 5, 2, 3, 2, 19, 2, 193, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 61, 2, 3, 2, 347, 2, 53, 2, 3, 2, 13, 2, 5, 2, 3, 2, 11, 2, -2, 2, 3, 2, 5, 2, 17, 2, 3, 2, -2, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case90 : (a 90).Prime :=
  fromWitness (seen := seen35) decoded35 90 30659085382741 30659085382747 2759317684446707
    (11) (5) (3)
    [2, 0, 2, 5, 2]
    [257, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, -2, 2, 3, 2]
    [2, 0, 2, 3, 2, 13, 2, 5, 2, 3, 2, 11, 2, 103, 2, 3, 2, 5, 2, 9907, 2, 3, 2, 61, 2, 29, 2, 3, 2, -2, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 31, 2, 19, 2, 3, 2, 5, 2, 7, 2, 3, 2, -2, 2, 11, 2, 3, 2, 1201, 2, 17, 2, 3, 2, 67, 2, 5, 2, 3, 2, 149, 2, 47, 2, 3, 2, 5, 2, -2, 2, 3, 2, 13, 2, 131, 2, 3, 2, 587, 2, 7, 2, 3, 2, 17, 2, 5, 2, 3, 2, 23, 2, 31, 2, 3, 2, 5, 2, 13, 2, 3, 2, -2, 2, -2, 2, 3, 2, 7, 2, 11, 2, 3, 2, -2, 2, 5, 2, 3, 2, 23603, 2, 7, 2, 3, 2, 5, 2, 251, 2, 3, 2, 11, 2, 61, 2, 3, 2, -2, 2, 73, 2, 3, 2, 37, 2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 5, 2, 331, 2, 3, 2, 43, 2, 7, 2, 3, 2, 809, 2, -2, 2, 3, 2, 41, 2, 5, 2, 3, 2, 2129, 2, 23, 2, 3, 2, 5, 2, 29, 2, 3, 2, 7, 2, 449, 2, 3, 2, 11, 2, -2, 2, 3, 2, 1871, 2, 5, 2, 3, 2, 5347, 2, 137, 2, 3, 2, 5, 2, 37, 2, 3, 2, 19, 2, 811, 2, 3, 2, 13, 2, 6653, 2, 3, 2, 7, 2, 5, 2, 3, 2, 4423, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 487, 2, 13, 2, 3, 2, 11959, 2, 19, 2, 3, 2, 11, 2, 5, 2, 3, 2, 337, 2, -2, 2, 3, 2, 5, 2, 31, 2, 3, 2, 4733, 2, 1063, 2, 3, 2, 17, 2, 7, 2, 3, 2, 379, 2, 5, 2, 3, 2, 239, 2, -2, 2, 3, 2, 5, 2, 11, 2, 3, 2, -2, 2, 101, 2, 3, 2, 7, 2, 23, 2, 3, 2, 431, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 41, 2, 3, 2, -2, 2, 47, 2, 3, 2, 1031, 2, 541, 2, 3, 2, 7001, 2, 5, 2, 3, 2, 7, 2, 29, 2, 3, 2, 5, 2, -2, 2, 3, 2, -2, 2, 7, 2, 3, 2, 61, 2, 59, 2, 3, 2, 13, 2, 5, 2, 3, 2, 17, 2, 9631, 2, 3, 2, 5, 2, 461, 2, 3, 2, 7, 2, 83, 2, 3, 2, 269, 2, 13, 2, 3, 2, 79, 2, 5, 2, 3, 2, 29, 2, 227, 2, 3, 2, 5, 2, 977, 2, 3, 2, 73, 2, 109, 2, 3, 2, 47, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 19, 2, -2, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 31, 2, 3, 2, 383, 2, 421, 2, 3, 2, 127, 2, 5, 2, 3, 2, -2, 2, -2, 2, 3, 2, 5, 2, 13, 2, 3, 2, 17, 2, -2, 2, 3, 2, 59, 2, 7, 2, 3, 2, 23, 2, 5, 2, 3, 2, 443]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case91 : (a 91).Prime :=
  fromWitness (seen := seen35) decoded35 91 8057306943001717 8057306943001721 733214931813156589
    (5) (3) (29)
    [2, 0, 2]
    [2, 3, 2, 103, 2, 19, 2, 3, 2, -2, 2, -2, 2, 3, 2, 23, 2, 5, 2, 3, 2, 7253, 2, 2531, 2, 3, 2, 5, 2, 1553, 2, 3, 2, 4507, 2, 337, 2, 3, 2, 11, 2, 7, 2, 3, 2, 1777, 2, 5, 2, 3, 2, 13, 2, 17, 2, 3, 2, 5, 2, 73, 2, 3, 2, 617, 2, 1879, 2, 3, 2, 7, 2, -2, 2, 3, 2, 131, 2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2, -2, 2, 3, 2, 151, 2, 367, 2, 3, 2, 491, 2, -2, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 43, 2, 3, 2, 5, 2, 19, 2, 3, 2, 5563, 2, 7, 2, 3, 2, 13, 2, 1361, 2, 3, 2, -2, 2, 5, 2, 3, 2, 743, 2, 127, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 13, 2, 3, 2, 653, 2, 37, 2, 3, 2, 29, 2, 5, 2, 3, 2, 11, 2, 59, 2, 3, 2, 5, 2, 71, 2, 3, 2, -2, 2, 3541, 2, 3, 2, 17, 2, 463, 2, 3, 2, 7, 2, 5, 2, 3, 2, 1187, 2, 197, 2, 3, 2, 5, 2, 7, 2, 3, 2, 83, 2, 11, 2, 3, 2, -2, 2, 199, 2, 3, 2, 599, 2, 5, 2, 3, 2, 29663, 2, 13, 2, 3, 2, 5, 2, 19853, 2, 3, 2, 479, 2, 23, 2, 3, 2, -2, 2, 7, 2, 3, 2, 53, 2, 5, 2, 3, 2, 137, 2, -2, 2, 3, 2, 5, 2, -2, 2, 3, 2, 11171, 2, 1993, 2, 3, 2, 7, 2, 11, 2, 3, 2, 13, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, -2, 2, 3, 2, 11, 2, -2, 2, 3, 2, 19, 2, 13, 2, 3, 2, -2, 2, 5, 2, 3, 2, 7, 2, -2, 2, 3, 2, 5, 2, -2, 2, 3, 2, 8627, 2, 7, 2, 3, 2, 29, 2]
    [2, 0, 2, 181, 2, 5, 2, 3, 2, 73, 2, -2, 2, 3, 2, 5, 2, 17, 2, 3, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case92 : (a 92).Prime :=
  fromWitness (seen := seen35) decoded35 92 855016418596259 855016418596267 78661510510855829
    (3) (5) (3)
    [2, 0, 2, 3, 2, 5, 2]
    []
    [2, 0, 2, 3, 2, 5, 2, 2663, 2, 3, 2, 109, 2, 197, 2, 3, 2, 101, 2, 383, 2, 3, 2, 7, 2, 5, 2, 3, 2, 19, 2, 2393, 2, 3, 2, 5, 2, 7, 2, 3, 2, 8819, 2, 17, 2, 3, 2, 11, 2, 71, 2, 3, 2, 13, 2, 5, 2, 3, 2, 277, 2, 773, 2, 3, 2, 5, 2, 19, 2, 3, 2, 37, 2, -2, 2, 3, 2, 17, 2, 7, 2, 3, 2, 157, 2, 5, 2, 3, 2, 829, 2, 11, 2, 3, 2, 5, 2, 41, 2, 3, 2, -2, 2, 79, 2, 3, 2, 7, 2, 67, 2, 3, 2, 11, 2, 5, 2, 3, 2, 113, 2, 7, 2, 3, 2, 5, 2, 9209, 2, 3, 2, 13, 2, 5591, 2, 3, 2, 1129, 2, 281, 2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2, 29, 2, 3, 2, 5, 2, 11, 2, 3, 2, 43, 2, 7, 2, 3, 2, 7883, 2, 89, 2, 3, 2, 179, 2, 5, 2, 3, 2, 11, 2, 19, 2, 3, 2, 5, 2, -2, 2, 3, 2, 7, 2, 14033, 2, 3, 2, 6803, 2, 3167, 2, 3, 2, 271, 2, 5, 2, 3, 2, 13, 2, 1367, 2, 3, 2, 5, 2, -2, 2, 3, 2, 317, 2, 11, 2, 3, 2, 1163, 2, 109, 2, 3, 2, 7, 2, 5, 2, 3, 2, -2, 2, 719, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2, 4967, 2, 3, 2, 19, 2, 4597, 2, 3, 2, 83, 2, 5, 2, 3, 2, -2, 2, 3449, 2, 3, 2, 5, 2, 1619, 2, 3, 2, 17, 2, 467, 2, 3, 2, 13, 2, 7, 2, 3, 2, 37, 2, 5, 2, 3, 2, 31, 2, 2269, 2, 3, 2, 5, 2, 1069, 2, 3, 2, 11, 2, 13, 2, 3, 2, 7, 2, 149, 2, 3, 2, -2, 2, 5, 2, 3, 2, -2, 2, 7, 2, 3, 2, 5, 2, 73, 2, 3, 2, 59, 2, 23, 2, 3, 2, 89, 2, 17, 2, 3, 2, 2549, 2, 5, 2, 3, 2, 7, 2, 31, 2, 3, 2, 5, 2, 37, 2, 3, 2, 19, 2, 7, 2, 3, 2, 11, 2, 10459, 2, 3, 2, 17, 2, 5, 2, 3, 2, 23, 2, 13, 2, 3, 2, 5, 2, 157, 2, 3, 2, 7, 2, 53, 2, 3, 2, 197, 2, 19, 2, 3, 2, -2, 2, 5, 2, 3, 2, 43, 2, 11, 2, 3, 2, 5, 2, 1747, 2, 3, 2, 1289, 2, 139, 2, 3, 2, 18787, 2, 131, 2, 3, 2, 7, 2, 5, 2, 3, 2, 163, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 47, 2, -2, 2, 3, 2, 401, 2, 13, 2, 3, 2, 181, 2, 5, 2, 3, 2, -2, 2, 23, 2, 3, 2, 5, 2, 11, 2, 3, 2, -2, 2, 743, 2, 3, 2, 661, 2, 7, 2, 3, 2, -2, 2, 5, 2, 3, 2, 11, 2, 67, 2, 3, 2, 5, 2, -2, 2, 3, 2, 13, 2, 19, 2, 3, 2, 7, 2, -2, 2, 3, 2, 739, 2, 5, 2, 3, 2, 761, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 3217, 2, 11, 2, 3, 2, 29, 2, 1031, 2, 3, 2, 13327, 2, 5, 2, 3, 2, 7, 2, 113, 2, 3, 2, 5, 2, 59, 2, 3, 2, -2, 2, 7, 2, 3, 2, 17, 2, 37, 2, 3, 2, -2, 2, 5, 2, 3, 2, 13, 2, 15263, 2, 3, 2, 5, 2, 2633, 2, 3, 2, 7, 2, 277, 2, 3, 2, 71, 2, 11, 2, 3, 2, 101, 2, 5, 2, 3, 2, 73, 2, 619, 2, 3, 2, 5, 2, 19, 2, 3, 2, 11, 2, 613, 2, 3, 2, 3191, 2, 47, 2, 3, 2, 7, 2, 5, 2, 3, 2, -2, 2, -2, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31, 2, 29, 2, 3, 2, 13, 2, 61, 2, 3, 2, 2153, 2, 5, 2, 3, 2, 17, 2, -2, 2, 3, 2, 5, 2, -2, 2, 3, 2, 131, 2, 13, 2, 3, 2, 11, 2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, -2, 2, 53, 2, 3, 2, 5, 2, 251, 2, 3, 2, 29, 2, 31]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case93 : (a 93).Prime :=
  fromWitness (seen := seen35) decoded35 93 100474118663 100474118669 9344093035661
    (3) (3) (3)
    [2, 0, 2, 3, 2]
    [2]
    [2, 0, 2, 3, 2, 13, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, -2, 2, 19, 2, 3, 2, 5, 2, 17, 2, 3, 2, 29, 2, 13, 2, 3, 2, 7, 2, 53, 2, 3, 2, 37, 2, 5, 2, 3, 2, 179, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 17, 2, 293, 2, 3, 2, -2, 2, 43, 2, 3, 2, 11177, 2, 5, 2, 3, 2, 7, 2, 557, 2, 3, 2, 5, 2, 59, 2, 3, 2, 587, 2, 7, 2, 3, 2, 19, 2, -2, 2, 3, 2, 11437, 2, 5, 2, 3, 2, -2, 2, 13, 2, 3, 2, 5, 2, 23, 2, 3, 2, 7, 2, 11, 2, 3, 2, 67, 2, 17, 2, 3, 2, 241, 2, 5, 2, 3, 2, 73, 2, -2, 2, 3, 2, 5, 2, 29, 2, 3, 2, 5953, 2, 3677, 2, 3, 2, -2, 2, 283, 2, 3, 2, 7, 2, 5, 2, 3, 2, 173, 2, 41, 2, 3, 2, 5, 2, 7, 2, 3, 2, -2, 2, 14009, 2, 3, 2, 1459, 2, 11, 2, 3, 2, 839, 2, 5, 2, 3, 2, 239, 2, 83, 2, 3, 2, 5, 2, 61, 2, 3, 2, 11, 2, 863, 2, 3, 2, 257, 2, 7, 2, 3, 2, 9473, 2, 5, 2, 3, 2, 103, 2, 17, 2, 3, 2, 5, 2, 2437, 2, 3, 2, 13, 2, 349, 2, 3, 2, 7, 2, 19, 2, 3, 2, 41, 2, 5, 2, 3, 2, 1367, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, -2, 2, 101, 2, 3, 2, 11, 2, 223, 2, 3, 2, 181, 2, 5, 2, 3, 2, 7, 2, -2, 2, 3, 2, 5, 2, 79, 2, 3, 2, 23, 2, 7, 2, 3, 2, 601, 2, 31, 2, 3, 2, -2, 2, 5, 2, 3, 2, 13, 2, 11, 2, 3, 2, 5, 2, 43, 2, 3, 2, 7, 2, 17, 2, 3, 2, 617, 2, 37, 2, 3, 2, 11, 2, 5, 2, 3, 2, 137, 2, 317, 2, 3, 2, 5, 2, 53, 2, 3, 2, 157, 2, 19, 2, 3, 2, 17, 2, -2, 2, 3, 2, 7, 2, 5, 2, 3, 2, 29, 2, 7577, 2, 3, 2, 5, 2, 7, 2, 3, 2, 149, 2, 23, 2, 3, 2, 13, 2, 127, 2, 3, 2, 47, 2, 5, 2, 3, 2, 11, 2, 491, 2, 3, 2, 5, 2, 41, 2, 3, 2, 1091, 2, 13, 2, 3, 2, -2, 2, 7, 2, 3, 2, 31, 2, 5, 2, 3, 2, 19, 2, 59, 2, 3, 2, 5, 2, 683, 2, 3, 2, 61, 2, 11, 2, 3, 2, 7, 2, 6917, 2, 3, 2, 53, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2, 71, 2, 337, 2, 3, 2, 37, 2, -2, 2, 3, 2, 499, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 677, 2, 3, 2, 97, 2, 7, 2, 3, 2, 883, 2, 11, 2, 3, 2, -2, 2, 5, 2, 3, 2, 67, 2, 23, 2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2, 2789, 2, 3, 2, 107, 2, 691, 2, 3, 2, 13, 2, 5, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case94 : (a 94).Prime :=
  fromWitness (seen := seen35) decoded35 94 1063829787234043640945115066763 1063829787234043640945115066769 100000000000000102248840816275839
    (13) (11) (7)
    [2, 0, 2, 11, 2]
    [31, 2, 5, 2, 3, 2, 13, 2, 137, 2, 3, 2, 5, 2, 59, 2, 3, 2, 2129, 2, -2, 2, 3, 2, 17, 2, 73, 2, 3, 2, 7, 2, 5, 2, 3, 2, 19, 2, 9323, 2, 3, 2, 5, 2, 7, 2, 3, 2, 41, 2, 67, 2, 3, 2, 131, 2, 11, 2, 3, 2, 24223, 2, 5, 2, 3, 2, 53, 2, 139, 2, 3, 2, 5, 2, 19, 2, 3, 2, 11, 2, -2, 2, 3, 2, 13, 2, 7, 2, 3, 2, -2, 2, 5, 2, 3, 2, 419, 2, -2, 2, 3, 2, 5, 2, 1553, 2, 3, 2, 23, 2, 13, 2, 3, 2, 7, 2]
    [2, 0, 2, -2, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, -2, 2, 3, 2, -2, 2, 47, 2, 3, 2, 11, 2, 127, 2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2, 751, 2, 3, 2, 5, 2, -2, 2, 3, 2, -2, 2, 7, 2, 3, 2, 1871, 2, 83, 2, 3, 2, 29, 2, 5, 2, 3, 2, 31, 2, 11, 2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2, 23, 2, 3, 2, 1091, 2, -2, 2, 3, 2, 11, 2, 5, 2, 3, 2, 3257, 2, 7963, 2, 3, 2, 5, 2, 797, 2, 3, 2, 17, 2, 103, 2, 3, 2, 47, 2, 503, 2, 3, 2, 7, 2, 5, 2, 3, 2, 23, 2, 31, 2, 3, 2, 5, 2, 7, 2, 3, 2, -2, 2, 569, 2, 3, 2, 19, 2, 13, 2, 3, 2, 2557, 2, 5, 2, 3, 2, 11, 2, 53, 2, 3, 2, 5, 2, 1307, 2, 3, 2, 61, 2, 313, 2, 3, 2, 41, 2, 7, 2, 3, 2, 37, 2, 5, 2, 3, 2, 317, 2, 1087, 2, 3, 2, 5, 2, 43, 2, 3, 2, 13, 2, 11, 2, 3, 2, 7, 2, -2, 2, 3, 2, 17, 2, 5, 2, 3, 2, 24767, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 179, 2, 17231, 2, 3, 2, 29, 2, 227, 2, 3, 2, 269, 2, 5, 2, 3, 2, 7, 2, 59, 2, 3, 2, 5, 2, 37, 2, 3, 2, 19, 2, 7, 2, 3, 2, 23, 2, 11, 2, 3, 2, -2, 2, 5, 2, 3, 2, 13, 2, 17, 2, 3, 2, 5, 2, 487, 2, 3, 2, 7, 2, 61, 2, 3, 2, 1249, 2, 19, 2, 3, 2, -2, 2, 5, 2, 3, 2, 193, 2, -2, 2, 3, 2, 5, 2, 31, 2, 3, 2, -2, 2, -2, 2, 3, 2, -2, 2, 277, 2, 3, 2, 7, 2, 5, 2, 3, 2, -2, 2, 41, 2, 3, 2, 5, 2, 7, 2, 3, 2, 463, 2, 29, 2, 3, 2, 11, 2, 23, 2, 3, 2, 1301, 2, 5, 2, 3, 2, 43, 2, -2, 2, 3, 2, 5, 2, 739, 2, 3, 2, -2, 2, 13, 2, 3, 2, 191, 2, 7, 2, 3, 2, 347, 2, 5, 2, 3, 2, 47, 2, 11, 2, 3, 2, 5, 2, 4001, 2, 3, 2, 29, 2, 19, 2, 3, 2, 7, 2, -2, 2, 3, 2, 11, 2, 5, 2, 3, 2, 167, 2, 7, 2, 3, 2, 5, 2, -2, 2, 3, 2, 31, 2, -2, 2, 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case95 : (a 95).Prime :=
  fromWitness (seen := seen35) decoded35 95 737887877113 737887877119 70099348325843
    (7) (659) (3)
    [2, 0, 2, 659, 2]
    [2, 461, 2, 3, 2, 7, 2, 11, 2, 3, 2, 13, 2, 37, 2, 3, 2, 18077, 2, 5, 2, 3, 2, 1933, 2, 31, 2, 3, 2, 5, 2, 167, 2, 3, 2, 47, 2, 13, 2, 3, 2, 1993, 2, 17, 2, 3, 2, 7, 2, 5, 2, 3, 2, 683, 2, 229, 2, 3, 2, 5, 2, 7, 2, 3, 2, 139, 2, 631, 2, 3, 2, 73, 2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 193, 2, 101, 2, 3, 2, 5, 2, 137, 2, 3, 2, 11, 2, 547, 2, 3, 2, 109, 2, 7, 2, 3, 2]
    [2, 0, 2, 3, 2, 19, 2, 13, 2, 3, 2, 5, 2, 97, 2, 3, 2, 43, 2, 71, 2, 3, 2, 7, 2, 4363, 2, 3, 2, 89, 2, 5, 2, 3, 2, 67, 2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2, -2, 2, -2, 2, 3, 2, 11, 2, -2, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 41, 2, 3, 2, 5, 2, 103, 2, 3, 2, 347, 2, 7, 2, 3, 2, 79, 2, 13, 2, 3, 2, 373, 2, 5, 2, 3, 2, 29, 2, 11, 2, 3, 2, 5, 2, 31, 2, 3, 2, 7, 2, 73, 2, 3, 2, 349, 2, 47, 2, 3, 2, 11, 2, 5, 2, 3, 2, 23, 2, 37, 2, 3, 2, 5, 2, 439, 2, 3, 2, 13, 2, 17, 2, 3, 2, -2, 2, -2, 2, 3, 2, 7, 2, 5, 2, 3, 2, -2, 2, 19, 2, 3, 2, 5, 2, 7, 2, 3, 2, 199, 2, 67, 2, 3, 2, 17, 2, 14983, 2, 3, 2, 101, 2, 5, 2, 3, 2, 11, 2, -2, 2, 3, 2, 5, 2, -2, 2, 3, 2, 59, 2, 149, 2, 3, 2, 53, 2, 7, 2, 3, 2, 47, 2, 5, 2, 3, 2, 13, 2, 23, 2, 3, 2, 5, 2, -2, 2, 3, 2, 31, 2, 11, 2, 3, 2, 7, 2, 139, 2, 3, 2, 641, 2, 5, 2, 3, 2, 15061, 2, 7, 2, 3, 2, 5, 2, -2, 2, 3, 2, 137, 2, 1181, 2, 3, 2, 23, 2, -2, 2, 3, 2, 29, 2, 5, 2, 3, 2, 7, 2, -2, 2, 3, 2, 5, 2, 5581, 2, 3, 2, -2, 2, 7, 2, 3, 2, 13, 2, 11, 2, 3, 2, 2221, 2, 5, 2, 3, 2, 29027, 2, 61, 2, 3, 2, 5, 2, 41, 2, 3, 2, 7, 2, 13, 2, 3, 2, -2, 2, 127, 2, 3, 2, 397, 2, 5, 2, 3, 2, 2909, 2, 4079, 2, 3, 2, 5, 2, 17, 2, 3, 2, 19, 2, 37, 2, 3, 2, 389, 2, 23, 2, 3, 2, 7, 2, 5, 2, 3, 2, -2, 2, 197, 2, 3, 2, 5, 2, 7, 2, 3, 2, 17, 2, -2, 2, 3, 2, 11, 2, 19, 2, 3, 2, 1999, 2, 5, 2, 3, 2, 41, 2, 13, 2, 3, 2, 5, 2, 7573, 2, 3, 2, 3313, 2, 8263, 2, 3, 2, 31, 2, 7, 2, 3, 2, 223, 2, 5, 2, 3, 2, 739, 2, 11, 2, 3, 2, 5, 2, 59, 2, 3, 2, 67, 2, 257, 2, 3, 2, 7, 2, 17, 2, 3, 2, 11, 2, 5, 2, 3, 2, 1613, 2, 7, 2, 3, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case96 : (a 96).Prime :=
  fromWitness (seen := seen35) decoded35 96 45194003773 45194003779 4338624362729
    (7) (13) (3)
    [2, 0, 2, 13, 2]
    [17, 2, 3, 2, -2, 2, 5, 2, 3, 2, 7, 2, 47, 2, 3, 2, 5, 2, 191, 2, 3, 2, 127, 2, 7, 2, 3, 2, 11, 2, 347, 2, 3, 2, 17, 2, 5, 2, 3, 2, 257, 2, 23, 2, 3, 2, 5, 2, 27103, 2, 3, 2, 7, 2, 37, 2, 3, 2, 13, 2, 43, 2, 3, 2, 97, 2, 5, 2, 3, 2, 653, 2, 11, 2, 3, 2, 5, 2, 787, 2, 3, 2, 179, 2, 13, 2, 3, 2, 23, 2, 29, 2, 3, 2, 7, 2, 5, 2, 3, 2, 27457, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31, 2, -2, 2, 3, 2, -2, 2, -2, 2, 3, 2, 1009, 2, 5, 2, 3, 2, 73, 2, 16741, 2, 3, 2, 5, 2, 11, 2, 3, 2, 139, 2, 887, 2, 3, 2, 29, 2, 7, 2, 3, 2, 10663, 2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2, -2, 2, 3, 2, -2, 2, 31, 2, 3, 2, 7, 2, 23, 2, 3, 2, -2, 2, 5, 2, 3, 2, 701, 2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2, 37, 2, 11, 2, 3, 2, 971, 2, 349, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 53, 2, 3, 2, 5, 2, 59, 2, 3, 2, 41, 2, 7, 2, 3, 2, 17, 2, 13, 2, 3, 2, -2, 2, 5, 2, 3, 2, -2, 2, 311, 2, 3, 2, 5, 2, 97, 2, 3, 2, 7, 2, 29, 2, 3, 2, 71, 2, 11, 2, 3, 2, 19, 2, 5, 2, 3, 2, 61, 2, 1597, 2, 3, 2, 5, 2, 2011, 2, 3, 2, 11, 2, 47, 2, 3, 2, 31, 2, 6907, 2, 3, 2, 7, 2, 5, 2, 3, 2, 113, 2, 19, 2, 3, 2, 5, 2, 7, 2, 3, 2, 29, 2, 131, 2, 3, 2, 53, 2, 1607, 2, 3, 2, 409, 2, 5, 2, 3, 2, 17, 2, 10789, 2, 3, 2, 5, 2, 101, 2, 3, 2, 193, 2, 331, 2, 3, 2, 11, 2, 7, 2, 3, 2, 23, 2, 5, 2, 3, 2, 13, 2, 103, 2, 3, 2, 5, 2, 2879, 2, 3, 2, 79, 2, 173, 2, 3, 2, 7, 2, 1489, 2, 3, 2, -2, 2, 5, 2, 3, 2, 191, 2, 7, 2, 3, 2, 5, 2, 17, 2, 3, 2, -2, 2, 151, 2, 3, 2, 233, 2, 139, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 19373, 2, 3, 2, 5, 2, 29, 2, 3, 2, 17, 2, 7, 2, 3, 2, 13, 2, 9413, 2, 3, 2, -2, 2, 5, 2, 3, 2, -2, 2, 397, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 13, 2, 3, 2, 41, 2, 83, 2, 3, 2, 31, 2, 5, 2, 3, 2, 11, 2, 67, 2, 3, 2, 5, 2, 37, 2, 3, 2, 19, 2, 223, 2, 3, 2, 157, 2, 17, 2, 3, 2, 7, 2, 5, 2, 3, 2]
    [2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, -2, 2, 11, 2, 3, 2, -2, 2, 19, 2, 3, 2, 17, 2, 5, 2, 3, 2, 101, 2, 13, 2, 3, 2, 5, 2, 8461, 2, 3, 2, 283, 2, 607, 2, 3, 2, 73, 2, 7, 2, 3, 2, 28559]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case97 : (a 97).Prime :=
  fromWitness (seen := seen35) decoded35 97 6517669396913 6517669396921 632213931501329
    (3) (8117) (3)
    [2, 0, 2, 3, 2, 8117, 2]
    [2, -2, 2, 3, 2, 13, 2, 11, 2, 3, 2, 37, 2, 5, 2, 3, 2, 41, 2, 19, 2, 3, 2, 5, 2, 227, 2, 3, 2, 11, 2, 13, 2, 3, 2, 24329, 2, 7, 2, 3, 2, 59, 2, 5, 2, 3, 2, 2129, 2, 23, 2, 3, 2, 5, 2, 29, 2, 3, 2, 73, 2, -2, 2, 3, 2, 7, 2, 653, 2, 3, 2, 31, 2, 5, 2, 3, 2, 113, 2, 7, 2, 3, 2, 5, 2, 37, 2, 3, 2, -2, 2, 18061, 2, 3, 2, 11, 2, 2549, 2, 3, 2, -2, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 3529, 2, 3, 2, -2, 2, 7, 2, 3, 2, 389, 2, 419, 2, 3, 2, 7369, 2, 5, 2, 3, 2, 4651, 2, 11, 2, 3, 2, 5, 2, 61, 2, 3, 2, 7, 2, 15271, 2, 3, 2, 131, 2, 433, 2, 3, 2, 11, 2, 5, 2, 3, 2, 673, 2, -2, 2, 3, 2, 5, 2, 17, 2, 3, 2, 53, 2, 41, 2, 3, 2, 139, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 47, 2, 439, 2, 3, 2, 5, 2, 7, 2, 3, 2, 17, 2, 853, 2, 3, 2, 103, 2, 223, 2, 3, 2, -2, 2, 5, 2, 3, 2, 11, 2, 29, 2, 3, 2, 5, 2, -2, 2, 3, 2, 13, 2, 587, 2, 3, 2, 233, 2, 7, 2, 3, 2, 10181, 2, 5, 2, 3, 2, 31, 2, 83, 2, 3, 2, 5, 2, 13, 2, 3, 2, 4481, 2, 11, 2, 3, 2, 7, 2, 17, 2, 3, 2, -2, 2, 5, 2, 3, 2, 29, 2, 7, 2, 3, 2, 5, 2, 67, 2, 3, 2, -2, 2, -2, 2, 3, 2, 157, 2, 37, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 31, 2, 3, 2, 5, 2, 23, 2, 3, 2, 257, 2, 7, 2, 3, 2, -2, 2, 11, 2, 3, 2, 631, 2, 5, 2, 3, 2, -2, 2, 5261, 2, 3, 2, 5, 2, -2, 2, 3, 2, 7, 2, 19, 2, 3, 2, 43, 2, 761, 2, 3, 2, 23, 2, 5, 2, 3, 2, -2, 2, 17, 2, 3, 2, 5, 2, 47, 2, 3, 2, 61, 2, 53, 2, 3, 2, 13, 2, 163, 2, 3, 2, 7, 2, 5, 2, 3, 2, 2543, 2, 9551, 2, 3, 2, 5, 2, 7, 2, 3, 2, 2141, 2, 13, 2, 3, 2, 11, 2, 41, 2, 3, 2, -2, 2, 5, 2, 3, 2, 19, 2, -2, 2, 3, 2, 5, 2, 617, 2, 3, 2, -2, 2, 43, 2, 3, 2, 37, 2, 7, 2, 3, 2, 29, 2, 5, 2, 3, 2, 641, 2, 11, 2, 3, 2, 5, 2, 19, 2, 3, 2, 47, 2, 17, 2, 3, 2, 7, 2, 197, 2, 3, 2, 11, 2, 5, 2, 3, 2, 53, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2, 23, 2, 61, 2, 3, 2, 17, 2, 4159, 2, 3, 2, -2, 2, 5, 2, 3, 2, 7, 2, 37, 2, 3, 2, 5, 2, 11, 2, 3, 2, 677, 2, 7, 2, 3, 2, -2, 2, 12007, 2, 3, 2, 13, 2, 5, 2, 3, 2, 11, 2, -2, 2, 3, 2, 5, 2, -2, 2, 3, 2, 7, 2, 109, 2, 3, 2, 269, 2, 13, 2, 3, 2, 97, 2, 5, 2, 3, 2, 101, 2, 19, 2, 3, 2, 5, 2, 331, 2, 3, 2, 1013, 2, 11, 2, 3, 2, -2, 2, 71, 2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2, 157, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 59, 2, 3, 2, 29, 2, 24169, 2, 3, 2, -2, 2, 5, 2, 3, 2, 23, 2, 27943, 2, 3, 2, 5, 2, 13, 2, 3, 2, -2, 2, -2, 2, 3, 2, 19, 2, 7, 2, 3, 2, 4463, 2, 5, 2, 3, 2, 37, 2, 131, 2, 3, 2, 5, 2, 17, 2, 3, 2, 11, 2, 31, 2, 3, 2, 7, 2, 67, 2, 3, 2, -2, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 9949, 2, 3, 2, 17, 2, 467, 2, 3, 2, -2, 2, 929, 2, 3, 2, 457, 2, 5, 2, 3, 2, 7, 2, 23, 2, 3, 2, 5, 2, 149, 2, 3, 2, 59, 2, 7, 2, 3, 2, 11, 2, 83, 2, 3, 2, 47, 2, 5, 2, 3, 2]
    [2, 0, 2, 0, 2, 5, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case98 : (a 98).Prime :=
  fromWitness (seen := seen35) decoded35 98 5706399547 5706399551 559227155621
    (5) (3) (3)
    [2, 0, 2]
    [3, 2, 29, 2, 23, 2, 3, 2, 5, 2, 13, 2, 3, 2]
    [2, 0, 2, 0, 2, 7, 2, 17, 2, 3, 2, 139, 2, 5, 2, 3, 2, 1847, 2, 7, 2, 3, 2, 5, 2, 151, 2, 3, 2, 53, 2, 59, 2, 3, 2, 23, 2, 19471, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 4691, 2, 3, 2, 5, 2, 31, 2, 3, 2, 821, 2, 7, 2, 3, 2, 37, 2, 571, 2, 3, 2, 26113, 2, 5, 2, 3, 2, 1033, 2, 167, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 43, 2, 3, 2, 15121, 2, -2, 2, 3, 2, 71, 2, 5, 2, 3, 2, 11, 2, 17, 2, 3, 2, 5, 2, 73, 2, 3, 2, 619, 2, 19, 2, 3, 2, 13, 2, 23, 2, 3, 2, 7, 2, 5, 2, 3, 2, -2, 2, 37, 2, 3, 2, 5, 2, 7, 2, 3, 2, 59, 2, 11, 2, 3, 2, 18433, 2, 113, 2, 3, 2, 29, 2, 5, 2, 3, 2, 67, 2, 2999, 2, 3, 2, 5, 2, 479, 2, 3, 2, 31, 2, 79, 2, 3, 2, 41, 2, 7, 2, 3, 2, -2, 2, 5, 2, 3, 2, 19, 2, 89, 2, 3, 2, 5, 2, 389, 2, 3, 2, 3643, 2, 17, 2, 3, 2, 7, 2, 11, 2, 3, 2, 1103, 2, 5, 2, 3, 2, 3469, 2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2, 11, 2, 31, 2, 3, 2, 17, 2, 443, 2, 3, 2, 61, 2, 5, 2, 3, 2, 7, 2, -2, 2, 3, 2, 5, 2, 23, 2, 3, 2, 83, 2, 7, 2, 3, 2, 131, 2, 29, 2, 3, 2, 13, 2, 5, 2, 3, 2, 37, 2, 139, 2, 3, 2, 5, 2, 233, 2, 3, 2, 7, 2, 67, 2, 3, 2, 11, 2, 13, 2, 3, 2, 19, 2, 5, 2, 3, 2, -2, 2, -2, 2, 3, 2, 5, 2, 379, 2, 3, 2, 461, 2, 1873, 2, 3, 2, 29, 2, 10831, 2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 37, 2, 3, 2, 31, 2, -2, 2, 3, 2, 11, 2, 5, 2, 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case99 : (a 99).Prime :=
  fromWitness (seen := seen35) decoded35 99 1558713242173 1558713242179 154312610975713
    (421) (7) (167)
    [2, 0, 2, 7, 2]
    [2, 107, 2, 7, 2, 3, 2, 5, 2, 103, 2, 3, 2, 401, 2, 23, 2, 3, 2, 19, 2, 11, 2, 3, 2, 173, 2, 5, 2, 3, 2, 7, 2, 79, 2, 3, 2, 5, 2, -2, 2, 3, 2, 11, 2, 7, 2, 3, 2, -2, 2, 67, 2, 3, 2, 1447, 2, 5, 2, 3, 2, 23, 2, 89, 2, 3, 2, 5, 2, -2, 2, 3, 2, 7, 2, 617, 2, 3, 2, 2389, 2, 2011, 2, 3, 2, -2, 2, 5, 2, 3, 2, 17, 2, 31, 2, 3, 2, 5, 2, 331, 2, 3, 2, 43, 2, -2, 2, 3, 2, 11, 2, 7159, 2, 3, 2, 7, 2, 5, 2, 3, 2, 137, 2, -2, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2, 13, 2, 3, 2, 3691, 2, 41, 2, 3, 2, -2, 2, 5, 2, 3, 2, 73, 2, 11, 2, 3, 2, 5, 2, 17, 2, 3, 2, 53, 2, 139, 2, 3, 2, -2, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, -2, 2, 367, 2, 3, 2, 5, 2, 37, 2, 3, 2, 17, 2, 1907, 2, 3, 2, 7, 2, 1553, 2, 3, 2, 149, 2, 5, 2, 3, 2, 29, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 41, 2, 23917, 2, 3, 2, 1373, 2, -2, 2, 3, 2, 47, 2, 5, 2, 3, 2, 7, 2, 229, 2, 3, 2, 5, 2, 167, 2, 3, 2, 1499, 2, 7, 2, 3, 2, 877, 2, 17, 2, 3, 2, 13, 2, 5, 2, 3, 2, 211, 2, -2, 2, 3, 2, 5, 2, 31, 2, 3, 2, 7, 2, 11, 2, 3, 2, 967, 2, 13, 2, 3, 2, 17, 2, 5, 2, 3, 2, -2, 2, 1733, 2, 3, 2, 5, 2, -2, 2, 3, 2, -2, 2, -2, 2, 3, 2, 67, 2, 1093, 2, 3, 2, 7, 2, 5, 2, 3, 2, -2, 2, 12553, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 2801, 2, 3, 2, 79, 2, 11, 2, 3, 2, 181, 2, 5, 2, 3, 2, 19, 2, 17, 2, 3, 2, 5, 2, 13, 2, 3, 2, 11, 2, 53, 2, 3, 2, 127, 2, 7, 2, 3, 2, 29, 2, 5, 2, 3, 2, 313, 2, 101, 2, 3, 2, 5, 2, 19, 2, 3, 2, 31, 2, 15091, 2, 3, 2, 7, 2, 37, 2, 3, 2, 691, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2, 2341, 2, 223, 2, 3, 2, 11, 2, 83, 2, 3, 2, 2273, 2, 5, 2, 3, 2, 7, 2, 67, 2, 3, 2, 5, 2, 541, 2, 3, 2, 109, 2, 7, 2, 3, 2, 41, 2, -2, 2, 3, 2, 19, 2, 5, 2, 3, 2, 53, 2, 11, 2, 3, 2, 5, 2, 317, 2, 3, 2, 7, 2, 5011, 2, 3, 2, 13, 2, 29, 2, 3, 2, 11, 2, 5, 2, 3, 2, 479, 2, 19, 2, 3, 2, 5, 2, 61, 2, 3, 2, 1531, 2, 13, 2, 3, 2, -2, 2, -2, 2, 3, 2, 7, 2, 5, 2, 3, 2, 22637, 2, 97, 2, 3, 2, 5, 2, 7, 2, 3, 2, 151, 2, 389, 2, 3, 2, 29, 2, -2, 2, 3, 2, 467, 2, 5, 2, 3, 2, 11, 2, 59, 2, 3, 2, 5, 2, 2411, 2, 3, 2, 167, 2]
    [2, 0, 2, 19, 2, 7, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
private theorem case100 : (a 100).Prime :=
  fromWitness (seen := seen35) decoded35 100 5658556957 5658556961 565855696097
    (5) (3) (3)
    [2, 0, 2]
    [29, 2, 17, 2, 3, 2, -2, 2, 31, 2, 3, 2, 7, 2, 5, 2, 3, 2, 23, 2, 4861, 2, 3, 2, 5, 2, 7, 2, 3, 2, 6803, 2, 53, 2, 3, 2, 17, 2, 1621, 2, 3, 2, 13, 2, 5, 2, 3, 2, 83, 2, 73, 2, 3, 2, 5, 2, 11, 2, 3, 2, 443, 2, 227, 2, 3, 2, -2, 2, 7, 2, 3, 2, 8431, 2, 5, 2, 3, 2, 11, 2, 5227, 2, 3, 2, 5, 2, 7867, 2, 3, 2, 2663, 2, 4019, 2, 3, 2, 7, 2, 12161, 2, 3, 2, 1091, 2, 5, 2, 3, 2, 26699, 2, 7, 2, 3, 2, 5, 2, 29, 2, 3, 2, 13, 2, 11, 2, 3, 2, 373, 2, -2, 2, 3, 2, 31, 2, 5, 2, 3, 2, 7, 2, 43, 2, 3, 2, 5, 2, 13, 2, 3, 2, 19, 2, 7, 2, 3, 2, 23, 2, 6581, 2, 3, 2, 61, 2, 5, 2, 3, 2, 853, 2, 29033, 2, 3, 2, 5, 2, 47, 2, 3, 2, 7, 2, -2, 2, 3, 2, 997, 2, 11, 2, 3, 2, 139, 2, 5, 2, 3, 2, 13, 2, 311, 2, 3, 2, 5, 2, 17, 2, 3, 2, 11, 2, 59, 2, 3, 2, 41, 2, 37, 2, 3, 2, 7, 2, 5, 2, 3, 2, 173, 2, 163, 2, 3, 2, 5, 2, 7, 2, 3, 2, 17, 2, 101, 2, 3, 2, 127, 2, 23, 2, 3, 2, -2, 2, 5, 2, 3, 2, -2, 2, 20873, 2, 3, 2, 5, 2, -2, 2, 3, 2, 47, 2, 397, 2, 3, 2, 11, 2, 7, 2, 3, 2, 197, 2, 5, 2, 3, 2, 487, 2, 29, 2, 3, 2, 5, 2, 191, 2, 3, 2, 67, 2, 13, 2, 3, 2, 7, 2, 17, 2, 3, 2, 43, 2, 5, 2, 3, 2, 31, 2, 7, 2, 3, 2, 5, 2, 233, 2, 3, 2, 59, 2, 25189, 2, 3, 2, 107, 2, -2, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 53, 2, 3, 2, 5, 2, -2, 2, 3, 2, 18899, 2, 7, 2, 3, 2, 37, 2, 97, 2, 3, 2, -2, 2, 5, 2, 3, 2, 19, 2, 13, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 3607, 2, 3, 2]
    [2, 0]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem computed : OMA.R_oeis_a201828_R1_H1_R1.H1 := by
  intro n hn hcap
  interval_cases n
  · exact case13
  · exact case14
  · exact case15
  · exact case16
  · exact case17
  · exact case18
  · exact case19
  · exact case20
  · exact case21
  · exact case22
  · exact case23
  · exact case24
  · exact case25
  · exact case26
  · exact case27
  · exact case28
  · exact case29
  · exact case30
  · exact case31
  · exact case32
  · exact case33
  · exact case34
  · exact case35
  · exact case36
  · exact case37
  · exact case38
  · exact case39
  · exact case40
  · exact case41
  · exact case42
  · exact case43
  · exact case44
  · exact case45
  · exact case46
  · exact case47
  · exact case48
  · exact case49
  · exact case50
  · exact case51
  · exact case52
  · exact case53
  · exact case54
  · exact case55
  · exact case56
  · exact case57
  · exact case58
  · exact case59
  · exact case60
  · exact case61
  · exact case62
  · exact case63
  · exact case64
  · exact case65
  · exact case66
  · exact case67
  · exact case68
  · exact case69
  · exact case70
  · exact case71
  · exact case72
  · exact case73
  · exact case74
  · exact case75
  · exact case76
  · exact case77
  · exact case78
  · exact case79
  · exact case80
  · exact case81
  · exact case82
  · exact case83
  · exact case84
  · exact case85
  · exact case86
  · exact case87
  · exact case88
  · exact case89
  · exact case90
  · exact case91
  · exact case92
  · exact case93
  · exact case94
  · exact case95
  · exact case96
  · exact case97
  · exact case98
  · exact case99
  · exact case100
end A201828Finite

theorem OMA.solution : OMA.R_oeis_a201828_R1_H1_R1.H1 := A201828Finite.computed
