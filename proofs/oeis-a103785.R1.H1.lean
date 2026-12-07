import OMAReductions.R_oeis_a103785_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.IntervalCases

namespace A103785Finite

open OMA.S_oeis_a103785
open scoped BigOperators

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


private def RecordedPrimes (primes : List ℕ) : Prop := ∀ p ∈ primes, Nat.Prime p

private def Certificate := ℕ × ℕ × List (ℕ × ℕ)

private def checkRecord (known : List ℕ) (record : Certificate) : Bool :=
  let (p, a, factors) := record
  (decide (1 < p) && decide ((factors.map (fun qk => qk.1 ^ qk.2)).prod = p - 1)) &&
    (residueEq a (p - 1) p 1 && factors.all (fun qk =>
      (known.contains qk.1 || decide (qk.1 ≤ 2399 ∧ qk.1.Prime)) &&
        residueNeOne a ((p - 1) / qk.1) p))

private theorem recordSound (known : List ℕ) (record : Certificate) (hk : RecordedPrimes known)
    (hr : checkRecord known record = true) : Nat.Prime record.1 := by
  obtain ⟨p, a, factors⟩ := record
  simp only [checkRecord, Bool.and_eq_true, decide_eq_true_eq] at hr
  refine primeFromFactors p a factors hr.1.2 (residueEq_sound hr.2.1) ?_ hr.1.1 ?_
  · intro factor hfactor
    have h := List.all_eq_true.mp hr.2.2 factor hfactor
    rw [Bool.and_eq_true] at h
    exact residueNeOne_sound h.2
  · intro factor hfactor
    have h := List.all_eq_true.mp hr.2.2 factor hfactor
    rw [Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.1 with h | h
    · exact hk _ (List.contains_iff_mem.mp h)
    · exact (of_decide_eq_true h : factor.1 ≤ 2399 ∧ factor.1.Prime).2

private def checkRecords (known : List ℕ) : List Certificate → Bool
  | [] => true
  | record :: rest => checkRecord known record && checkRecords (record.1 :: known) rest

private def extendRecords (known : List ℕ) (records : List Certificate) : List ℕ :=
  records.foldl (fun found record => record.1 :: found) known

private theorem recordsSound (known : List ℕ) (records : List Certificate)
    (hk : RecordedPrimes known) (h : checkRecords known records = true) :
    RecordedPrimes (extendRecords known records) := by
  induction records generalizing known with
  | nil => exact hk
  | cons record rest ih =>
    simp only [checkRecords, Bool.and_eq_true] at h
    apply ih (record.1 :: known) ?_ h.2
    intro p hp
    rcases List.mem_cons.mp hp with heq | hm
    · exact heq.symm ▸ recordSound known record hk h.1
    · exact hk p hm

private def known0 : List ℕ := []
private theorem validated0 : RecordedPrimes known0 := by simp [RecordedPrimes, known0]

private def batch1 : List Certificate := [
  (6229, 2, [(2, 2), (3, 2), (173, 1)]),
  (29873, 3, [(2, 4), (1867, 1)]),
  (6703, 5, [(2, 1), (3, 1), (1117, 1)]),
  (26813, 2, [(2, 2), (6703, 1)]),
  (160879, 3, [(2, 1), (3, 1), (26813, 1)])]
private def known1 : List ℕ := extendRecords known0 batch1

private theorem validated1 : RecordedPrimes known1 :=
  recordsSound known0 batch1 validated0 (by decide +kernel)

private def batch2 : List Certificate := [
  (895681, 11, [(2, 6), (3, 2), (5, 1), (311, 1)]),
  (5189, 2, [(2, 2), (1297, 1)]),
  (5448451, 2, [(2, 1), (3, 1), (5, 2), (7, 1), (5189, 1)]),
  (6203, 2, [(2, 1), (7, 1), (443, 1)]),
  (34885673, 3, [(2, 3), (19, 1), (37, 1), (6203, 1)])]
private def known2 : List ℕ := extendRecords known1 batch2

private theorem validated2 : RecordedPrimes known2 :=
  recordsSound known1 batch2 validated1 (by decide +kernel)

private def batch3 : List Certificate := [
  (228760009, 47, [(2, 3), (3, 1), (107, 1), (229, 1), (389, 1)]),
  (89189, 2, [(2, 2), (11, 1), (2027, 1)]),
  (28005347, 2, [(2, 1), (157, 1), (89189, 1)]),
  (1568299433, 3, [(2, 3), (7, 1), (28005347, 1)]),
  (24767, 5, [(2, 1), (7, 1), (29, 1), (61, 1)])]
private def known3 : List ℕ := extendRecords known2 batch3

private theorem validated3 : RecordedPrimes known3 :=
  recordsSound known2 batch3 validated2 (by decide +kernel)

private def batch4 : List Certificate := [
  (16990163, 2, [(2, 1), (7, 3), (24767, 1)]),
  (951449129, 3, [(2, 3), (7, 1), (16990163, 1)]),
  (11417389549, 6, [(2, 2), (3, 1), (951449129, 1)]),
  (87700627241, 3, [(2, 3), (5, 1), (29, 1), (127, 1), (499, 1), (1193, 1)]),
  (25193029, 22, [(2, 2), (3, 1), (7, 1), (181, 1), (1657, 1)])]
private def known4 : List ℕ := extendRecords known3 batch4

private theorem validated4 : RecordedPrimes known4 :=
  recordsSound known3 batch4 validated3 (by decide +kernel)

private def batch5 : List Certificate := [
  (48924862319, 7, [(2, 1), (971, 1), (25193029, 1)]),
  (684948072467, 2, [(2, 1), (7, 1), (48924862319, 1)]),
  (2795269, 2, [(2, 2), (3, 1), (7, 1), (107, 1), (311, 1)]),
  (3343, 5, [(2, 1), (3, 1), (557, 1)]),
  (501451, 2, [(2, 1), (3, 1), (5, 2), (3343, 1)])]
private def known5 : List ℕ := extendRecords known4 batch5

private theorem validated5 : RecordedPrimes known5 :=
  recordsSound known4 batch5 validated4 (by decide +kernel)

private def batch6 : List Certificate := [
  (5606761741277, 2, [(2, 2), (2795269, 1), (501451, 1)]),
  (60637, 2, [(2, 2), (3, 1), (31, 1), (163, 1)]),
  (47241862483549, 2, [(2, 2), (3, 1), (29, 1), (53, 2), (797, 1), (60637, 1)])]
private def known6 : List ℕ := extendRecords known5 batch6

private theorem validated6 : RecordedPrimes known6 :=
  recordsSound known5 batch6 validated5 (by decide +kernel)

private def known := known6

private theorem known_prime : RecordedPrimes known := validated6

private def primeTable : Array ℕ := #[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]

private def witnesses : Array ℕ := #[0, 0, 1, 3, 6, 11, 22, 52, 105, 62, 425, 621, 1928, 3426, 2922, 10872, 17789, 47330, 56473, 48685, 242288]

private theorem nth_eq {i p : ℕ} (h : Nat.count Nat.Prime p = i) (hp : p.Prime) :
    Nat.nth Nat.Prime i = p := h ▸ Nat.nth_count hp

private theorem prime_at (i : ℕ) (hi : i < 20) :
    Nat.nth Nat.Prime i = primeTable[i]?.getD 0 := by
  interval_cases i <;> apply nth_eq <;> decide +kernel

private theorem bit_bound {n i : ℕ} (h : n / 2 ^ i % 2 = 1) : 2 ^ i ≤ n := by
  by_contra! hlt
  rw [Nat.div_eq_of_lt hlt] at h
  exact (by decide : (0 : ℕ) % 2 ≠ 1) h

private theorem mask_indices {n : ℕ} (hn : n < 2 ^ 20) :
    (Finset.range (n + 1)).filter (fun i => n / 2 ^ i % 2 = 1) =
      (Finset.range 20).filter (fun i => n / 2 ^ i % 2 = 1) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hb⟩
    refine ⟨?_, hb⟩
    by_contra! hi
    have := (Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans (bit_bound hb)
    omega
  · rintro ⟨_, hb⟩
    exact ⟨(i.lt_two_pow_self.trans_le (bit_bound hb)).trans_le (Nat.le_succ n), hb⟩

private def product (n : ℕ) : ℕ :=
  ∏ i ∈ (Finset.range 20).filter (fun i => n / 2 ^ i % 2 = 1), primeTable[i]?.getD 0

private theorem product_eq {n : ℕ} (hn : n < 2 ^ 20) : a019565 n = product n := by
  unfold a019565 product
  refine Finset.prod_congr (mask_indices hn) ?_
  intro i hi
  exact prime_at i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)

private def witness (n : ℕ) : ℕ := witnesses[n]?.getD 0

private def candidate (n : ℕ) : ℕ :=
  product (2 ^ n - 1 - witness n) + product (witness n)

set_option maxRecDepth 2000 in
private theorem verified (n : ℕ) (hn : n ≤ 20) :
    witness n < 2 ^ n ∧
      (candidate n ∈ known ∨ (candidate n ≤ 2399 ∧ (candidate n).Prime)) := by
  interval_cases n <;> decide +kernel

theorem finite : OMA.R_oeis_a103785_R1.H1 := by
  intro n _ hn
  obtain ⟨hbound, hp⟩ := verified n hn
  have hpow : 2 ^ n ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) hn
  have hleft : 2 ^ n - 1 - witness n < 2 ^ 20 := by
    have := Nat.pow_pos (by decide : 0 < 2) (n := n)
    omega
  refine ⟨witness n, hbound, ?_⟩
  rw [product_eq hleft, product_eq (hbound.trans_le hpow)]
  change (candidate n).Prime
  rcases hp with h | h
  · exact known_prime _ h
  · exact h.2

end A103785Finite

theorem OMA.solution : OMA.R_oeis_a103785_R1.H1 := A103785Finite.finite
