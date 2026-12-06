import OMAReductions.R_oeis_a399052_R1_H2_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.IntervalCases

/-! The bounds use explicit even shifts and recursive Lucas primality certificates. -/

namespace A399052Tail

open OMA.S_oeis_a399052

/- The modular-power and Lucas certificates use the helpers from A201828. -/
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
  (2539, 2, [(2, 1), (3, 3), (47, 1)]),
  (2593, 7, [(2, 5), (3, 4)]),
  (2753, 3, [(2, 6), (43, 1)]),
  (2969, 3, [(2, 3), (7, 1), (53, 1)]),
  (3169, 7, [(2, 5), (3, 2), (11, 1)]),
  (3259, 3, [(2, 1), (3, 2), (181, 1)])]
private def known1 : List ℕ := extendRecords known0 batch1
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified1 : checkRecords known0 batch1 = true := by decide +kernel
private theorem validated1 : RecordedPrimes known1 :=
  recordsSound known0 batch1 validated0 verified1

private def batch2 : List Certificate := [
  (3527, 5, [(2, 1), (41, 1), (43, 1)]),
  (3533, 2, [(2, 2), (883, 1)]),
  (3623, 5, [(2, 1), (1811, 1)]),
  (4271, 7, [(2, 1), (5, 1), (7, 1), (61, 1)]),
  (4421, 3, [(2, 2), (5, 1), (13, 1), (17, 1)]),
  (4451, 2, [(2, 1), (5, 2), (89, 1)])]
private def known2 : List ℕ := extendRecords known1 batch2
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified2 : checkRecords known1 batch2 = true := by decide +kernel
private theorem validated2 : RecordedPrimes known2 :=
  recordsSound known1 batch2 validated1 verified2

private def batch3 : List Certificate := [
  (4871, 11, [(2, 1), (5, 1), (487, 1)]),
  (4967, 5, [(2, 1), (13, 1), (191, 1)]),
  (4993, 5, [(2, 7), (3, 1), (13, 1)]),
  (5273, 3, [(2, 3), (659, 1)]),
  (5281, 7, [(2, 5), (3, 1), (5, 1), (11, 1)]),
  (5413, 5, [(2, 2), (3, 1), (11, 1), (41, 1)])]
private def known3 : List ℕ := extendRecords known2 batch3
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified3 : checkRecords known2 batch3 = true := by decide +kernel
private theorem validated3 : RecordedPrimes known3 :=
  recordsSound known2 batch3 validated2 verified3

private def batch4 : List Certificate := [
  (5519, 13, [(2, 1), (31, 1), (89, 1)]),
  (5527, 5, [(2, 1), (3, 2), (307, 1)]),
  (5939, 2, [(2, 1), (2969, 1)]),
  (6011, 2, [(2, 1), (5, 1), (601, 1)]),
  (6067, 2, [(2, 1), (3, 2), (337, 1)]),
  (6079, 17, [(2, 1), (3, 1), (1013, 1)])]
private def known4 : List ℕ := extendRecords known3 batch4
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified4 : checkRecords known3 batch4 = true := by decide +kernel
private theorem validated4 : RecordedPrimes known4 :=
  recordsSound known3 batch4 validated3 verified4

private def batch5 : List Certificate := [
  (6091, 7, [(2, 1), (3, 1), (5, 1), (7, 1), (29, 1)]),
  (6131, 2, [(2, 1), (5, 1), (613, 1)]),
  (7207, 3, [(2, 1), (3, 1), (1201, 1)]),
  (8231, 11, [(2, 1), (5, 1), (823, 1)]),
  (8297, 3, [(2, 3), (17, 1), (61, 1)]),
  (8513, 5, [(2, 6), (7, 1), (19, 1)])]
private def known5 : List ℕ := extendRecords known4 batch5
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified5 : checkRecords known4 batch5 = true := by decide +kernel
private theorem validated5 : RecordedPrimes known5 :=
  recordsSound known4 batch5 validated4 verified5

private def batch6 : List Certificate := [
  (8563, 2, [(2, 1), (3, 1), (1427, 1)]),
  (8713, 5, [(2, 3), (3, 2), (11, 2)]),
  (9029, 2, [(2, 2), (37, 1), (61, 1)]),
  (9241, 13, [(2, 3), (3, 1), (5, 1), (7, 1), (11, 1)]),
  (9283, 2, [(2, 1), (3, 1), (7, 1), (13, 1), (17, 1)]),
  (9397, 2, [(2, 2), (3, 4), (29, 1)])]
private def known6 : List ℕ := extendRecords known5 batch6
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified6 : checkRecords known5 batch6 = true := by decide +kernel
private theorem validated6 : RecordedPrimes known6 :=
  recordsSound known5 batch6 validated5 verified6

private def batch7 : List Certificate := [
  (9769, 13, [(2, 3), (3, 1), (11, 1), (37, 1)]),
  (11047, 3, [(2, 1), (3, 1), (7, 1), (263, 1)]),
  (11497, 7, [(2, 3), (3, 1), (479, 1)]),
  (12011, 2, [(2, 1), (5, 1), (1201, 1)]),
  (12263, 5, [(2, 1), (6131, 1)]),
  (13903, 3, [(2, 1), (3, 1), (7, 1), (331, 1)])]
private def known7 : List ℕ := extendRecords known6 batch7
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified7 : checkRecords known6 batch7 = true := by decide +kernel
private theorem validated7 : RecordedPrimes known7 :=
  recordsSound known6 batch7 validated6 verified7

private def batch8 : List Certificate := [
  (13963, 3, [(2, 1), (3, 1), (13, 1), (179, 1)]),
  (14629, 2, [(2, 2), (3, 1), (23, 1), (53, 1)]),
  (15091, 2, [(2, 1), (3, 1), (5, 1), (503, 1)]),
  (16111, 7, [(2, 1), (3, 2), (5, 1), (179, 1)]),
  (16699, 3, [(2, 1), (3, 1), (11, 2), (23, 1)]),
  (17027, 2, [(2, 1), (8513, 1)])]
private def known8 : List ℕ := extendRecords known7 batch8
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified8 : checkRecords known7 batch8 = true := by decide +kernel
private theorem validated8 : RecordedPrimes known8 :=
  recordsSound known7 batch8 validated7 verified8

private def batch9 : List Certificate := [
  (17207, 5, [(2, 1), (7, 1), (1229, 1)]),
  (18059, 2, [(2, 1), (9029, 1)]),
  (18149, 2, [(2, 2), (13, 1), (349, 1)]),
  (19183, 3, [(2, 1), (3, 1), (23, 1), (139, 1)]),
  (20509, 2, [(2, 2), (3, 1), (1709, 1)]),
  (22859, 2, [(2, 1), (11, 1), (1039, 1)])]
private def known9 : List ℕ := extendRecords known8 batch9
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified9 : checkRecords known8 batch9 = true := by decide +kernel
private theorem validated9 : RecordedPrimes known9 :=
  recordsSound known8 batch9 validated8 verified9

private def batch10 : List Certificate := [
  (23761, 7, [(2, 4), (3, 3), (5, 1), (11, 1)]),
  (25903, 5, [(2, 1), (3, 2), (1439, 1)]),
  (27457, 7, [(2, 6), (3, 1), (11, 1), (13, 1)]),
  (28433, 3, [(2, 4), (1777, 1)]),
  (29191, 7, [(2, 1), (3, 1), (5, 1), (7, 1), (139, 1)]),
  (29867, 2, [(2, 1), (109, 1), (137, 1)])]
private def known10 : List ℕ := extendRecords known9 batch10
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified10 : checkRecords known9 batch10 = true := by decide +kernel
private theorem validated10 : RecordedPrimes known10 :=
  recordsSound known9 batch10 validated9 verified10

private def batch11 : List Certificate := [
  (29927, 5, [(2, 1), (13, 1), (1151, 1)]),
  (30941, 2, [(2, 2), (5, 1), (7, 1), (13, 1), (17, 1)]),
  (30983, 5, [(2, 1), (7, 1), (2213, 1)]),
  (33703, 5, [(2, 1), (3, 1), (41, 1), (137, 1)]),
  (34513, 11, [(2, 4), (3, 1), (719, 1)]),
  (36299, 2, [(2, 1), (18149, 1)])]
private def known11 : List ℕ := extendRecords known10 batch11
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified11 : checkRecords known10 batch11 = true := by decide +kernel
private theorem validated11 : RecordedPrimes known11 :=
  recordsSound known10 batch11 validated10 verified11

private def batch12 : List Certificate := [
  (38069, 2, [(2, 2), (31, 1), (307, 1)]),
  (38501, 2, [(2, 2), (5, 3), (7, 1), (11, 1)]),
  (38543, 5, [(2, 1), (7, 1), (2753, 1)]),
  (40927, 3, [(2, 1), (3, 1), (19, 1), (359, 1)]),
  (41887, 3, [(2, 1), (3, 2), (13, 1), (179, 1)]),
  (47513, 3, [(2, 3), (5939, 1)])]
private def known12 : List ℕ := extendRecords known11 batch12
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified12 : checkRecords known11 batch12 = true := by decide +kernel
private theorem validated12 : RecordedPrimes known12 :=
  recordsSound known11 batch12 validated11 verified12

private def batch13 : List Certificate := [
  (51949, 2, [(2, 2), (3, 3), (13, 1), (37, 1)]),
  (56929, 14, [(2, 5), (3, 1), (593, 1)]),
  (63277, 2, [(2, 2), (3, 1), (5273, 1)]),
  (65183, 5, [(2, 1), (13, 1), (23, 1), (109, 1)]),
  (68581, 6, [(2, 2), (3, 3), (5, 1), (127, 1)]),
  (77003, 2, [(2, 1), (38501, 1)])]
private def known13 : List ℕ := extendRecords known12 batch13
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified13 : checkRecords known12 batch13 = true := by decide +kernel
private theorem validated13 : RecordedPrimes known13 :=
  recordsSound known12 batch13 validated12 verified13

private def batch14 : List Certificate := [
  (77543, 5, [(2, 1), (137, 1), (283, 1)]),
  (77563, 2, [(2, 1), (3, 2), (31, 1), (139, 1)]),
  (78691, 7, [(2, 1), (3, 1), (5, 1), (43, 1), (61, 1)]),
  (83471, 11, [(2, 1), (5, 1), (17, 1), (491, 1)]),
  (83857, 5, [(2, 4), (3, 1), (1747, 1)]),
  (86131, 2, [(2, 1), (3, 3), (5, 1), (11, 1), (29, 1)])]
private def known14 : List ℕ := extendRecords known13 batch14
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified14 : checkRecords known13 batch14 = true := by decide +kernel
private theorem validated14 : RecordedPrimes known14 :=
  recordsSound known13 batch14 validated13 verified14

private def batch15 : List Certificate := [
  (91703, 5, [(2, 1), (13, 1), (3527, 1)]),
  (103613, 2, [(2, 2), (25903, 1)]),
  (129643, 2, [(2, 1), (3, 1), (17, 1), (31, 1), (41, 1)]),
  (148387, 2, [(2, 1), (3, 1), (7, 1), (3533, 1)]),
  (174337, 5, [(2, 8), (3, 1), (227, 1)]),
  (183437, 2, [(2, 2), (11, 2), (379, 1)])]
private def known15 : List ℕ := extendRecords known14 batch15
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified15 : checkRecords known14 batch15 = true := by decide +kernel
private theorem validated15 : RecordedPrimes known15 :=
  recordsSound known14 batch15 validated14 verified15

private def batch16 : List Certificate := [
  (187763, 2, [(2, 1), (269, 1), (349, 1)]),
  (207227, 2, [(2, 1), (103613, 1)]),
  (225529, 11, [(2, 3), (3, 1), (9397, 1)]),
  (242621, 2, [(2, 2), (5, 1), (7, 1), (1733, 1)]),
  (255887, 5, [(2, 1), (97, 1), (1319, 1)]),
  (271639, 3, [(2, 1), (3, 2), (15091, 1)])]
private def known16 : List ℕ := extendRecords known15 batch16
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified16 : checkRecords known15 batch16 = true := by decide +kernel
private theorem validated16 : RecordedPrimes known16 :=
  recordsSound known15 batch16 validated15 verified16

private def batch17 : List Certificate := [
  (290393, 3, [(2, 3), (36299, 1)]),
  (302317, 15, [(2, 2), (3, 1), (7, 1), (59, 1), (61, 1)]),
  (303379, 2, [(2, 1), (3, 1), (59, 1), (857, 1)]),
  (316109, 2, [(2, 2), (13, 1), (6079, 1)]),
  (321553, 13, [(2, 4), (3, 2), (7, 1), (11, 1), (29, 1)]),
  (326831, 13, [(2, 1), (5, 1), (7, 2), (23, 1), (29, 1)])]
private def known17 : List ℕ := extendRecords known16 batch17
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified17 : checkRecords known16 batch17 = true := by decide +kernel
private theorem validated17 : RecordedPrimes known17 :=
  recordsSound known16 batch17 validated16 verified17

private def batch18 : List Certificate := [
  (332509, 10, [(2, 2), (3, 1), (11, 2), (229, 1)]),
  (337031, 7, [(2, 1), (5, 1), (33703, 1)]),
  (365251, 2, [(2, 1), (3, 1), (5, 3), (487, 1)]),
  (393451, 2, [(2, 1), (3, 1), (5, 2), (43, 1), (61, 1)]),
  (415427, 2, [(2, 1), (11, 1), (23, 1), (821, 1)]),
  (438733, 2, [(2, 2), (3, 2), (7, 1), (1741, 1)])]
private def known18 : List ℕ := extendRecords known17 batch18
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified18 : checkRecords known17 batch18 = true := by decide +kernel
private theorem validated18 : RecordedPrimes known18 :=
  recordsSound known17 batch18 validated17 verified18

private def batch19 : List Certificate := [
  (500509, 2, [(2, 2), (3, 2), (13903, 1)]),
  (553013, 2, [(2, 2), (23, 1), (6011, 1)]),
  (556891, 10, [(2, 1), (3, 1), (5, 1), (19, 1), (977, 1)]),
  (561313, 5, [(2, 5), (3, 2), (1949, 1)]),
  (613747, 2, [(2, 1), (3, 2), (7, 1), (4871, 1)]),
  (680431, 11, [(2, 1), (3, 1), (5, 1), (37, 1), (613, 1)])]
private def known19 : List ℕ := extendRecords known18 batch19
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified19 : checkRecords known18 batch19 = true := by decide +kernel
private theorem validated19 : RecordedPrimes known19 :=
  recordsSound known18 batch19 validated18 verified19

private def batch20 : List Certificate := [
  (727019, 2, [(2, 1), (593, 1), (613, 1)]),
  (729217, 7, [(2, 7), (3, 3), (211, 1)]),
  (777859, 2, [(2, 1), (3, 1), (129643, 1)]),
  (813583, 3, [(2, 1), (3, 2), (7, 1), (11, 1), (587, 1)]),
  (819391, 3, [(2, 1), (3, 1), (5, 1), (11, 1), (13, 1), (191, 1)]),
  (972137, 3, [(2, 3), (11, 1), (11047, 1)])]
private def known20 : List ℕ := extendRecords known19 batch20
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified20 : checkRecords known19 batch20 = true := by decide +kernel
private theorem validated20 : RecordedPrimes known20 :=
  recordsSound known19 batch20 validated19 verified20

private def batch21 : List Certificate := [
  (1093007, 5, [(2, 1), (23, 1), (23761, 1)]),
  (1116329, 3, [(2, 3), (23, 1), (6067, 1)]),
  (1363393, 10, [(2, 6), (3, 4), (263, 1)]),
  (1383923, 2, [(2, 1), (19, 1), (79, 1), (461, 1)]),
  (1467497, 3, [(2, 3), (183437, 1)]),
  (1598899, 2, [(2, 1), (3, 1), (7, 1), (38069, 1)])]
private def known21 : List ℕ := extendRecords known20 batch21
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified21 : checkRecords known20 batch21 = true := by decide +kernel
private theorem validated21 : RecordedPrimes known21 :=
  recordsSound known20 batch21 validated20 verified21

private def batch22 : List Certificate := [
  (1803203, 2, [(2, 1), (47, 1), (19183, 1)]),
  (1894883, 2, [(2, 1), (11, 1), (86131, 1)]),
  (1901131, 3, [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (823, 1)]),
  (2022187, 2, [(2, 1), (3, 1), (337031, 1)]),
  (2061203, 2, [(2, 1), (11, 1), (13, 1), (7207, 1)]),
  (2200739, 2, [(2, 1), (881, 1), (1249, 1)])]
private def known22 : List ℕ := extendRecords known21 batch22
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified22 : checkRecords known21 batch22 = true := by decide +kernel
private theorem validated22 : RecordedPrimes known22 :=
  recordsSound known21 batch22 validated21 verified22

private def batch23 : List Certificate := [
  (2433727, 3, [(2, 1), (3, 4), (83, 1), (181, 1)]),
  (2492563, 3, [(2, 1), (3, 1), (415427, 1)]),
  (2828797, 2, [(2, 2), (3, 1), (19, 2), (653, 1)]),
  (3673781, 2, [(2, 2), (5, 1), (11, 1), (16699, 1)]),
  (4260649, 17, [(2, 3), (3, 1), (7, 2), (3623, 1)]),
  (6583693, 2, [(2, 2), (3, 1), (17, 1), (59, 1), (547, 1)])]
private def known23 : List ℕ := extendRecords known22 batch23
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified23 : checkRecords known22 batch23 = true := by decide +kernel
private theorem validated23 : RecordedPrimes known23 :=
  recordsSound known22 batch23 validated22 verified23

private def batch24 : List Certificate := [
  (7347563, 2, [(2, 1), (3673781, 1)]),
  (7434113, 3, [(2, 7), (7, 1), (8297, 1)]),
  (8181917, 2, [(2, 2), (743, 1), (2753, 1)]),
  (8303539, 2, [(2, 1), (3, 1), (1383923, 1)]),
  (9172591, 6, [(2, 1), (3, 1), (5, 1), (7, 1), (31, 1), (1409, 1)]),
  (9540571, 2, [(2, 1), (3, 1), (5, 1), (13, 1), (17, 1), (1439, 1)])]
private def known24 : List ℕ := extendRecords known23 batch24
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified24 : checkRecords known23 batch24 = true := by decide +kernel
private theorem validated24 : RecordedPrimes known24 :=
  recordsSound known23 batch24 validated23 verified24

private def batch25 : List Certificate := [
  (10945087, 5, [(2, 1), (3, 1), (337, 1), (5413, 1)]),
  (13012861, 6, [(2, 2), (3, 1), (5, 1), (7, 1), (30983, 1)]),
  (14749039, 3, [(2, 1), (3, 2), (819391, 1)]),
  (15628607, 5, [(2, 1), (7, 1), (1116329, 1)]),
  (16411921, 13, [(2, 4), (3, 1), (5, 1), (7, 1), (9769, 1)]),
  (16706731, 2, [(2, 1), (3, 1), (5, 1), (556891, 1)])]
private def known25 : List ℕ := extendRecords known24 batch25
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified25 : checkRecords known24 batch25 = true := by decide +kernel
private theorem validated25 : RecordedPrimes known25 :=
  recordsSound known24 batch25 validated24 verified25

private def batch26 : List Certificate := [
  (19399349, 2, [(2, 2), (1097, 1), (4421, 1)]),
  (21329821, 2, [(2, 2), (3, 2), (5, 1), (71, 1), (1669, 1)]),
  (28300333, 2, [(2, 2), (3, 1), (41, 1), (97, 1), (593, 1)]),
  (33214157, 2, [(2, 2), (8303539, 1)]),
  (37767053, 2, [(2, 2), (31, 1), (61, 1), (4993, 1)]),
  (39613303, 6, [(2, 1), (3, 2), (2200739, 1)])]
private def known26 : List ℕ := extendRecords known25 batch26
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified26 : checkRecords known25 batch26 = true := by decide +kernel
private theorem validated26 : RecordedPrimes known26 :=
  recordsSound known25 batch26 validated25 verified26

private def batch27 : List Certificate := [
  (60391693, 2, [(2, 2), (3, 2), (59, 1), (28433, 1)]),
  (67383343, 3, [(2, 1), (3, 2), (13, 2), (17, 1), (1303, 1)]),
  (75831647, 5, [(2, 1), (11, 1), (373, 1), (9241, 1)]),
  (126691883, 2, [(2, 1), (197, 1), (321553, 1)]),
  (133890817, 5, [(2, 8), (3, 1), (174337, 1)]),
  (137044241, 3, [(2, 4), (5, 1), (149, 1), (11497, 1)])]
private def known27 : List ℕ := extendRecords known26 batch27
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified27 : checkRecords known26 batch27 = true := by decide +kernel
private theorem validated27 : RecordedPrimes known27 :=
  recordsSound known26 batch27 validated26 verified27

private def batch28 : List Certificate := [
  (142180399, 3, [(2, 1), (3, 2), (193, 1), (40927, 1)]),
  (163638341, 2, [(2, 2), (5, 1), (8181917, 1)]),
  (185811191, 11, [(2, 1), (5, 1), (17, 1), (1093007, 1)]),
  (186145327, 6, [(2, 1), (3, 2), (601, 1), (17207, 1)]),
  (206428811, 2, [(2, 1), (5, 1), (7, 1), (43, 1), (68581, 1)]),
  (407946619, 11, [(2, 1), (3, 4), (53, 1), (47513, 1)])]
private def known28 : List ℕ := extendRecords known27 batch28
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified28 : checkRecords known27 batch28 = true := by decide +kernel
private theorem validated28 : RecordedPrimes known28 :=
  recordsSound known27 batch28 validated27 verified28

private def batch29 : List Certificate := [
  (444273343, 3, [(2, 1), (3, 1), (17, 2), (173, 1), (1481, 1)]),
  (539834147, 2, [(2, 1), (347, 1), (777859, 1)]),
  (550124363, 2, [(2, 1), (37, 1), (7434113, 1)]),
  (570116237, 2, [(2, 2), (557, 1), (255887, 1)]),
  (744164539, 2, [(2, 1), (3, 1), (13, 1), (9540571, 1)]),
  (754745939, 2, [(2, 1), (29, 1), (13012861, 1)])]
private def known29 : List ℕ := extendRecords known28 batch29
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified29 : checkRecords known28 batch29 = true := by decide +kernel
private theorem validated29 : RecordedPrimes known29 :=
  recordsSound known28 batch29 validated28 verified29

private def batch30 : List Certificate := [
  (760151299, 2, [(2, 1), (3, 1), (126691883, 1)]),
  (775645991, 7, [(2, 1), (5, 1), (7, 2), (53, 1), (29867, 1)]),
  (786210811, 2, [(2, 1), (3, 1), (5, 1), (7, 1), (11, 2), (30941, 1)]),
  (1971622823, 5, [(2, 1), (13, 1), (75831647, 1)]),
  (2034182357, 2, [(2, 2), (373, 1), (1363393, 1)]),
  (2771873011, 10, [(2, 1), (3, 2), (5, 1), (541, 1), (56929, 1)])]
private def known30 : List ℕ := extendRecords known29 batch30
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified30 : checkRecords known29 batch30 = true := by decide +kernel
private theorem validated30 : RecordedPrimes known30 :=
  recordsSound known29 batch30 validated29 verified30

private def batch31 : List Certificate := [
  (7827628999, 3, [(2, 1), (3, 1), (7, 1), (127, 1), (1467497, 1)]),
  (13175928769, 14, [(2, 6), (3, 1), (1321, 1), (51949, 1)]),
  (70362933607, 3, [(2, 1), (3, 3), (7, 1), (186145327, 1)]),
  (116399615867, 2, [(2, 1), (131, 1), (444273343, 1)]),
  (160768634639, 7, [(2, 1), (29, 1), (2771873011, 1)]),
  (709349656663, 3, [(2, 1), (3, 3), (79, 1), (379, 1), (438733, 1)])]
private def known31 : List ℕ := extendRecords known30 batch31
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified31 : checkRecords known30 batch31 = true := by decide +kernel
private theorem validated31 : RecordedPrimes known31 :=
  recordsSound known30 batch31 validated30 verified31

private def batch32 : List Certificate := [
  (944362210159, 3, [(2, 1), (3, 4), (41, 1), (142180399, 1)]),
  (254341563608831, 17, [(2, 1), (5, 1), (631, 1), (148387, 1), (271639, 1)]),
  (3978410498498159, 11, [(2, 1), (65183, 1), (77563, 1), (393451, 1)]),
  (12988556756106937, 5, [(2, 3), (3, 1), (311, 1), (353, 1), (2593, 1), (1901131, 1)]),
  (103358072108161183, 3, [(2, 1), (3, 1), (13, 2), (29, 1), (17027, 1), (206428811, 1)]),
  (1199167050838923773, 2, [(2, 2), (4260649, 1), (70362933607, 1)])]
private def known32 : List ℕ := extendRecords known31 batch32
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified32 : checkRecords known31 batch32 = true := by decide +kernel
private theorem validated32 : RecordedPrimes known32 :=
  recordsSound known31 batch32 validated31 verified32

private def batch33 : List Certificate := [
  (1587020572681651741, 2, [(2, 2), (3, 1), (5, 1), (29, 1), (71, 1), (103, 1), (225529, 1), (553013, 1)]),
  (20320369775614306679, 7, [(2, 1), (7, 1), (967, 1), (9172591, 1), (163638341, 1)]),
  (28566370308269731339, 2, [(2, 1), (3, 2), (1587020572681651741, 1)]),
  (2514051819226437601669, 2, [(2, 2), (3, 1), (5413, 1), (332509, 1), (116399615867, 1)]),
  (4011350333531705452807, 3, [(2, 1), (3, 1), (7, 1), (2347, 1), (8563, 1), (78691, 1), (60391693, 1)]),
  (582830753016113168455897, 5, [(2, 3), (3, 1), (7, 1), (8713, 1), (561313, 1), (709349656663, 1)])]
private def known33 : List ℕ := extendRecords known32 batch33
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified33 : checkRecords known32 batch33 = true := by decide +kernel
private theorem validated33 : RecordedPrimes known33 :=
  recordsSound known32 batch33 validated32 verified33

private def batch34 : List Certificate := [
  (8737987578909545133321593, 3, [(2, 3), (7, 1), (37, 1), (326831, 1), (16411921, 1), (786210811, 1)]),
  (10710305390529653558994691, 22, [(2, 1), (3, 1), (5, 1), (89, 1), (4011350333531705452807, 1)]),
  (18029058008465567634423427, 2, [(2, 1), (3, 2), (7, 1), (29, 1), (19399349, 1), (254341563608831, 1)]),
  (33525191957862169594626551, 11, [(2, 1), (5, 2), (353, 1), (2069, 1), (972137, 1), (944362210159, 1)]),
  (1205293997237322032366794997, 2, [(2, 2), (11, 1), (47, 1), (582830753016113168455897, 1)]),
  (1511866122420689993488788151, 3, [(2, 1), (3, 1), (5, 2), (157, 1), (241, 1), (20509, 1), (12988556756106937, 1)])]
private def known34 : List ℕ := extendRecords known33 batch34
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified34 : checkRecords known33 batch34 = true := by decide +kernel
private theorem validated34 : RecordedPrimes known34 :=
  recordsSound known33 batch34 validated33 verified34

private def batch35 : List Certificate := [
  (8555793201804360393353241558023, 5, [(2, 1), (13, 1), (19, 2), (760151299, 1), (1199167050838923773, 1)]),
  (12442037989584459134426882915887, 3, [(2, 1), (3, 1), (43, 1), (5519, 1), (8737987578909545133321593, 1)]),
  (17111586403608720786706483116047, 5, [(2, 1), (8555793201804360393353241558023, 1)]),
  (870942659270912139409881804112091, 6, [(2, 1), (5, 1), (7, 1), (12442037989584459134426882915887, 1)]),
  (1732387998261867870632669655281759, 7, [(2, 1), (3169, 1), (5527, 1), (2433727, 1), (20320369775614306679, 1)]),
  (7406096098723552640573164985584597, 2, [(2, 2), (3, 1), (149, 1), (661, 1), (2492563, 1), (2514051819226437601669, 1)])]
private def known35 : List ℕ := extendRecords known34 batch35
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified35 : checkRecords known34 batch35 = true := by decide +kernel
private theorem validated35 : RecordedPrimes known35 :=
  recordsSound known34 batch35 validated34 verified35

private def batch36 : List Certificate := [
  (1087057522560260266611323092018738247, 5, [(2, 1), (47, 1), (181, 1), (4967, 1), (1598899, 1), (2022187, 1), (3978410498498159, 1)]),
  (14791320607159663404478931907503398513, 5, [(2, 4), (3, 2), (7, 1), (11, 1), (13, 2), (23, 1), (227, 1), (1511866122420689993488788151, 1)]),
  (7134113253577359862842918079245008560453, 2, [(2, 2), (3, 2), (7, 1), (11, 4), (113, 1), (17111586403608720786706483116047, 1)]),
  (42645316461615246654240004051490156837513, 3, [(2, 3), (187763, 1), (14749039, 1), (67383343, 1), (28566370308269731339, 1)]),
  (690675880540216261305236096095476671989489, 22, [(2, 4), (3, 1), (7, 1), (17, 2), (23, 1), (41887, 1), (1803203, 1), (39613303, 1), (103358072108161183, 1)]),
  (3187490500167892641499706877870694860114737, 3, [(2, 4), (1483, 1), (77543, 1), (1732387998261867870632669655281759, 1)])]
private def known36 : List ℕ := extendRecords known35 batch36
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified36 : checkRecords known35 batch36 = true := by decide +kernel
private theorem validated36 : RecordedPrimes known36 :=
  recordsSound known35 batch36 validated35 verified36

private def batch37 : List Certificate := [
  (6803821947209651410454737579124167923517733, 2, [(2, 2), (13, 1), (47, 1), (503, 1), (242621, 1), (680431, 1), (33525191957862169594626551, 1)]),
  (1076500504279907581694639329000627696474686157, 2, [(2, 2), (3, 1), (7, 1), (11, 1), (271, 1), (2333, 1), (83471, 1), (2061203, 1), (10710305390529653558994691, 1)]),
  (8551550708312303902489271246548259315982920201, 3, [(2, 3), (5, 2), (11, 1), (2281, 1), (9283, 1), (13963, 1), (729217, 1), (18029058008465567634423427, 1)]),
  (1048958837245206377252627802048731217104575932077, 2, [(2, 2), (38543, 1), (6803821947209651410454737579124167923517733, 1)]),
  (32281039962898595827763701616113336875025378498687, 5, [(2, 1), (3, 1), (11, 1), (43, 1), (83, 1), (101, 1), (383, 1), (3259, 1), (1087057522560260266611323092018738247, 1)]),
  (1566383014076263984864311075844616675310828353045951, 19, [(2, 1), (5, 2), (303379, 1), (10945087, 1), (7827628999, 1), (1205293997237322032366794997, 1)])]
private def known37 : List ℕ := extendRecords known36 batch37
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified37 : checkRecords known36 batch37 = true := by decide +kernel
private theorem validated37 : RecordedPrimes known37 :=
  recordsSound known36 batch37 validated36 verified37

private def batch38 : List Certificate := [
  (2003511379138344180552519101913076624669740030267071, 7, [(2, 1), (5, 1), (191, 1), (1048958837245206377252627802048731217104575932077, 1)]),
  (36058763764689433590547283387566140125750223324778927, 3, [(2, 1), (3, 1), (71, 1), (22859, 1), (29927, 1), (16706731, 1), (7406096098723552640573164985584597, 1)]),
  (112601569074921514033382595362002098041643079693764587, 2, [(2, 1), (6583693, 1), (8551550708312303902489271246548259315982920201, 1)]),
  (5414439677955525444790581341173408944079790234117273681, 3, [(2, 4), (5, 1), (53, 1), (63277, 1), (2828797, 1), (7134113253577359862842918079245008560453, 1)]),
  (50060896797216974281734407085288116743507436684360110769, 3, [(2, 4), (7, 2), (23, 1), (43, 1), (67, 1), (302317, 1), (3187490500167892641499706877870694860114737, 1)]),
  (49702903207580013978317433304987989955053093856168927605191, 23, [(2, 1), (5, 1), (23, 1), (73, 1), (91703, 1), (32281039962898595827763701616113336875025378498687, 1)])]
private def known38 : List ℕ := extendRecords known37 batch38
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified38 : checkRecords known37 batch38 = true := by decide +kernel
private theorem validated38 : RecordedPrimes known38 :=
  recordsSound known37 batch38 validated37 verified38

private def batch39 : List Certificate := [
  (163001769421997920429797238466231864698450179823353269446457, 3, [(2, 3), (17, 1), (37767053, 1), (744164539, 1), (42645316461615246654240004051490156837513, 1)]),
  (232821377228100115457315447193943929429039264697866828127921, 33, [(2, 4), (3, 1), (5, 1), (407946619, 1), (160768634639, 1), (14791320607159663404478931907503398513, 1)]),
  (6398128095726635832679719154774377466358879171130107370409301, 2, [(2, 2), (5, 2), (11, 1), (73, 1), (79, 1), (479, 1), (6091, 1), (500509, 1), (690675880540216261305236096095476671989489, 1)]),
  (17215124514268758819592057268695084026239495569403300637842201, 7, [(2, 3), (5, 2), (31, 1), (77003, 1), (36058763764689433590547283387566140125750223324778927, 1)]),
  (17535931660890728355097308926719744990316707011037871921494549, 2, [(2, 2), (3, 1), (29191, 1), (50060896797216974281734407085288116743507436684360110769, 1)]),
  (160638429415000388050579274398923542760749585521233466642368187, 3, [(2, 1), (3, 2), (41, 1), (12263, 1), (365251, 1), (28300333, 1), (1971622823, 1), (870942659270912139409881804112091, 1)])]
private def known39 : List ℕ := extendRecords known38 batch39
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified39 : checkRecords known38 batch39 = true := by decide +kernel
private theorem validated39 : RecordedPrimes known39 :=
  recordsSound known38 batch39 validated38 verified39

private def batch40 : List Certificate := [
  (14345123288294007327376777467441475872850844429304612179956129637413, 2, [(2, 2), (3, 1), (11, 1), (941, 1), (21329821, 1), (5414439677955525444790581341173408944079790234117273681, 1)]),
  (18447420509964966104040652394810608402062743626920331722809185862269, 2, [(2, 2), (3, 2), (197, 1), (257, 1), (8231, 1), (613747, 1), (2003511379138344180552519101913076624669740030267071, 1)]),
  (109371111865282447845411895234806010786695927555216579676795257473333, 2, [(2, 2), (550124363, 1), (49702903207580013978317433304987989955053093856168927605191, 1)]),
  (10917916505205432502651480950000451288550196685976751668486526721271009, 3, [(2, 5), (67, 1), (290393, 1), (17535931660890728355097308926719744990316707011037871921494549, 1)]),
  (14909796388965607134586226733905214934462755608741300153203070717100301, 6, [(2, 2), (3, 1), (5, 2), (13, 1), (109, 1), (577, 1), (539834147, 1), (112601569074921514033382595362002098041643079693764587, 1)]),
  (24353813245498910829039582131507931724239934663914559386327775754220929, 6, [(2, 7), (7, 1), (2539, 1), (754745939, 1), (13175928769, 1), (1076500504279907581694639329000627696474686157, 1)])]
private def known40 : List ℕ := extendRecords known39 batch40
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified40 : checkRecords known39 batch40 = true := by decide +kernel
private theorem validated40 : RecordedPrimes known40 :=
  recordsSound known39 batch40 validated39 verified40

private def batch41 : List Certificate := [
  (765930179503331259374902255170191728290882229459753853925512364380151289, 13, [(2, 3), (3, 2), (16111, 1), (207227, 1), (2034182357, 1), (1566383014076263984864311075844616675310828353045951, 1)]),
  (2698673146402774891360107038836843903137758765182175327729755799791332011, 2, [(2, 1), (5, 1), (14629, 1), (18447420509964966104040652394810608402062743626920331722809185862269, 1)]),
  (515446570962930004249780444417837185499311924149795487596383357760139671363, 2, [(2, 1), (59, 1), (113, 1), (331, 1), (727019, 1), (160638429415000388050579274398923542760749585521233466642368187, 1)]),
  (99481188195845490820207625772642576801367201360910529106101988047706955287789, 2, [(2, 2), (3, 2), (19, 1), (29, 1), (347, 1), (647, 1), (137044241, 1), (163001769421997920429797238466231864698450179823353269446457, 1)]),
  (157740861346029741675729013545323836392965814722137177794137452351706237295401, 6, [(2, 3), (5, 2), (463, 1), (467, 1), (570116237, 1), (6398128095726635832679719154774377466358879171130107370409301, 1)]),
  (249014264222994787512582538030682992973289990341641378395619307407628674137539, 2, [(2, 1), (27457, 1), (316109, 1), (14345123288294007327376777467441475872850844429304612179956129637413, 1)])]
private def known41 : List ℕ := extendRecords known40 batch41
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified41 : checkRecords known40 batch41 = true := by decide +kernel
private theorem validated41 : RecordedPrimes known41 :=
  recordsSound known40 batch41 validated40 verified41

private def batch42 : List Certificate := [
  (2449724259322695211447612784651323453733667333512421779237761455674783773925261, 2, [(2, 2), (5, 1), (37, 1), (181, 1), (751, 1), (24353813245498910829039582131507931724239934663914559386327775754220929, 1)]),
  (7637205361771973915610658808595136748261143536160602000109259246517444725683363, 11, [(2, 1), (3, 1), (11, 1), (41, 1), (15628607, 1), (775645991, 1), (232821377228100115457315447193943929429039264697866828127921, 1)]),
  (19597794074581561691580902277210587629869338668099374233902091645398270191402089, 3, [(2, 3), (2449724259322695211447612784651323453733667333512421779237761455674783773925261, 1)]),
  (3899961020841730776624599553164906938343998394951775472546516237434255768082384561, 7, [(2, 4), (3, 1), (5, 1), (11, 1), (23, 1), (83857, 1), (765930179503331259374902255170191728290882229459753853925512364380151289, 1)]),
  (822891775397605193867790505717795363990583661334824624707314926098627967065375936717, 2, [(2, 2), (13, 1), (97, 1), (2131, 1), (33214157, 1), (133890817, 1), (17215124514268758819592057268695084026239495569403300637842201, 1)]),
  (183504865913665958232517282775068366169900156477665891309731228519994036655578833614441, 7, [(2, 3), (5, 1), (11, 1), (29, 1), (457, 1), (1873, 1), (4451, 1), (34513, 1), (109371111865282447845411895234806010786695927555216579676795257473333, 1)])]
private def known42 : List ℕ := extendRecords known41 batch42
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified42 : checkRecords known41 batch42 = true := by decide +kernel
private theorem validated42 : RecordedPrimes known42 :=
  recordsSound known41 batch42 validated41 verified42

private def batch43 : List Certificate := [
  (41655604562402172518781423189940519120567335520430157327308988874038646320816395228712191, 7, [(2, 1), (5, 1), (79, 1), (113, 1), (4271, 1), (5281, 1), (1894883, 1), (10917916505205432502651480950000451288550196685976751668486526721271009, 1)]),
  (9539133444790097506800945910496378878609919834178506027953758452154850007466954507364921637, 2, [(2, 2), (7, 1), (37, 1), (199, 1), (185811191, 1), (249014264222994787512582538030682992973289990341641378395619307407628674137539, 1)]),
  (2222618092636092719084620397145656278716111321363591904513225719352080051739800400216014785231, 7, [(2, 1), (5, 1), (7, 1), (37, 1), (41, 1), (18059, 1), (7347563, 1), (157740861346029741675729013545323836392965814722137177794137452351706237295401, 1)]),
  (531205724140026159861224274917811850613150605805898465178660946925147132365812295651627520992257, 5, [(2, 10), (3, 1), (7, 1), (331, 1), (12011, 1), (813583, 1), (7637205361771973915610658808595136748261143536160602000109259246517444725683363, 1)])]
private def known43 : List ℕ := extendRecords known42 batch43
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified43 : checkRecords known42 batch43 = true := by decide +kernel
private theorem validated43 : RecordedPrimes known43 :=
  recordsSound known42 batch43 validated42 verified43

set_option maxRecDepth 8192 in
private theorem witness41 : ∃ c, Admissible 41 c ∧ c < prime 41 ^ 2 := by
  have hp : prime 41 = 179 := by
    change Nat.nth Nat.Prime 40 = 179
    have hcount : Nat.count Nat.Prime 179 = 40 := by decide +kernel
    rw [← hcount, Nat.nth_count (by decide +kernel : Nat.Prime 179)]
  have hprimorial : primorial 179 = 29819592777931214269172453467810429868925511217482600306406141434158090 := by decide +kernel
  refine ⟨21256, ⟨by decide, ⟨10628, by decide⟩, ?_⟩, ?_⟩
  · change (primorial (prime 41) / 2 + 21256).Prime
    rw [hp, hprimorial]
    exact validated43 14909796388965607134586226733905214934462755608741300153203070717100301 (by decide +kernel)
  · rw [hp]
    decide

set_option maxRecDepth 8192 in
private theorem witness42 : ∃ c, Admissible 42 c ∧ c < prime 42 ^ 2 := by
  have hp : prime 42 = 181 := by
    change Nat.nth Nat.Prime 41 = 181
    have hcount : Nat.count Nat.Prime 181 = 41 := by decide +kernel
    rw [← hcount, Nat.nth_count (by decide +kernel : Nat.Prime 181)]
  have hprimorial : primorial 181 = 5397346292805549782720214077673687806275517530364350655459511599582614290 := by decide +kernel
  refine ⟨24866, ⟨by decide, ⟨12433, by decide⟩, ?_⟩, ?_⟩
  · change (primorial (prime 42) / 2 + 24866).Prime
    rw [hp, hprimorial]
    exact validated43 2698673146402774891360107038836843903137758765182175327729755799791332011 (by decide +kernel)
  · rw [hp]
    decide

set_option maxRecDepth 8192 in
private theorem witness43 : ∃ c, Admissible 43 c ∧ c < prime 43 ^ 2 := by
  have hp : prime 43 = 191 := by
    change Nat.nth Nat.Prime 42 = 191
    have hcount : Nat.count Nat.Prime 191 = 42 := by decide +kernel
    rw [← hcount, Nat.nth_count (by decide +kernel : Nat.Prime 191)]
  have hprimorial : primorial 191 = 1030893141925860008499560888835674370998623848299590975192766715520279329390 := by decide +kernel
  refine ⟨6668, ⟨by decide, ⟨3334, by decide⟩, ?_⟩, ?_⟩
  · change (primorial (prime 43) / 2 + 6668).Prime
    rw [hp, hprimorial]
    exact validated43 515446570962930004249780444417837185499311924149795487596383357760139671363 (by decide +kernel)
  · rw [hp]
    decide

set_option maxRecDepth 8192 in
private theorem witness44 : ∃ c, Admissible 44 c ∧ c < prime 44 ^ 2 := by
  have hp : prime 44 = 193 := by
    change Nat.nth Nat.Prime 43 = 193
    have hcount : Nat.count Nat.Prime 193 = 43 := by decide +kernel
    rw [← hcount, Nat.nth_count (by decide +kernel : Nat.Prime 193)]
  have hprimorial : primorial 193 = 198962376391690981640415251545285153602734402721821058212203976095413910572270 := by decide +kernel
  refine ⟨1654, ⟨by decide, ⟨827, by decide⟩, ?_⟩, ?_⟩
  · change (primorial (prime 44) / 2 + 1654).Prime
    rw [hp, hprimorial]
    exact validated43 99481188195845490820207625772642576801367201360910529106101988047706955287789 (by decide +kernel)
  · rw [hp]
    decide

set_option maxRecDepth 8192 in
private theorem witness45 : ∃ c, Admissible 45 c ∧ c < prime 45 ^ 2 := by
  have hp : prime 45 = 197 := by
    change Nat.nth Nat.Prime 44 = 197
    have hcount : Nat.count Nat.Prime 197 = 44 := by decide +kernel
    rw [← hcount, Nat.nth_count (by decide +kernel : Nat.Prime 197)]
  have hprimorial : primorial 197 = 39195588149163123383161804554421175259738677336198748467804183290796540382737190 := by decide +kernel
  refine ⟨33494, ⟨by decide, ⟨16747, by decide⟩, ?_⟩, ?_⟩
  · change (primorial (prime 45) / 2 + 33494).Prime
    rw [hp, hprimorial]
    exact validated43 19597794074581561691580902277210587629869338668099374233902091645398270191402089 (by decide +kernel)
  · rw [hp]
    decide

set_option maxRecDepth 8192 in
private theorem witness46 : ∃ c, Admissible 46 c ∧ c < prime 46 ^ 2 := by
  have hp : prime 46 = 199 := by
    change Nat.nth Nat.Prime 45 = 199
    have hcount : Nat.count Nat.Prime 199 = 45 := by decide +kernel
    rw [← hcount, Nat.nth_count (by decide +kernel : Nat.Prime 199)]
  have hprimorial : primorial 199 = 7799922041683461553249199106329813876687996789903550945093032474868511536164700810 := by decide +kernel
  refine ⟨34156, ⟨by decide, ⟨17078, by decide⟩, ?_⟩, ?_⟩
  · change (primorial (prime 46) / 2 + 34156).Prime
    rw [hp, hprimorial]
    exact validated43 3899961020841730776624599553164906938343998394951775472546516237434255768082384561 (by decide +kernel)
  · rw [hp]
    decide

set_option maxRecDepth 8192 in
private theorem witness47 : ∃ c, Admissible 47 c ∧ c < prime 47 ^ 2 := by
  have hp : prime 47 = 211 := by
    change Nat.nth Nat.Prime 46 = 211
    have hcount : Nat.count Nat.Prime 211 = 46 := by decide +kernel
    rw [← hcount, Nat.nth_count (by decide +kernel : Nat.Prime 211)]
  have hprimorial : primorial 211 = 1645783550795210387735581011435590727981167322669649249414629852197255934130751870910 := by decide +kernel
  refine ⟨1262, ⟨by decide, ⟨631, by decide⟩, ?_⟩, ?_⟩
  · change (primorial (prime 47) / 2 + 1262).Prime
    rw [hp, hprimorial]
    exact validated43 822891775397605193867790505717795363990583661334824624707314926098627967065375936717 (by decide +kernel)
  · rw [hp]
    decide

set_option maxRecDepth 8192 in
private theorem witness48 : ∃ c, Admissible 48 c ∧ c < prime 48 ^ 2 := by
  have hp : prime 48 = 223 := by
    change Nat.nth Nat.Prime 47 = 223
    have hcount : Nat.count Nat.Prime 223 = 47 := by decide +kernel
    rw [← hcount, Nat.nth_count (by decide +kernel : Nat.Prime 223)]
  have hprimorial : primorial 223 = 367009731827331916465034565550136732339800312955331782619462457039988073311157667212930 := by decide +kernel
  refine ⟨7976, ⟨by decide, ⟨3988, by decide⟩, ?_⟩, ?_⟩
  · change (primorial (prime 48) / 2 + 7976).Prime
    rw [hp, hprimorial]
    exact validated43 183504865913665958232517282775068366169900156477665891309731228519994036655578833614441 (by decide +kernel)
  · rw [hp]
    decide

set_option maxRecDepth 8192 in
private theorem witness49 : ∃ c, Admissible 49 c ∧ c < prime 49 ^ 2 := by
  have hp : prime 49 = 227 := by
    change Nat.nth Nat.Prime 48 = 227
    have hcount : Nat.count Nat.Prime 227 = 48 := by decide +kernel
    rw [← hcount, Nat.nth_count (by decide +kernel : Nat.Prime 227)]
  have hprimorial : primorial 227 = 83311209124804345037562846379881038241134671040860314654617977748077292641632790457335110 := by decide +kernel
  refine ⟨44636, ⟨by decide, ⟨22318, by decide⟩, ?_⟩, ?_⟩
  · change (primorial (prime 49) / 2 + 44636).Prime
    rw [hp, hprimorial]
    exact validated43 41655604562402172518781423189940519120567335520430157327308988874038646320816395228712191 (by decide +kernel)
  · rw [hp]
    decide

set_option maxRecDepth 8192 in
private theorem witness50 : ∃ c, Admissible 50 c ∧ c < prime 50 ^ 2 := by
  have hp : prime 50 = 229 := by
    change Nat.nth Nat.Prime 49 = 229
    have hcount : Nat.count Nat.Prime 229 = 49 := by decide +kernel
    rw [← hcount, Nat.nth_count (by decide +kernel : Nat.Prime 229)]
  have hprimorial : primorial 229 = 19078266889580195013601891820992757757219839668357012055907516904309700014933909014729740190 := by decide +kernel
  refine ⟨51542, ⟨by decide, ⟨25771, by decide⟩, ?_⟩, ?_⟩
  · change (primorial (prime 50) / 2 + 51542).Prime
    rw [hp, hprimorial]
    exact validated43 9539133444790097506800945910496378878609919834178506027953758452154850007466954507364921637 (by decide +kernel)
  · rw [hp]
    decide

set_option maxRecDepth 8192 in
private theorem witness51 : ∃ c, Admissible 51 c ∧ c < prime 51 ^ 2 := by
  have hp : prime 51 = 233 := by
    change Nat.nth Nat.Prime 50 = 233
    have hcount : Nat.count Nat.Prime 233 = 50 := by decide +kernel
    rw [← hcount, Nat.nth_count (by decide +kernel : Nat.Prime 233)]
  have hprimorial : primorial 233 = 4445236185272185438169240794291312557432222642727183809026451438704160103479600800432029464270 := by decide +kernel
  refine ⟨53096, ⟨by decide, ⟨26548, by decide⟩, ?_⟩, ?_⟩
  · change (primorial (prime 51) / 2 + 53096).Prime
    rw [hp, hprimorial]
    exact validated43 2222618092636092719084620397145656278716111321363591904513225719352080051739800400216014785231 (by decide +kernel)
  · rw [hp]
    decide

set_option maxRecDepth 8192 in
private theorem witness52 : ∃ c, Admissible 52 c ∧ c < prime 52 ^ 2 := by
  have hp : prime 52 = 239 := by
    change Nat.nth Nat.Prime 51 = 239
    have hcount : Nat.count Nat.Prime 239 = 51 := by decide +kernel
    rw [← hcount, Nat.nth_count (by decide +kernel : Nat.Prime 239)]
  have hprimorial : primorial 239 = 1062411448280052319722448549835623701226301211611796930357321893850294264731624591303255041960530 := by decide +kernel
  refine ⟨11992, ⟨by decide, ⟨5996, by decide⟩, ?_⟩, ?_⟩
  · change (primorial (prime 52) / 2 + 11992).Prime
    rw [hp, hprimorial]
    exact validated43 531205724140026159861224274917811850613150605805898465178660946925147132365812295651627520992257 (by decide +kernel)
  · rw [hp]
    decide

end A399052Tail

open A399052Tail in
theorem OMA.solution : OMA.R_oeis_a399052_R1_H2_R1.H1 := by
  intro n hn hupper
  interval_cases n
  · exact witness41
  · exact witness42
  · exact witness43
  · exact witness44
  · exact witness45
  · exact witness46
  · exact witness47
  · exact witness48
  · exact witness49
  · exact witness50
  · exact witness51
  · exact witness52
