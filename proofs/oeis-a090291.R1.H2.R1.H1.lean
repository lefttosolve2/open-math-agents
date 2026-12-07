import OMAReductions.R_oeis_a090291_R1_H2_R1
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

namespace OMA.A090291

open OMA.S_oeis_a090291

private theorem least_exp_of_ordered_pair {n p q : ℕ} (hn : 0 < n)
    (hq : q.Prime) (hle : q ≤ p) (h : p+q = 10^n) : LeastExp p n := by
  have hdiff : 10^n-p = q := by omega
  have hpow : (10 : ℕ)^n = 10^(n-1)*10 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hlarge : 10^(n-1) ≤ p := by
    rw [hpow] at h
    omega
  refine ⟨hdiff ▸ hq, ?_⟩
  intro k hk
  have hle' : 10^k ≤ p :=
    (Nat.pow_le_pow_right (by decide : 0 < 10) (show k ≤ n-1 by omega)).trans hlarge
  simpa only [Nat.sub_eq_zero_of_le hle'] using (by decide : ¬ Nat.Prime 0)

/-- In a Goldbach decomposition of a positive power of ten, the larger
prime exceeds every smaller power of ten. It has the required exponent. -/
theorem least_exp_iff_pair (n : ℕ) (hn : 0 < n) :
    (∃ p : ℕ, p.Prime ∧ LeastExp p n) ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=10^n := by
  constructor
  · rintro ⟨p, hp, hq, _⟩
    have hpos := hq.pos
    exact ⟨p, 10^n-p, hp, hq, by omega⟩
  · rintro ⟨p, q, hp, hq, hsum⟩
    rcases le_total q p with hle | hle
    · exact ⟨p, hp, least_exp_of_ordered_pair hn hq hle hsum⟩
    · exact ⟨q, hq, least_exp_of_ordered_pair hn hp hle (by omega)⟩

end OMA.A090291

namespace A090291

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
      known.contains qk.1 &&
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
    rw [Bool.and_eq_true] at h
    exact hk _ (List.contains_iff_mem.mp h.1)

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

private theorem recordedCons {p : ℕ} {known : List ℕ}
    (hp : p.Prime) (hk : RecordedPrimes known) : RecordedPrimes (p :: known) := by
  intro q hq
  rcases List.mem_cons.mp hq with heq | hm
  · exact heq.symm ▸ hp
  · exact hk _ hm

private theorem small_prime_2 : (2 : ℕ).Prime := by norm_num
private theorem small_prime_3 : (3 : ℕ).Prime := by norm_num
private theorem small_prime_5 : (5 : ℕ).Prime := by norm_num
private theorem small_prime_7 : (7 : ℕ).Prime := by norm_num
private theorem small_prime_11 : (11 : ℕ).Prime := by norm_num
private theorem small_prime_13 : (13 : ℕ).Prime := by norm_num
private theorem small_prime_17 : (17 : ℕ).Prime := by norm_num
private theorem small_prime_19 : (19 : ℕ).Prime := by norm_num
private theorem small_prime_23 : (23 : ℕ).Prime := by norm_num
private theorem small_prime_29 : (29 : ℕ).Prime := by norm_num
private theorem small_prime_31 : (31 : ℕ).Prime := by norm_num
private theorem small_prime_41 : (41 : ℕ).Prime := by norm_num
private theorem small_prime_43 : (43 : ℕ).Prime := by norm_num
private theorem small_prime_47 : (47 : ℕ).Prime := by norm_num
private theorem small_prime_53 : (53 : ℕ).Prime := by norm_num
private theorem small_prime_59 : (59 : ℕ).Prime := by norm_num
private theorem small_prime_61 : (61 : ℕ).Prime := by norm_num
private theorem small_prime_67 : (67 : ℕ).Prime := by norm_num
private theorem small_prime_71 : (71 : ℕ).Prime := by norm_num
private theorem small_prime_73 : (73 : ℕ).Prime := by norm_num
private theorem small_prime_79 : (79 : ℕ).Prime := by norm_num
private theorem small_prime_83 : (83 : ℕ).Prime := by norm_num
private theorem small_prime_89 : (89 : ℕ).Prime := by norm_num
private theorem small_prime_101 : (101 : ℕ).Prime := by norm_num
private theorem small_prime_103 : (103 : ℕ).Prime := by norm_num
private theorem small_prime_113 : (113 : ℕ).Prime := by norm_num
private theorem small_prime_127 : (127 : ℕ).Prime := by norm_num
private theorem small_prime_137 : (137 : ℕ).Prime := by norm_num
private theorem small_prime_157 : (157 : ℕ).Prime := by norm_num
private theorem small_prime_173 : (173 : ℕ).Prime := by norm_num
private theorem small_prime_191 : (191 : ℕ).Prime := by norm_num
private theorem small_prime_197 : (197 : ℕ).Prime := by norm_num
private theorem small_prime_211 : (211 : ℕ).Prime := by norm_num
private theorem small_prime_223 : (223 : ℕ).Prime := by norm_num
private theorem small_prime_229 : (229 : ℕ).Prime := by norm_num
private theorem small_prime_263 : (263 : ℕ).Prime := by norm_num
private theorem small_prime_311 : (311 : ℕ).Prime := by norm_num
private theorem small_prime_313 : (313 : ℕ).Prime := by norm_num
private theorem small_prime_317 : (317 : ℕ).Prime := by norm_num
private theorem small_prime_337 : (337 : ℕ).Prime := by norm_num
private theorem small_prime_367 : (367 : ℕ).Prime := by norm_num
private theorem small_prime_463 : (463 : ℕ).Prime := by norm_num
private theorem small_prime_563 : (563 : ℕ).Prime := by norm_num
private theorem small_prime_607 : (607 : ℕ).Prime := by norm_num
private theorem small_prime_643 : (643 : ℕ).Prime := by norm_num
private theorem small_prime_709 : (709 : ℕ).Prime := by norm_num
private theorem small_prime_733 : (733 : ℕ).Prime := by norm_num
private theorem small_prime_751 : (751 : ℕ).Prime := by norm_num
private theorem small_prime_761 : (761 : ℕ).Prime := by norm_num
private theorem small_prime_811 : (811 : ℕ).Prime := by norm_num
private theorem small_prime_827 : (827 : ℕ).Prime := by norm_num
private theorem small_prime_853 : (853 : ℕ).Prime := by norm_num
private theorem small_prime_907 : (907 : ℕ).Prime := by norm_num
private theorem small_prime_911 : (911 : ℕ).Prime := by norm_num
private theorem small_prime_929 : (929 : ℕ).Prime := by norm_num
private theorem small_prime_1109 : (1109 : ℕ).Prime := by norm_num
private theorem small_prime_1237 : (1237 : ℕ).Prime := by norm_num
private theorem small_prime_1291 : (1291 : ℕ).Prime := by norm_num
private theorem small_prime_1319 : (1319 : ℕ).Prime := by norm_num
private theorem small_prime_1373 : (1373 : ℕ).Prime := by norm_num
private theorem small_prime_1453 : (1453 : ℕ).Prime := by norm_num
private theorem small_prime_1493 : (1493 : ℕ).Prime := by norm_num
private theorem small_prime_1613 : (1613 : ℕ).Prime := by norm_num
private theorem small_prime_1669 : (1669 : ℕ).Prime := by norm_num
private theorem small_prime_1777 : (1777 : ℕ).Prime := by norm_num
private theorem small_prime_1873 : (1873 : ℕ).Prime := by norm_num
private theorem small_prime_2069 : (2069 : ℕ).Prime := by norm_num
private theorem small_prime_2221 : (2221 : ℕ).Prime := by norm_num
private theorem small_prime_2239 : (2239 : ℕ).Prime := by norm_num
private theorem small_prime_2297 : (2297 : ℕ).Prime := by norm_num

private def dependencies1 : List ℕ := [2, 3, 5, 7, 11, 13, 19, 41, 71, 73, 127, 223, 313]
private theorem provedDependencies1 : RecordedPrimes dependencies1 := by
  unfold dependencies1
  apply recordedCons small_prime_2
  apply recordedCons small_prime_3
  apply recordedCons small_prime_5
  apply recordedCons small_prime_7
  apply recordedCons small_prime_11
  apply recordedCons small_prime_13
  apply recordedCons small_prime_19
  apply recordedCons small_prime_41
  apply recordedCons small_prime_71
  apply recordedCons small_prime_73
  apply recordedCons small_prime_127
  apply recordedCons small_prime_223
  apply recordedCons small_prime_313
  simp [RecordedPrimes]

private def batch1 : List Certificate := [
  (2677, 2, [(2, 2), (3, 1), (223, 1)]),
  (2699, 2, [(2, 1), (19, 1), (71, 1)]),
  (2861, 2, [(2, 2), (5, 1), (11, 1), (13, 1)]),
  (3797, 2, [(2, 2), (13, 1), (73, 1)]),
  (5009, 3, [(2, 4), (313, 1)]),
  (5081, 3, [(2, 3), (5, 1), (127, 1)]),
  (5167, 6, [(2, 1), (3, 2), (7, 1), (41, 1)]),
  (5399, 7, [(2, 1), (2699, 1)])]
private def known1 : List ℕ := extendRecords dependencies1 batch1
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified1 : checkRecords dependencies1 batch1 = true := by decide +kernel
private theorem validated1 : RecordedPrimes known1 :=
  recordsSound dependencies1 batch1 provedDependencies1 verified1

private def dependencies2 : List ℕ := [2, 3, 5, 7, 13, 19, 23, 29, 79, 211, 367, 811, 907, 1319, 2861]
private theorem provedDependencies2 : RecordedPrimes dependencies2 := by
  unfold dependencies2
  apply recordedCons small_prime_2
  apply recordedCons small_prime_3
  apply recordedCons small_prime_5
  apply recordedCons small_prime_7
  apply recordedCons small_prime_13
  apply recordedCons small_prime_19
  apply recordedCons small_prime_23
  apply recordedCons small_prime_29
  apply recordedCons small_prime_79
  apply recordedCons small_prime_211
  apply recordedCons small_prime_367
  apply recordedCons small_prime_811
  apply recordedCons small_prime_907
  apply recordedCons small_prime_1319
  apply recordedCons (validated1 2861 (by decide +kernel))
  simp [RecordedPrimes]

private def batch2 : List Certificate := [
  (5443, 2, [(2, 1), (3, 1), (907, 1)]),
  (8111, 11, [(2, 1), (5, 1), (811, 1)]),
  (8863, 3, [(2, 1), (3, 1), (7, 1), (211, 1)]),
  (9829, 10, [(2, 2), (3, 3), (7, 1), (13, 1)]),
  (16883, 2, [(2, 1), (23, 1), (367, 1)]),
  (17167, 3, [(2, 1), (3, 1), (2861, 1)]),
  (45821, 2, [(2, 2), (5, 1), (29, 1), (79, 1)]),
  (50123, 2, [(2, 1), (19, 1), (1319, 1)])]
private def known2 : List ℕ := extendRecords dependencies2 batch2
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified2 : checkRecords dependencies2 batch2 = true := by decide +kernel
private theorem validated2 : RecordedPrimes known2 :=
  recordsSound dependencies2 batch2 provedDependencies2 verified2

private def dependencies3 : List ℕ := [2, 3, 5, 7, 11, 17, 23, 47, 71, 157, 751, 1237, 1291, 2221, 5443, 8863]
private theorem provedDependencies3 : RecordedPrimes dependencies3 := by
  unfold dependencies3
  apply recordedCons small_prime_2
  apply recordedCons small_prime_3
  apply recordedCons small_prime_5
  apply recordedCons small_prime_7
  apply recordedCons small_prime_11
  apply recordedCons small_prime_17
  apply recordedCons small_prime_23
  apply recordedCons small_prime_47
  apply recordedCons small_prime_71
  apply recordedCons small_prime_157
  apply recordedCons small_prime_751
  apply recordedCons small_prime_1237
  apply recordedCons small_prime_1291
  apply recordedCons small_prime_2221
  apply recordedCons (validated2 5443 (by decide +kernel))
  apply recordedCons (validated2 8863 (by decide +kernel))
  simp [RecordedPrimes]

private def batch3 : List Certificate := [
  (106357, 2, [(2, 2), (3, 1), (8863, 1)]),
  (116279, 7, [(2, 1), (47, 1), (1237, 1)]),
  (119747, 2, [(2, 1), (11, 1), (5443, 1)]),
  (160141, 2, [(2, 2), (3, 1), (5, 1), (17, 1), (157, 1)]),
  (639853, 2, [(2, 2), (3, 1), (71, 1), (751, 1)]),
  (950177, 3, [(2, 5), (23, 1), (1291, 1)]),
  (5765077, 2, [(2, 2), (3, 2), (160141, 1)]),
  (9950081, 3, [(2, 7), (5, 1), (7, 1), (2221, 1)])]
private def known3 : List ℕ := extendRecords dependencies3 batch3
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified3 : checkRecords dependencies3 batch3 = true := by decide +kernel
private theorem validated3 : RecordedPrimes known3 :=
  recordsSound dependencies3 batch3 provedDependencies3 verified3

private def dependencies4 : List ℕ := [2, 3, 5, 7, 17, 19, 23, 29, 47, 67, 79, 223, 263, 337, 733, 853, 1613, 5167, 16883, 106357, 639853, 5765077]
private theorem provedDependencies4 : RecordedPrimes dependencies4 := by
  unfold dependencies4
  apply recordedCons small_prime_2
  apply recordedCons small_prime_3
  apply recordedCons small_prime_5
  apply recordedCons small_prime_7
  apply recordedCons small_prime_17
  apply recordedCons small_prime_19
  apply recordedCons small_prime_23
  apply recordedCons small_prime_29
  apply recordedCons small_prime_47
  apply recordedCons small_prime_67
  apply recordedCons small_prime_79
  apply recordedCons small_prime_223
  apply recordedCons small_prime_263
  apply recordedCons small_prime_337
  apply recordedCons small_prime_733
  apply recordedCons small_prime_853
  apply recordedCons small_prime_1613
  apply recordedCons (validated1 5167 (by decide +kernel))
  apply recordedCons (validated2 16883 (by decide +kernel))
  apply recordedCons (validated3 106357 (by decide +kernel))
  apply recordedCons (validated3 639853 (by decide +kernel))
  apply recordedCons (validated3 5765077 (by decide +kernel))
  simp [RecordedPrimes]

private def batch4 : List Certificate := [
  (21755003, 2, [(2, 1), (17, 1), (639853, 1)]),
  (34590463, 3, [(2, 1), (3, 1), (5765077, 1)]),
  (37012237, 2, [(2, 2), (3, 1), (29, 1), (106357, 1)]),
  (78931093, 2, [(2, 2), (3, 1), (19, 1), (67, 1), (5167, 1)]),
  (99950831, 13, [(2, 1), (5, 1), (7, 1), (19, 1), (223, 1), (337, 1)]),
  (999955457, 3, [(2, 10), (47, 1), (79, 1), (263, 1)]),
  (8835920647, 3, [(2, 1), (3, 1), (7, 1), (17, 1), (733, 1), (16883, 1)]),
  (9999961253, 2, [(2, 2), (23, 1), (79, 1), (853, 1), (1613, 1)])]
private def known4 : List ℕ := extendRecords dependencies4 batch4
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified4 : checkRecords dependencies4 batch4 = true := by decide +kernel
private theorem validated4 : RecordedPrimes known4 :=
  recordsSound dependencies4 batch4 provedDependencies4 verified4

private def dependencies5 : List ℕ := [2, 5, 7, 11, 13, 19, 23, 29, 41, 59, 61, 71, 73, 83, 89, 137, 197, 211, 263, 311, 317, 337, 563, 911, 1109, 1493, 1669, 1777, 2069, 2297, 3797, 5009, 5399, 8111, 9829, 45821, 21755003]
private theorem provedDependencies5 : RecordedPrimes dependencies5 := by
  unfold dependencies5
  apply recordedCons small_prime_2
  apply recordedCons small_prime_5
  apply recordedCons small_prime_7
  apply recordedCons small_prime_11
  apply recordedCons small_prime_13
  apply recordedCons small_prime_19
  apply recordedCons small_prime_23
  apply recordedCons small_prime_29
  apply recordedCons small_prime_41
  apply recordedCons small_prime_59
  apply recordedCons small_prime_61
  apply recordedCons small_prime_71
  apply recordedCons small_prime_73
  apply recordedCons small_prime_83
  apply recordedCons small_prime_89
  apply recordedCons small_prime_137
  apply recordedCons small_prime_197
  apply recordedCons small_prime_211
  apply recordedCons small_prime_263
  apply recordedCons small_prime_311
  apply recordedCons small_prime_317
  apply recordedCons small_prime_337
  apply recordedCons small_prime_563
  apply recordedCons small_prime_911
  apply recordedCons small_prime_1109
  apply recordedCons small_prime_1493
  apply recordedCons small_prime_1669
  apply recordedCons small_prime_1777
  apply recordedCons small_prime_2069
  apply recordedCons small_prime_2297
  apply recordedCons (validated1 3797 (by decide +kernel))
  apply recordedCons (validated1 5009 (by decide +kernel))
  apply recordedCons (validated1 5399 (by decide +kernel))
  apply recordedCons (validated2 8111 (by decide +kernel))
  apply recordedCons (validated2 9829 (by decide +kernel))
  apply recordedCons (validated2 45821 (by decide +kernel))
  apply recordedCons (validated4 21755003 (by decide +kernel))
  simp [RecordedPrimes]

private def batch5 : List Certificate := [
  (99999950777, 5, [(2, 3), (11, 1), (19, 1), (137, 1), (211, 1), (2069, 1)]),
  (999999965051, 14, [(2, 1), (5, 2), (23, 1), (41, 1), (59, 1), (61, 1), (71, 1), (83, 1)]),
  (9999999966893, 2, [(2, 2), (13, 1), (211, 1), (563, 1), (911, 1), (1777, 1)]),
  (17106393958961, 3, [(2, 4), (5, 1), (9829, 1), (21755003, 1)]),
  (99999999952067, 2, [(2, 1), (19, 1), (73, 2), (311, 1), (317, 1), (5009, 1)]),
  (999999999995453, 2, [(2, 2), (73, 1), (263, 1), (1493, 1), (2297, 1), (3797, 1)]),
  (9999999999981689, 7, [(2, 3), (23, 1), (61, 1), (89, 1), (197, 1), (1109, 1), (45821, 1)]),
  (99999999999983021, 3, [(2, 2), (5, 1), (7, 1), (29, 1), (337, 1), (1669, 1), (5399, 1), (8111, 1)])]
private def known5 : List ℕ := extendRecords dependencies5 batch5
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified5 : checkRecords dependencies5 batch5 = true := by decide +kernel
private theorem validated5 : RecordedPrimes known5 :=
  recordsSound dependencies5 batch5 provedDependencies5 verified5

private def dependencies6 : List ℕ := [2, 5, 7, 11, 19, 23, 31, 43, 53, 59, 61, 67, 71, 79, 101, 103, 113, 173, 191, 223, 229, 337, 463, 607, 643, 709, 761, 827, 929, 1373, 1453, 1873, 2239, 2677, 17167, 116279, 119747, 34590463, 37012237, 78931093, 8835920647, 17106393958961]
private theorem provedDependencies6 : RecordedPrimes dependencies6 := by
  unfold dependencies6
  apply recordedCons small_prime_2
  apply recordedCons small_prime_5
  apply recordedCons small_prime_7
  apply recordedCons small_prime_11
  apply recordedCons small_prime_19
  apply recordedCons small_prime_23
  apply recordedCons small_prime_31
  apply recordedCons small_prime_43
  apply recordedCons small_prime_53
  apply recordedCons small_prime_59
  apply recordedCons small_prime_61
  apply recordedCons small_prime_67
  apply recordedCons small_prime_71
  apply recordedCons small_prime_79
  apply recordedCons small_prime_101
  apply recordedCons small_prime_103
  apply recordedCons small_prime_113
  apply recordedCons small_prime_173
  apply recordedCons small_prime_191
  apply recordedCons small_prime_223
  apply recordedCons small_prime_229
  apply recordedCons small_prime_337
  apply recordedCons small_prime_463
  apply recordedCons small_prime_607
  apply recordedCons small_prime_643
  apply recordedCons small_prime_709
  apply recordedCons small_prime_761
  apply recordedCons small_prime_827
  apply recordedCons small_prime_929
  apply recordedCons small_prime_1373
  apply recordedCons small_prime_1453
  apply recordedCons small_prime_1873
  apply recordedCons small_prime_2239
  apply recordedCons (validated1 2677 (by decide +kernel))
  apply recordedCons (validated2 17167 (by decide +kernel))
  apply recordedCons (validated3 116279 (by decide +kernel))
  apply recordedCons (validated3 119747 (by decide +kernel))
  apply recordedCons (validated4 34590463 (by decide +kernel))
  apply recordedCons (validated4 37012237 (by decide +kernel))
  apply recordedCons (validated4 78931093 (by decide +kernel))
  apply recordedCons (validated4 8835920647 (by decide +kernel))
  apply recordedCons (validated5 17106393958961 (by decide +kernel))
  simp [RecordedPrimes]

private def batch6 : List Certificate := [
  (999999999999987059, 2, [(2, 1), (59, 1), (79, 1), (607, 1), (2239, 1), (78931093, 1)]),
  (9999999999999955061, 2, [(2, 2), (5, 1), (23, 1), (53, 1), (61, 1), (761, 1), (8835920647, 1)]),
  (99999999999999957227, 2, [(2, 1), (19, 1), (31, 1), (61, 1), (113, 1), (229, 1), (1453, 1), (37012237, 1)]),
  (999999999999999987341, 3, [(2, 2), (5, 1), (11, 1), (67, 1), (103, 1), (337, 1), (643, 1), (827, 1), (1373, 1), (2677, 1)]),
  (9999999999999999953441, 15, [(2, 5), (5, 1), (101, 1), (173, 1), (929, 1), (1873, 1), (17167, 1), (119747, 1)]),
  (99999999999999999978401, 29, [(2, 5), (5, 2), (7, 1), (43, 1), (223, 1), (463, 1), (116279, 1), (34590463, 1)]),
  (999999999999999999997121, 3, [(2, 6), (5, 1), (19, 1), (71, 1), (191, 1), (709, 1), (17106393958961, 1)])]
private def known6 : List ℕ := extendRecords dependencies6 batch6
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
private theorem verified6 : checkRecords dependencies6 batch6 = true := by decide +kernel
private theorem validated6 : RecordedPrimes known6 :=
  recordsSound dependencies6 batch6 provedDependencies6 verified6

set_option maxRecDepth 8192 in
private theorem witness4 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 10^4 :=
  ⟨4919, 5081, by norm_num, validated1 5081 (by decide +kernel), by decide⟩

set_option maxRecDepth 8192 in
private theorem witness5 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 10^5 :=
  ⟨49877, 50123, by norm_num, validated2 50123 (by decide +kernel), by decide⟩

set_option maxRecDepth 8192 in
private theorem witness6 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 10^6 :=
  ⟨49823, 950177, by norm_num, validated3 950177 (by decide +kernel), by decide⟩

set_option maxRecDepth 8192 in
private theorem witness7 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 10^7 :=
  ⟨49919, 9950081, by norm_num, validated3 9950081 (by decide +kernel), by decide⟩

set_option maxRecDepth 8192 in
private theorem witness8 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 10^8 :=
  ⟨49169, 99950831, by norm_num, validated4 99950831 (by decide +kernel), by decide⟩

set_option maxRecDepth 8192 in
private theorem witness9 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 10^9 :=
  ⟨44543, 999955457, by norm_num, validated4 999955457 (by decide +kernel), by decide⟩

set_option maxRecDepth 8192 in
private theorem witness10 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 10^10 :=
  ⟨38747, 9999961253, by norm_num, validated4 9999961253 (by decide +kernel), by decide⟩

set_option maxRecDepth 8192 in
private theorem witness11 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 10^11 :=
  ⟨49223, 99999950777, by norm_num, validated5 99999950777 (by decide +kernel), by decide⟩

set_option maxRecDepth 8192 in
private theorem witness12 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 10^12 :=
  ⟨34949, 999999965051, by norm_num, validated5 999999965051 (by decide +kernel), by decide⟩

set_option maxRecDepth 8192 in
private theorem witness13 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 10^13 :=
  ⟨33107, 9999999966893, by norm_num, validated5 9999999966893 (by decide +kernel), by decide⟩

set_option maxRecDepth 8192 in
private theorem witness14 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 10^14 :=
  ⟨47933, 99999999952067, by norm_num, validated5 99999999952067 (by decide +kernel), by decide⟩

set_option maxRecDepth 8192 in
private theorem witness15 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 10^15 :=
  ⟨4547, 999999999995453, by norm_num, validated5 999999999995453 (by decide +kernel), by decide⟩

set_option maxRecDepth 8192 in
private theorem witness16 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 10^16 :=
  ⟨18311, 9999999999981689, by norm_num, validated5 9999999999981689 (by decide +kernel), by decide⟩

set_option maxRecDepth 8192 in
private theorem witness17 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 10^17 :=
  ⟨16979, 99999999999983021, by norm_num, validated5 99999999999983021 (by decide +kernel), by decide⟩

set_option maxRecDepth 8192 in
private theorem witness18 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 10^18 :=
  ⟨12941, 999999999999987059, by norm_num, validated6 999999999999987059 (by decide +kernel), by decide⟩

set_option maxRecDepth 8192 in
private theorem witness19 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 10^19 :=
  ⟨44939, 9999999999999955061, by norm_num, validated6 9999999999999955061 (by decide +kernel), by decide⟩

set_option maxRecDepth 8192 in
private theorem witness20 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 10^20 :=
  ⟨42773, 99999999999999957227, by norm_num, validated6 99999999999999957227 (by decide +kernel), by decide⟩

set_option maxRecDepth 8192 in
private theorem witness21 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 10^21 :=
  ⟨12659, 999999999999999987341, by norm_num, validated6 999999999999999987341 (by decide +kernel), by decide⟩

set_option maxRecDepth 8192 in
private theorem witness22 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 10^22 :=
  ⟨46559, 9999999999999999953441, by norm_num, validated6 9999999999999999953441 (by decide +kernel), by decide⟩

set_option maxRecDepth 8192 in
private theorem witness23 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 10^23 :=
  ⟨21599, 99999999999999999978401, by norm_num, validated6 99999999999999999978401 (by decide +kernel), by decide⟩

set_option maxRecDepth 8192 in
private theorem witness24 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 10^24 :=
  ⟨2879, 999999999999999999997121, by norm_num, validated6 999999999999999999997121 (by decide +kernel), by decide⟩

/-- The powers of ten in the stated interval each have a Goldbach decomposition. -/
theorem goldbach_4_to_24 : ∀ n : ℕ, 4 ≤ n → n ≤ 24 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 10^n := by
  intro n hn hupper
  interval_cases n
  · exact witness4
  · exact witness5
  · exact witness6
  · exact witness7
  · exact witness8
  · exact witness9
  · exact witness10
  · exact witness11
  · exact witness12
  · exact witness13
  · exact witness14
  · exact witness15
  · exact witness16
  · exact witness17
  · exact witness18
  · exact witness19
  · exact witness20
  · exact witness21
  · exact witness22
  · exact witness23
  · exact witness24

end A090291

theorem OMA.solution : OMA.R_oeis_a090291_R1_H2_R1.H1 :=
  ⟨OMA.A090291.least_exp_iff_pair, A090291.goldbach_4_to_24⟩
