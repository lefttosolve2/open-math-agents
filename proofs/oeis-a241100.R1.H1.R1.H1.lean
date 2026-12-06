import OMAReductions.R_oeis_a241100_R1_H1_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.IntervalCases

namespace A241100Finite

open OMA.S_oeis_a241100

private theorem heavy_of_small {k q : ℕ} (hq : IsCandidate (k + 2) q)
    (hsmall : q < 12 * 10 ^ k) : k + 1 ≤ (Nat.digits 10 q).count 1 := by
  obtain ⟨hprime, hlen, d, hcount⟩ := hq
  by_cases hd : d = 1
  · subst d
    simpa using hcount
  let B : ℕ := 10 ^ k
  let r := q % B
  let m := q / B
  have hB : 0 < B := Nat.pow_pos (by decide)
  have hmin : 10 ^ (k + 1) ≤ q :=
    (Nat.lt_digits_length_iff (by decide : 1 < 10) q).mp (by rw [hlen]; omega)
  have hmlo : 10 ≤ m := (Nat.le_div_iff_mul_le hB).2 (by simpa [B, pow_succ, Nat.mul_comm] using hmin)
  have hmhi : m < 12 := (Nat.div_lt_iff_lt_mul hB).2 (by simpa [B, Nat.mul_comm] using hsmall)
  have hr : r < B := Nat.mod_lt q hB
  have hrLen : (Nat.digits 10 r).length ≤ k :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) r).2 hr
  let l := Nat.digitsAppend 10 k r
  have hl : l.length = k := Nat.length_digitsAppend (by decide : 1 < 10) k hr
  have hsplit : l ++ Nat.digits 10 m = Nat.digits 10 q := by
    unfold l Nat.digitsAppend
    rw [Nat.digits_append_zeroes_append_digits (by decide : 1 < 10) (by omega : 0 < m)]
    rw [show (Nat.digits 10 r).length + (k - (Nat.digits 10 r).length) = k by omega]
    change Nat.digits 10 (r + B * m) = Nat.digits 10 q
    rw [show r + B * m = q from Nat.mod_add_div q B]
  have hc : l.count d ≤ l.length := List.count_le_length
  rcases (show m = 10 ∨ m = 11 by omega) with h10 | h11
  · have hsplit10 : l ++ [0, 1] = Nat.digits 10 q := by
      simpa only [h10, show Nat.digits 10 10 = [0, 1] by decide] using hsplit
    rw [← hsplit10, List.count_append] at hcount
    have hd0 : d = 0 := by
      by_contra hz
      have hzero : ([0, 1] : List ℕ).count d = 0 := by
        simp [Ne.symm hd, Ne.symm hz]
      rw [hzero] at hcount
      omega
    subst d
    rw [show ([0, 1] : List ℕ).count 0 = 1 by decide] at hcount
    have heq : l.count 0 = l.length := by omega
    have hzeros : l = List.replicate k 0 := by
      rw [← hl]
      exact List.eq_replicate_of_mem fun a ha => (List.count_eq_length.mp heq a ha).symm
    have hqmul : q = B * 10 := by
      calc
        q = Nat.ofDigits 10 (Nat.digits 10 q) := (Nat.ofDigits_digits _ _).symm
        _ = Nat.ofDigits 10 (List.replicate k 0 ++ [0, 1]) := by rw [← hsplit10, hzeros]
        _ = B * 10 := by
          simp only [Nat.ofDigits_append, Nat.ofDigits_replicate_zero, zero_add,
            List.length_replicate, show Nat.ofDigits 10 [0, 1] = 10 by decide, B]
    have hdvd : 2 ∣ q := ⟨5 * B, by omega⟩
    have hlt : 2 < q := by omega
    exact False.elim ((Nat.not_prime_of_dvd_of_lt hdvd (by decide) hlt) hprime)
  · have hsplit11 : l ++ [1, 1] = Nat.digits 10 q := by
      simpa only [h11, show Nat.digits 10 11 = [1, 1] by decide] using hsplit
    rw [← hsplit11, List.count_append] at hcount
    have hzero : ([1, 1] : List ℕ).count d = 0 := by
      simp [Ne.symm hd]
    rw [hzero] at hcount
    omega

private theorem least_of_witness {n w : ℕ} (hn : 1 ≤ n) (hw : IsCandidate n w)
    (hsmall : w < 12 * 10 ^ (n - 2)) :
    ∃ p : ℕ, IsLeast {q : ℕ | IsCandidate n q} p ∧ n - 1 ≤ (Nat.digits 10 p).count 1 := by
  classical
  let existsCandidate : ∃ q, IsCandidate n q := ⟨w, hw⟩
  let p := Nat.find existsCandidate
  have hp : IsCandidate n p := Nat.find_spec existsCandidate
  refine ⟨p, ⟨hp, fun q hq => Nat.find_min' existsCandidate hq⟩, ?_⟩
  by_cases hn1 : n = 1
  · subst n
    simp
  have hpw : p ≤ w := Nat.find_min' existsCandidate hw
  have hnp : n - 2 + 2 = n := by omega
  have hcp : IsCandidate (n - 2 + 2) p := by simpa only [hnp] using hp
  have hcnt := heavy_of_small hcp (hpw.trans_lt hsmall)
  omega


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

private theorem prime_2 : Nat.Prime 2 := by decide +kernel

private theorem prime_11 : Nat.Prime 11 := by decide +kernel

private theorem prime_5 : Nat.Prime 5 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_101 : Nat.Prime 101 := by
  refine primeFromFactors 101 2 [(2, 2), (5, 2)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 101 (101 - 1) 100 1 (by decide +kernel)
      (certifyPower 2 100 101 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 2 101
        ((101 - 1) / ((2, 2) : ℕ × ℕ).1) 50 100 (by decide +kernel)
        (certifyPower 2 50 101 100 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 101
        ((101 - 1) / ((5, 2) : ℕ × ℕ).1) 20 95 (by decide +kernel)
        (certifyPower 2 20 101 95 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_5

private theorem prime_3 : Nat.Prime 3 := by decide +kernel

private theorem prime_31 : Nat.Prime 31 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_1117 : Nat.Prime 1117 := by
  refine primeFromFactors 1117 2 [(2, 2), (3, 2), (31, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 1117 (1117 - 1) 1116 1 (by decide +kernel)
      (certifyPower 2 1116 1117 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 1117
        ((1117 - 1) / ((2, 2) : ℕ × ℕ).1) 558 1116 (by decide +kernel)
        (certifyPower 2 558 1117 1116 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 1117
        ((1117 - 1) / ((3, 2) : ℕ × ℕ).1) 372 996 (by decide +kernel)
        (certifyPower 2 372 1117 996 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 1117
        ((1117 - 1) / ((31, 1) : ℕ × ℕ).1) 36 331 (by decide +kernel)
        (certifyPower 2 36 1117 331 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_31

private theorem prime_7 : Nat.Prime 7 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_337 : Nat.Prime 337 := by
  refine primeFromFactors 337 10 [(2, 4), (3, 1), (7, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 10 337 (337 - 1) 336 1 (by decide +kernel)
      (certifyPower 10 336 337 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 10 337
        ((337 - 1) / ((2, 4) : ℕ × ℕ).1) 168 336 (by decide +kernel)
        (certifyPower 10 168 337 336 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 10 337
        ((337 - 1) / ((3, 1) : ℕ × ℕ).1) 112 128 (by decide +kernel)
        (certifyPower 10 112 337 128 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 10 337
        ((337 - 1) / ((7, 1) : ℕ × ℕ).1) 48 175 (by decide +kernel)
        (certifyPower 10 48 337 175 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_10111 : Nat.Prime 10111 := by
  refine primeFromFactors 10111 12 [(2, 1), (3, 1), (5, 1), (337, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 12 10111 (10111 - 1) 10110 1 (by decide +kernel)
      (certifyPower 12 10110 10111 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 12 10111
        ((10111 - 1) / ((2, 1) : ℕ × ℕ).1) 5055 10110 (by decide +kernel)
        (certifyPower 12 5055 10111 10110 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 12 10111
        ((10111 - 1) / ((3, 1) : ℕ × ℕ).1) 3370 4281 (by decide +kernel)
        (certifyPower 12 3370 10111 4281 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 12 10111
        ((10111 - 1) / ((5, 1) : ℕ × ℕ).1) 2022 4675 (by decide +kernel)
        (certifyPower 12 2022 10111 4675 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 12 10111
        ((10111 - 1) / ((337, 1) : ℕ × ℕ).1) 30 763 (by decide +kernel)
        (certifyPower 12 30 10111 763 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_337

set_option maxRecDepth 10000 in
private theorem prime_101111 : Nat.Prime 101111 := by
  refine primeFromFactors 101111 17 [(2, 1), (5, 1), (10111, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 17 101111 (101111 - 1) 101110 1 (by decide +kernel)
      (certifyPower 17 101110 101111 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 17 101111
        ((101111 - 1) / ((2, 1) : ℕ × ℕ).1) 50555 101110 (by decide +kernel)
        (certifyPower 17 50555 101111 101110 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 17 101111
        ((101111 - 1) / ((5, 1) : ℕ × ℕ).1) 20222 87780 (by decide +kernel)
        (certifyPower 17 20222 101111 87780 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 17 101111
        ((101111 - 1) / ((10111, 1) : ℕ × ℕ).1) 10 12496 (by decide +kernel)
        (certifyPower 17 10 101111 12496 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_10111

private theorem prime_71 : Nat.Prime 71 := by decide +kernel

private theorem prime_13 : Nat.Prime 13 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_313 : Nat.Prime 313 := by
  refine primeFromFactors 313 10 [(2, 3), (3, 1), (13, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 10 313 (313 - 1) 312 1 (by decide +kernel)
      (certifyPower 10 312 313 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 10 313
        ((313 - 1) / ((2, 3) : ℕ × ℕ).1) 156 312 (by decide +kernel)
        (certifyPower 10 156 313 312 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 10 313
        ((313 - 1) / ((3, 1) : ℕ × ℕ).1) 104 214 (by decide +kernel)
        (certifyPower 10 104 313 214 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 10 313
        ((313 - 1) / ((13, 1) : ℕ × ℕ).1) 24 103 (by decide +kernel)
        (certifyPower 10 24 313 103 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_1111151 : Nat.Prime 1111151 := by
  refine primeFromFactors 1111151 13 [(2, 1), (5, 2), (71, 1), (313, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 13 1111151 (1111151 - 1) 1111150 1 (by decide +kernel)
      (certifyPower 13 1111150 1111151 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 13 1111151
        ((1111151 - 1) / ((2, 1) : ℕ × ℕ).1) 555575 1111150 (by decide +kernel)
        (certifyPower 13 555575 1111151 1111150 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 13 1111151
        ((1111151 - 1) / ((5, 2) : ℕ × ℕ).1) 222230 994473 (by decide +kernel)
        (certifyPower 13 222230 1111151 994473 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 13 1111151
        ((1111151 - 1) / ((71, 1) : ℕ × ℕ).1) 15650 162262 (by decide +kernel)
        (certifyPower 13 15650 1111151 162262 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 13 1111151
        ((1111151 - 1) / ((313, 1) : ℕ × ℕ).1) 3550 223412 (by decide +kernel)
        (certifyPower 13 3550 1111151 223412 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_71
    · exact prime_313

set_option maxRecDepth 10000 in
private theorem prime_131 : Nat.Prime 131 := by
  refine primeFromFactors 131 2 [(2, 1), (5, 1), (13, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 131 (131 - 1) 130 1 (by decide +kernel)
      (certifyPower 2 130 131 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 131
        ((131 - 1) / ((2, 1) : ℕ × ℕ).1) 65 130 (by decide +kernel)
        (certifyPower 2 65 131 130 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 131
        ((131 - 1) / ((5, 1) : ℕ × ℕ).1) 26 53 (by decide +kernel)
        (certifyPower 2 26 131 53 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 131
        ((131 - 1) / ((13, 1) : ℕ × ℕ).1) 10 107 (by decide +kernel)
        (certifyPower 2 10 131 107 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_257 : Nat.Prime 257 := by
  refine primeFromFactors 257 3 [(2, 8)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 257 (257 - 1) 256 1 (by decide +kernel)
      (certifyPower 3 256 257 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    · exact remainderNotOneAtExponent 3 257
        ((257 - 1) / ((2, 8) : ℕ × ℕ).1) 128 256 (by decide +kernel)
        (certifyPower 3 128 257 256 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    · exact prime_2

set_option maxRecDepth 10000 in
private theorem prime_11110111 : Nat.Prime 11110111 := by
  refine primeFromFactors 11110111 3 [(2, 1), (3, 1), (5, 1), (11, 1), (131, 1), (257, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 11110111 (11110111 - 1) 11110110 1 (by decide +kernel)
      (certifyPower 3 11110110 11110111 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 11110111
        ((11110111 - 1) / ((2, 1) : ℕ × ℕ).1) 5555055 11110110 (by decide +kernel)
        (certifyPower 3 5555055 11110111 11110110 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 11110111
        ((11110111 - 1) / ((3, 1) : ℕ × ℕ).1) 3703370 10654463 (by decide +kernel)
        (certifyPower 3 3703370 11110111 10654463 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 11110111
        ((11110111 - 1) / ((5, 1) : ℕ × ℕ).1) 2222022 9980771 (by decide +kernel)
        (certifyPower 3 2222022 11110111 9980771 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 11110111
        ((11110111 - 1) / ((11, 1) : ℕ × ℕ).1) 1010010 431680 (by decide +kernel)
        (certifyPower 3 1010010 11110111 431680 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 11110111
        ((11110111 - 1) / ((131, 1) : ℕ × ℕ).1) 84810 10229807 (by decide +kernel)
        (certifyPower 3 84810 11110111 10229807 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 11110111
        ((11110111 - 1) / ((257, 1) : ℕ × ℕ).1) 43230 5205830 (by decide +kernel)
        (certifyPower 3 43230 11110111 5205830 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_131
    · exact prime_257

private theorem prime_29 : Nat.Prime 29 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_151 : Nat.Prime 151 := by
  refine primeFromFactors 151 6 [(2, 1), (3, 1), (5, 2)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 6 151 (151 - 1) 150 1 (by decide +kernel)
      (certifyPower 6 150 151 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 6 151
        ((151 - 1) / ((2, 1) : ℕ × ℕ).1) 75 150 (by decide +kernel)
        (certifyPower 6 75 151 150 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 151
        ((151 - 1) / ((3, 1) : ℕ × ℕ).1) 50 32 (by decide +kernel)
        (certifyPower 6 50 151 32 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 151
        ((151 - 1) / ((5, 2) : ℕ × ℕ).1) 30 59 (by decide +kernel)
        (certifyPower 6 30 151 59 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_577 : Nat.Prime 577 := by
  refine primeFromFactors 577 5 [(2, 6), (3, 2)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 577 (577 - 1) 576 1 (by decide +kernel)
      (certifyPower 5 576 577 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 5 577
        ((577 - 1) / ((2, 6) : ℕ × ℕ).1) 288 576 (by decide +kernel)
        (certifyPower 5 288 577 576 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 577
        ((577 - 1) / ((3, 2) : ℕ × ℕ).1) 192 363 (by decide +kernel)
        (certifyPower 5 192 577 363 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_3

set_option maxRecDepth 10000 in
private theorem prime_2309 : Nat.Prime 2309 := by
  refine primeFromFactors 2309 2 [(2, 2), (577, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 2309 (2309 - 1) 2308 1 (by decide +kernel)
      (certifyPower 2 2308 2309 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 2 2309
        ((2309 - 1) / ((2, 2) : ℕ × ℕ).1) 1154 2308 (by decide +kernel)
        (certifyPower 2 1154 2309 2308 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 2309
        ((2309 - 1) / ((577, 1) : ℕ × ℕ).1) 4 16 (by decide +kernel)
        (certifyPower 2 4 2309 16 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_577

set_option maxRecDepth 10000 in
private theorem prime_101111111 : Nat.Prime 101111111 := by
  refine primeFromFactors 101111111 17 [(2, 1), (5, 1), (29, 1), (151, 1), (2309, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 17 101111111 (101111111 - 1) 101111110 1 (by decide +kernel)
      (certifyPower 17 101111110 101111111 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 17 101111111
        ((101111111 - 1) / ((2, 1) : ℕ × ℕ).1) 50555555 101111110 (by decide +kernel)
        (certifyPower 17 50555555 101111111 101111110 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 17 101111111
        ((101111111 - 1) / ((5, 1) : ℕ × ℕ).1) 20222222 29757934 (by decide +kernel)
        (certifyPower 17 20222222 101111111 29757934 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 17 101111111
        ((101111111 - 1) / ((29, 1) : ℕ × ℕ).1) 3486590 30788061 (by decide +kernel)
        (certifyPower 17 3486590 101111111 30788061 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 17 101111111
        ((101111111 - 1) / ((151, 1) : ℕ × ℕ).1) 669610 31665031 (by decide +kernel)
        (certifyPower 17 669610 101111111 31665031 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 17 101111111
        ((101111111 - 1) / ((2309, 1) : ℕ × ℕ).1) 43790 11473063 (by decide +kernel)
        (certifyPower 17 43790 101111111 11473063 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_29
    · exact prime_151
    · exact prime_2309

set_option maxRecDepth 10000 in
private theorem prime_109 : Nat.Prime 109 := by
  refine primeFromFactors 109 6 [(2, 2), (3, 3)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 6 109 (109 - 1) 108 1 (by decide +kernel)
      (certifyPower 6 108 109 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 6 109
        ((109 - 1) / ((2, 2) : ℕ × ℕ).1) 54 108 (by decide +kernel)
        (certifyPower 6 54 109 108 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 109
        ((109 - 1) / ((3, 3) : ℕ × ℕ).1) 36 63 (by decide +kernel)
        (certifyPower 6 36 109 63 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_3

private theorem prime_83 : Nat.Prime 83 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_167 : Nat.Prime 167 := by
  refine primeFromFactors 167 5 [(2, 1), (83, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 167 (167 - 1) 166 1 (by decide +kernel)
      (certifyPower 5 166 167 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 5 167
        ((167 - 1) / ((2, 1) : ℕ × ℕ).1) 83 166 (by decide +kernel)
        (certifyPower 5 83 167 166 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 167
        ((167 - 1) / ((83, 1) : ℕ × ℕ).1) 2 25 (by decide +kernel)
        (certifyPower 5 2 167 25 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_83

set_option maxRecDepth 10000 in
private theorem prime_1111111121 : Nat.Prime 1111111121 := by
  refine primeFromFactors 1111111121 11 [(2, 4), (5, 1), (7, 1), (109, 2), (167, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 11 1111111121 (1111111121 - 1) 1111111120 1 (by decide +kernel)
      (certifyPower 11 1111111120 1111111121 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 11 1111111121
        ((1111111121 - 1) / ((2, 4) : ℕ × ℕ).1) 555555560 1111111120 (by decide +kernel)
        (certifyPower 11 555555560 1111111121 1111111120 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 1111111121
        ((1111111121 - 1) / ((5, 1) : ℕ × ℕ).1) 222222224 1099579132 (by decide +kernel)
        (certifyPower 11 222222224 1111111121 1099579132 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 1111111121
        ((1111111121 - 1) / ((7, 1) : ℕ × ℕ).1) 158730160 785177889 (by decide +kernel)
        (certifyPower 11 158730160 1111111121 785177889 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 1111111121
        ((1111111121 - 1) / ((109, 2) : ℕ × ℕ).1) 10193680 763323523 (by decide +kernel)
        (certifyPower 11 10193680 1111111121 763323523 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 1111111121
        ((1111111121 - 1) / ((167, 1) : ℕ × ℕ).1) 6653360 431637869 (by decide +kernel)
        (certifyPower 11 6653360 1111111121 431637869 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_109
    · exact prime_167

set_option maxRecDepth 10000 in
private theorem prime_751 : Nat.Prime 751 := by
  refine primeFromFactors 751 3 [(2, 1), (3, 1), (5, 3)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 751 (751 - 1) 750 1 (by decide +kernel)
      (certifyPower 3 750 751 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 751
        ((751 - 1) / ((2, 1) : ℕ × ℕ).1) 375 750 (by decide +kernel)
        (certifyPower 3 375 751 750 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 751
        ((751 - 1) / ((3, 1) : ℕ × ℕ).1) 250 678 (by decide +kernel)
        (certifyPower 3 250 751 678 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 751
        ((751 - 1) / ((5, 3) : ℕ × ℕ).1) 150 80 (by decide +kernel)
        (certifyPower 3 150 751 80 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5

private theorem prime_23 : Nat.Prime 23 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_4003 : Nat.Prime 4003 := by
  refine primeFromFactors 4003 2 [(2, 1), (3, 1), (23, 1), (29, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 4003 (4003 - 1) 4002 1 (by decide +kernel)
      (certifyPower 2 4002 4003 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 4003
        ((4003 - 1) / ((2, 1) : ℕ × ℕ).1) 2001 4002 (by decide +kernel)
        (certifyPower 2 2001 4003 4002 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 4003
        ((4003 - 1) / ((3, 1) : ℕ × ℕ).1) 1334 822 (by decide +kernel)
        (certifyPower 2 1334 4003 822 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 4003
        ((4003 - 1) / ((23, 1) : ℕ × ℕ).1) 174 3065 (by decide +kernel)
        (certifyPower 2 174 4003 3065 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 4003
        ((4003 - 1) / ((29, 1) : ℕ × ℕ).1) 138 3779 (by decide +kernel)
        (certifyPower 2 138 4003 3779 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_29

set_option maxRecDepth 10000 in
private theorem prime_462962963 : Nat.Prime 462962963 := by
  refine primeFromFactors 462962963 5 [(2, 1), (7, 1), (11, 1), (751, 1), (4003, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 462962963 (462962963 - 1) 462962962 1 (by decide +kernel)
      (certifyPower 5 462962962 462962963 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 462962963
        ((462962963 - 1) / ((2, 1) : ℕ × ℕ).1) 231481481 462962962 (by decide +kernel)
        (certifyPower 5 231481481 462962963 462962962 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 462962963
        ((462962963 - 1) / ((7, 1) : ℕ × ℕ).1) 66137566 38404463 (by decide +kernel)
        (certifyPower 5 66137566 462962963 38404463 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 462962963
        ((462962963 - 1) / ((11, 1) : ℕ × ℕ).1) 42087542 276933927 (by decide +kernel)
        (certifyPower 5 42087542 462962963 276933927 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 462962963
        ((462962963 - 1) / ((751, 1) : ℕ × ℕ).1) 616462 260075219 (by decide +kernel)
        (certifyPower 5 616462 462962963 260075219 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 462962963
        ((462962963 - 1) / ((4003, 1) : ℕ × ℕ).1) 115654 418297432 (by decide +kernel)
        (certifyPower 5 115654 462962963 418297432 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_751
    · exact prime_4003

set_option maxRecDepth 10000 in
private theorem prime_11111111113 : Nat.Prime 11111111113 := by
  refine primeFromFactors 11111111113 5 [(2, 3), (3, 1), (462962963, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 11111111113 (11111111113 - 1) 11111111112 1 (by decide +kernel)
      (certifyPower 5 11111111112 11111111113 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 11111111113
        ((11111111113 - 1) / ((2, 3) : ℕ × ℕ).1) 5555555556 11111111112 (by decide +kernel)
        (certifyPower 5 5555555556 11111111113 11111111112 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 11111111113
        ((11111111113 - 1) / ((3, 1) : ℕ × ℕ).1) 3703703704 1618755801 (by decide +kernel)
        (certifyPower 5 3703703704 11111111113 1618755801 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 11111111113
        ((11111111113 - 1) / ((462962963, 1) : ℕ × ℕ).1) 24 320813391 (by decide +kernel)
        (certifyPower 5 24 11111111113 320813391 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_462962963

set_option maxRecDepth 10000 in
private theorem prime_421 : Nat.Prime 421 := by
  refine primeFromFactors 421 2 [(2, 2), (3, 1), (5, 1), (7, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 421 (421 - 1) 420 1 (by decide +kernel)
      (certifyPower 2 420 421 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 421
        ((421 - 1) / ((2, 2) : ℕ × ℕ).1) 210 420 (by decide +kernel)
        (certifyPower 2 210 421 420 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 421
        ((421 - 1) / ((3, 1) : ℕ × ℕ).1) 140 400 (by decide +kernel)
        (certifyPower 2 140 421 400 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 421
        ((421 - 1) / ((5, 1) : ℕ × ℕ).1) 84 279 (by decide +kernel)
        (certifyPower 2 84 421 279 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 421
        ((421 - 1) / ((7, 1) : ℕ × ℕ).1) 60 370 (by decide +kernel)
        (certifyPower 2 60 421 370 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7

private theorem prime_43 : Nat.Prime 43 := by decide +kernel

private theorem prime_79 : Nat.Prime 79 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_237791 : Nat.Prime 237791 := by
  refine primeFromFactors 237791 7 [(2, 1), (5, 1), (7, 1), (43, 1), (79, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 7 237791 (237791 - 1) 237790 1 (by decide +kernel)
      (certifyPower 7 237790 237791 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 7 237791
        ((237791 - 1) / ((2, 1) : ℕ × ℕ).1) 118895 237790 (by decide +kernel)
        (certifyPower 7 118895 237791 237790 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 237791
        ((237791 - 1) / ((5, 1) : ℕ × ℕ).1) 47558 56477 (by decide +kernel)
        (certifyPower 7 47558 237791 56477 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 237791
        ((237791 - 1) / ((7, 1) : ℕ × ℕ).1) 33970 47084 (by decide +kernel)
        (certifyPower 7 33970 237791 47084 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 237791
        ((237791 - 1) / ((43, 1) : ℕ × ℕ).1) 5530 110899 (by decide +kernel)
        (certifyPower 7 5530 237791 110899 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 237791
        ((237791 - 1) / ((79, 1) : ℕ × ℕ).1) 3010 165917 (by decide +kernel)
        (certifyPower 7 3010 237791 165917 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_43
    · exact prime_79

set_option maxRecDepth 10000 in
private theorem prime_101111111111 : Nat.Prime 101111111111 := by
  refine primeFromFactors 101111111111 17 [(2, 1), (5, 1), (101, 1), (421, 1), (237791, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 17 101111111111 (101111111111 - 1) 101111111110 1 (by decide +kernel)
      (certifyPower 17 101111111110 101111111111 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 17 101111111111
        ((101111111111 - 1) / ((2, 1) : ℕ × ℕ).1) 50555555555 101111111110 (by decide +kernel)
        (certifyPower 17 50555555555 101111111111 101111111110 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 17 101111111111
        ((101111111111 - 1) / ((5, 1) : ℕ × ℕ).1) 20222222222 21860185673 (by decide +kernel)
        (certifyPower 17 20222222222 101111111111 21860185673 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 17 101111111111
        ((101111111111 - 1) / ((101, 1) : ℕ × ℕ).1) 1001100110 11198738358 (by decide +kernel)
        (certifyPower 17 1001100110 101111111111 11198738358 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 17 101111111111
        ((101111111111 - 1) / ((421, 1) : ℕ × ℕ).1) 240168910 85396611647 (by decide +kernel)
        (certifyPower 17 240168910 101111111111 85396611647 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 17 101111111111
        ((101111111111 - 1) / ((237791, 1) : ℕ × ℕ).1) 425210 38146952454 (by decide +kernel)
        (certifyPower 17 425210 101111111111 38146952454 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_101
    · exact prime_421
    · exact prime_237791

private theorem prime_61 : Nat.Prime 61 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_1709 : Nat.Prime 1709 := by
  refine primeFromFactors 1709 3 [(2, 2), (7, 1), (61, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 1709 (1709 - 1) 1708 1 (by decide +kernel)
      (certifyPower 3 1708 1709 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 1709
        ((1709 - 1) / ((2, 2) : ℕ × ℕ).1) 854 1708 (by decide +kernel)
        (certifyPower 3 854 1709 1708 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1709
        ((1709 - 1) / ((7, 1) : ℕ × ℕ).1) 244 880 (by decide +kernel)
        (certifyPower 3 244 1709 880 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1709
        ((1709 - 1) / ((61, 1) : ℕ × ℕ).1) 28 753 (by decide +kernel)
        (certifyPower 3 28 1709 753 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_61

set_option maxRecDepth 10000 in
private theorem prime_1879 : Nat.Prime 1879 := by
  refine primeFromFactors 1879 6 [(2, 1), (3, 1), (313, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 6 1879 (1879 - 1) 1878 1 (by decide +kernel)
      (certifyPower 6 1878 1879 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 6 1879
        ((1879 - 1) / ((2, 1) : ℕ × ℕ).1) 939 1878 (by decide +kernel)
        (certifyPower 6 939 1879 1878 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 1879
        ((1879 - 1) / ((3, 1) : ℕ × ℕ).1) 626 1390 (by decide +kernel)
        (certifyPower 6 626 1879 1390 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 1879
        ((1879 - 1) / ((313, 1) : ℕ × ℕ).1) 6 1560 (by decide +kernel)
        (certifyPower 6 6 1879 1560 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_313

set_option maxRecDepth 10000 in
private theorem prime_353 : Nat.Prime 353 := by
  refine primeFromFactors 353 3 [(2, 5), (11, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 353 (353 - 1) 352 1 (by decide +kernel)
      (certifyPower 3 352 353 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 3 353
        ((353 - 1) / ((2, 5) : ℕ × ℕ).1) 176 352 (by decide +kernel)
        (certifyPower 3 176 353 352 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 353
        ((353 - 1) / ((11, 1) : ℕ × ℕ).1) 32 140 (by decide +kernel)
        (certifyPower 3 32 353 140 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_11

set_option maxRecDepth 10000 in
private theorem prime_4943 : Nat.Prime 4943 := by
  refine primeFromFactors 4943 7 [(2, 1), (7, 1), (353, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 7 4943 (4943 - 1) 4942 1 (by decide +kernel)
      (certifyPower 7 4942 4943 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 7 4943
        ((4943 - 1) / ((2, 1) : ℕ × ℕ).1) 2471 4942 (by decide +kernel)
        (certifyPower 7 2471 4943 4942 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 4943
        ((4943 - 1) / ((7, 1) : ℕ × ℕ).1) 706 1682 (by decide +kernel)
        (certifyPower 7 706 4943 1682 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 4943
        ((4943 - 1) / ((353, 1) : ℕ × ℕ).1) 14 4107 (by decide +kernel)
        (certifyPower 7 14 4943 4107 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_353

set_option maxRecDepth 10000 in
private theorem prime_1111111118111 : Nat.Prime 1111111118111 := by
  refine primeFromFactors 1111111118111 7 [(2, 1), (5, 1), (7, 1), (1709, 1), (1879, 1), (4943, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 7 1111111118111 (1111111118111 - 1) 1111111118110 1 (by decide +kernel)
      (certifyPower 7 1111111118110 1111111118111 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 7 1111111118111
        ((1111111118111 - 1) / ((2, 1) : ℕ × ℕ).1) 555555559055 1111111118110 (by decide +kernel)
        (certifyPower 7 555555559055 1111111118111 1111111118110 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 1111111118111
        ((1111111118111 - 1) / ((5, 1) : ℕ × ℕ).1) 222222223622 1025106726293 (by decide +kernel)
        (certifyPower 7 222222223622 1111111118111 1025106726293 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 1111111118111
        ((1111111118111 - 1) / ((7, 1) : ℕ × ℕ).1) 158730159730 921593105280 (by decide +kernel)
        (certifyPower 7 158730159730 1111111118111 921593105280 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 1111111118111
        ((1111111118111 - 1) / ((1709, 1) : ℕ × ℕ).1) 650152790 235555044550 (by decide +kernel)
        (certifyPower 7 650152790 1111111118111 235555044550 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 1111111118111
        ((1111111118111 - 1) / ((1879, 1) : ℕ × ℕ).1) 591331090 690469351315 (by decide +kernel)
        (certifyPower 7 591331090 1111111118111 690469351315 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 1111111118111
        ((1111111118111 - 1) / ((4943, 1) : ℕ × ℕ).1) 224784770 964146769715 (by decide +kernel)
        (certifyPower 7 224784770 1111111118111 964146769715 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_1709
    · exact prime_1879
    · exact prime_4943

set_option maxRecDepth 10000 in
private theorem prime_127 : Nat.Prime 127 := by
  refine primeFromFactors 127 3 [(2, 1), (3, 2), (7, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 127 (127 - 1) 126 1 (by decide +kernel)
      (certifyPower 3 126 127 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 127
        ((127 - 1) / ((2, 1) : ℕ × ℕ).1) 63 126 (by decide +kernel)
        (certifyPower 3 63 127 126 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 127
        ((127 - 1) / ((3, 2) : ℕ × ℕ).1) 42 107 (by decide +kernel)
        (certifyPower 3 42 127 107 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 127
        ((127 - 1) / ((7, 1) : ℕ × ℕ).1) 18 4 (by decide +kernel)
        (certifyPower 3 18 127 4 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_11177 : Nat.Prime 11177 := by
  refine primeFromFactors 11177 3 [(2, 3), (11, 1), (127, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 11177 (11177 - 1) 11176 1 (by decide +kernel)
      (certifyPower 3 11176 11177 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 11177
        ((11177 - 1) / ((2, 3) : ℕ × ℕ).1) 5588 11176 (by decide +kernel)
        (certifyPower 3 5588 11177 11176 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 11177
        ((11177 - 1) / ((11, 1) : ℕ × ℕ).1) 1016 5924 (by decide +kernel)
        (certifyPower 3 1016 11177 5924 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 11177
        ((11177 - 1) / ((127, 1) : ℕ × ℕ).1) 88 6683 (by decide +kernel)
        (certifyPower 3 88 11177 6683 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_127

set_option maxRecDepth 10000 in
private theorem prime_89417 : Nat.Prime 89417 := by
  refine primeFromFactors 89417 3 [(2, 3), (11177, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 89417 (89417 - 1) 89416 1 (by decide +kernel)
      (certifyPower 3 89416 89417 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 3 89417
        ((89417 - 1) / ((2, 3) : ℕ × ℕ).1) 44708 89416 (by decide +kernel)
        (certifyPower 3 44708 89417 89416 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 89417
        ((89417 - 1) / ((11177, 1) : ℕ × ℕ).1) 8 6561 (by decide +kernel)
        (certifyPower 3 8 89417 6561 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_11177

set_option maxRecDepth 10000 in
private theorem prime_181 : Nat.Prime 181 := by
  refine primeFromFactors 181 2 [(2, 2), (3, 2), (5, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 181 (181 - 1) 180 1 (by decide +kernel)
      (certifyPower 2 180 181 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 181
        ((181 - 1) / ((2, 2) : ℕ × ℕ).1) 90 180 (by decide +kernel)
        (certifyPower 2 90 181 180 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 181
        ((181 - 1) / ((3, 2) : ℕ × ℕ).1) 60 48 (by decide +kernel)
        (certifyPower 2 60 181 48 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 181
        ((181 - 1) / ((5, 1) : ℕ × ℕ).1) 36 59 (by decide +kernel)
        (certifyPower 2 36 181 59 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_5431 : Nat.Prime 5431 := by
  refine primeFromFactors 5431 3 [(2, 1), (3, 1), (5, 1), (181, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 5431 (5431 - 1) 5430 1 (by decide +kernel)
      (certifyPower 3 5430 5431 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 5431
        ((5431 - 1) / ((2, 1) : ℕ × ℕ).1) 2715 5430 (by decide +kernel)
        (certifyPower 3 2715 5431 5430 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 5431
        ((5431 - 1) / ((3, 1) : ℕ × ℕ).1) 1810 3897 (by decide +kernel)
        (certifyPower 3 1810 5431 3897 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 5431
        ((5431 - 1) / ((5, 1) : ℕ × ℕ).1) 1086 2419 (by decide +kernel)
        (certifyPower 3 1086 5431 2419 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 5431
        ((5431 - 1) / ((181, 1) : ℕ × ℕ).1) 30 4008 (by decide +kernel)
        (certifyPower 3 30 5431 4008 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_181

set_option maxRecDepth 10000 in
private theorem prime_282413 : Nat.Prime 282413 := by
  refine primeFromFactors 282413 2 [(2, 2), (13, 1), (5431, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 282413 (282413 - 1) 282412 1 (by decide +kernel)
      (certifyPower 2 282412 282413 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 282413
        ((282413 - 1) / ((2, 2) : ℕ × ℕ).1) 141206 282412 (by decide +kernel)
        (certifyPower 2 141206 282413 282412 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 282413
        ((282413 - 1) / ((13, 1) : ℕ × ℕ).1) 21724 85375 (by decide +kernel)
        (certifyPower 2 21724 282413 85375 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 282413
        ((282413 - 1) / ((5431, 1) : ℕ × ℕ).1) 52 274046 (by decide +kernel)
        (certifyPower 2 52 282413 274046 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_5431

set_option maxRecDepth 10000 in
private theorem prime_12426173 : Nat.Prime 12426173 := by
  refine primeFromFactors 12426173 2 [(2, 2), (11, 1), (282413, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 12426173 (12426173 - 1) 12426172 1 (by decide +kernel)
      (certifyPower 2 12426172 12426173 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 12426173
        ((12426173 - 1) / ((2, 2) : ℕ × ℕ).1) 6213086 12426172 (by decide +kernel)
        (certifyPower 2 6213086 12426173 12426172 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 12426173
        ((12426173 - 1) / ((11, 1) : ℕ × ℕ).1) 1129652 8041112 (by decide +kernel)
        (certifyPower 2 1129652 12426173 8041112 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 12426173
        ((12426173 - 1) / ((282413, 1) : ℕ × ℕ).1) 44 5586088 (by decide +kernel)
        (certifyPower 2 44 12426173 5586088 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_282413

set_option maxRecDepth 10000 in
private theorem prime_11111111111411 : Nat.Prime 11111111111411 := by
  refine primeFromFactors 11111111111411 6 [(2, 1), (5, 1), (89417, 1), (12426173, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 6 11111111111411 (11111111111411 - 1) 11111111111410 1 (by decide +kernel)
      (certifyPower 6 11111111111410 11111111111411 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 6 11111111111411
        ((11111111111411 - 1) / ((2, 1) : ℕ × ℕ).1) 5555555555705 11111111111410 (by decide +kernel)
        (certifyPower 6 5555555555705 11111111111411 11111111111410 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 11111111111411
        ((11111111111411 - 1) / ((5, 1) : ℕ × ℕ).1) 2222222222282 8329798187596 (by decide +kernel)
        (certifyPower 6 2222222222282 11111111111411 8329798187596 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 11111111111411
        ((11111111111411 - 1) / ((89417, 1) : ℕ × ℕ).1) 124261730 9932850324907 (by decide +kernel)
        (certifyPower 6 124261730 11111111111411 9932850324907 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 11111111111411
        ((11111111111411 - 1) / ((12426173, 1) : ℕ × ℕ).1) 894170 6443248542094 (by decide +kernel)
        (certifyPower 6 894170 11111111111411 6443248542094 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_89417
    · exact prime_12426173

private theorem prime_73 : Nat.Prime 73 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_293 : Nat.Prime 293 := by
  refine primeFromFactors 293 2 [(2, 2), (73, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 293 (293 - 1) 292 1 (by decide +kernel)
      (certifyPower 2 292 293 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 2 293
        ((293 - 1) / ((2, 2) : ℕ × ℕ).1) 146 292 (by decide +kernel)
        (certifyPower 2 146 293 292 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 293
        ((293 - 1) / ((73, 1) : ℕ × ℕ).1) 4 16 (by decide +kernel)
        (certifyPower 2 4 293 16 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_73

private theorem prime_17 : Nat.Prime 17 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_443 : Nat.Prime 443 := by
  refine primeFromFactors 443 2 [(2, 1), (13, 1), (17, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 443 (443 - 1) 442 1 (by decide +kernel)
      (certifyPower 2 442 443 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 443
        ((443 - 1) / ((2, 1) : ℕ × ℕ).1) 221 442 (by decide +kernel)
        (certifyPower 2 221 443 442 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 443
        ((443 - 1) / ((13, 1) : ℕ × ℕ).1) 34 35 (by decide +kernel)
        (certifyPower 2 34 443 35 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 443
        ((443 - 1) / ((17, 1) : ℕ × ℕ).1) 26 123 (by decide +kernel)
        (certifyPower 2 26 443 123 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_193 : Nat.Prime 193 := by
  refine primeFromFactors 193 5 [(2, 6), (3, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 193 (193 - 1) 192 1 (by decide +kernel)
      (certifyPower 5 192 193 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 5 193
        ((193 - 1) / ((2, 6) : ℕ × ℕ).1) 96 192 (by decide +kernel)
        (certifyPower 5 96 193 192 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 193
        ((193 - 1) / ((3, 1) : ℕ × ℕ).1) 64 84 (by decide +kernel)
        (certifyPower 5 64 193 84 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_3

set_option maxRecDepth 10000 in
private theorem prime_27793 : Nat.Prime 27793 := by
  refine primeFromFactors 27793 5 [(2, 4), (3, 2), (193, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 27793 (27793 - 1) 27792 1 (by decide +kernel)
      (certifyPower 5 27792 27793 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 27793
        ((27793 - 1) / ((2, 4) : ℕ × ℕ).1) 13896 27792 (by decide +kernel)
        (certifyPower 5 13896 27793 27792 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 27793
        ((27793 - 1) / ((3, 2) : ℕ × ℕ).1) 9264 16162 (by decide +kernel)
        (certifyPower 5 9264 27793 16162 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 27793
        ((27793 - 1) / ((193, 1) : ℕ × ℕ).1) 144 27260 (by decide +kernel)
        (certifyPower 5 144 27793 27260 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_193

set_option maxRecDepth 10000 in
private theorem prime_5417411561 : Nat.Prime 5417411561 := by
  refine primeFromFactors 5417411561 3 [(2, 3), (5, 1), (11, 1), (443, 1), (27793, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 5417411561 (5417411561 - 1) 5417411560 1 (by decide +kernel)
      (certifyPower 3 5417411560 5417411561 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 5417411561
        ((5417411561 - 1) / ((2, 3) : ℕ × ℕ).1) 2708705780 5417411560 (by decide +kernel)
        (certifyPower 3 2708705780 5417411561 5417411560 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 5417411561
        ((5417411561 - 1) / ((5, 1) : ℕ × ℕ).1) 1083482312 657458577 (by decide +kernel)
        (certifyPower 3 1083482312 5417411561 657458577 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 5417411561
        ((5417411561 - 1) / ((11, 1) : ℕ × ℕ).1) 492491960 2717824199 (by decide +kernel)
        (certifyPower 3 492491960 5417411561 2717824199 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 5417411561
        ((5417411561 - 1) / ((443, 1) : ℕ × ℕ).1) 12228920 4626299466 (by decide +kernel)
        (certifyPower 3 12228920 5417411561 4626299466 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 5417411561
        ((5417411561 - 1) / ((27793, 1) : ℕ × ℕ).1) 194920 3660382898 (by decide +kernel)
        (certifyPower 3 194920 5417411561 3660382898 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_443
    · exact prime_27793

set_option maxRecDepth 10000 in
private theorem prime_111111111116111 : Nat.Prime 111111111116111 := by
  refine primeFromFactors 111111111116111 7 [(2, 1), (5, 1), (7, 1), (293, 1), (5417411561, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 7 111111111116111 (111111111116111 - 1) 111111111116110 1 (by decide +kernel)
      (certifyPower 7 111111111116110 111111111116111 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 7 111111111116111
        ((111111111116111 - 1) / ((2, 1) : ℕ × ℕ).1) 55555555558055 111111111116110 (by decide +kernel)
        (certifyPower 7 55555555558055 111111111116111 111111111116110 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 111111111116111
        ((111111111116111 - 1) / ((5, 1) : ℕ × ℕ).1) 22222222223222 49887537731884 (by decide +kernel)
        (certifyPower 7 22222222223222 111111111116111 49887537731884 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 111111111116111
        ((111111111116111 - 1) / ((7, 1) : ℕ × ℕ).1) 15873015873730 19159633047649 (by decide +kernel)
        (certifyPower 7 15873015873730 111111111116111 19159633047649 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 111111111116111
        ((111111111116111 - 1) / ((293, 1) : ℕ × ℕ).1) 379218809270 103858402631697 (by decide +kernel)
        (certifyPower 7 379218809270 111111111116111 103858402631697 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 111111111116111
        ((111111111116111 - 1) / ((5417411561, 1) : ℕ × ℕ).1) 20510 33585914603830 (by decide +kernel)
        (certifyPower 7 20510 111111111116111 33585914603830 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_293
    · exact prime_5417411561

set_option maxRecDepth 10000 in
private theorem prime_9013 : Nat.Prime 9013 := by
  refine primeFromFactors 9013 5 [(2, 2), (3, 1), (751, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 9013 (9013 - 1) 9012 1 (by decide +kernel)
      (certifyPower 5 9012 9013 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 9013
        ((9013 - 1) / ((2, 2) : ℕ × ℕ).1) 4506 9012 (by decide +kernel)
        (certifyPower 5 4506 9013 9012 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 9013
        ((9013 - 1) / ((3, 1) : ℕ × ℕ).1) 3004 5687 (by decide +kernel)
        (certifyPower 5 3004 9013 5687 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 9013
        ((9013 - 1) / ((751, 1) : ℕ × ℕ).1) 12 5494 (by decide +kernel)
        (certifyPower 5 12 9013 5494 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_751

set_option maxRecDepth 10000 in
private theorem prime_17029 : Nat.Prime 17029 := by
  refine primeFromFactors 17029 10 [(2, 2), (3, 2), (11, 1), (43, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 10 17029 (17029 - 1) 17028 1 (by decide +kernel)
      (certifyPower 10 17028 17029 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 10 17029
        ((17029 - 1) / ((2, 2) : ℕ × ℕ).1) 8514 17028 (by decide +kernel)
        (certifyPower 10 8514 17029 17028 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 10 17029
        ((17029 - 1) / ((3, 2) : ℕ × ℕ).1) 5676 5519 (by decide +kernel)
        (certifyPower 10 5676 17029 5519 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 10 17029
        ((17029 - 1) / ((11, 1) : ℕ × ℕ).1) 1548 9525 (by decide +kernel)
        (certifyPower 10 1548 17029 9525 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 10 17029
        ((17029 - 1) / ((43, 1) : ℕ × ℕ).1) 396 4742 (by decide +kernel)
        (certifyPower 10 396 17029 4742 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_43

private theorem prime_19 : Nat.Prime 19 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_457 : Nat.Prime 457 := by
  refine primeFromFactors 457 13 [(2, 3), (3, 1), (19, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 13 457 (457 - 1) 456 1 (by decide +kernel)
      (certifyPower 13 456 457 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 13 457
        ((457 - 1) / ((2, 3) : ℕ × ℕ).1) 228 456 (by decide +kernel)
        (certifyPower 13 228 457 456 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 13 457
        ((457 - 1) / ((3, 1) : ℕ × ℕ).1) 152 323 (by decide +kernel)
        (certifyPower 13 152 457 323 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 13 457
        ((457 - 1) / ((19, 1) : ℕ × ℕ).1) 24 347 (by decide +kernel)
        (certifyPower 13 24 457 347 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19

set_option maxRecDepth 10000 in
private theorem prime_16453 : Nat.Prime 16453 := by
  refine primeFromFactors 16453 2 [(2, 2), (3, 2), (457, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 16453 (16453 - 1) 16452 1 (by decide +kernel)
      (certifyPower 2 16452 16453 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 16453
        ((16453 - 1) / ((2, 2) : ℕ × ℕ).1) 8226 16452 (by decide +kernel)
        (certifyPower 2 8226 16453 16452 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 16453
        ((16453 - 1) / ((3, 2) : ℕ × ℕ).1) 5484 1667 (by decide +kernel)
        (certifyPower 2 5484 16453 1667 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 16453
        ((16453 - 1) / ((457, 1) : ℕ × ℕ).1) 36 1294 (by decide +kernel)
        (certifyPower 2 36 16453 1294 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_457

set_option maxRecDepth 10000 in
private theorem prime_361967 : Nat.Prime 361967 := by
  refine primeFromFactors 361967 5 [(2, 1), (11, 1), (16453, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 361967 (361967 - 1) 361966 1 (by decide +kernel)
      (certifyPower 5 361966 361967 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 361967
        ((361967 - 1) / ((2, 1) : ℕ × ℕ).1) 180983 361966 (by decide +kernel)
        (certifyPower 5 180983 361967 361966 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 361967
        ((361967 - 1) / ((11, 1) : ℕ × ℕ).1) 32906 273744 (by decide +kernel)
        (certifyPower 5 32906 361967 273744 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 361967
        ((361967 - 1) / ((16453, 1) : ℕ × ℕ).1) 22 168044 (by decide +kernel)
        (certifyPower 5 22 361967 168044 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_16453

set_option maxRecDepth 10000 in
private theorem prime_1111111111111181 : Nat.Prime 1111111111111181 := by
  refine primeFromFactors 1111111111111181 2 [(2, 2), (5, 1), (9013, 1), (17029, 1), (361967, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 1111111111111181 (1111111111111181 - 1) 1111111111111180 1 (by decide +kernel)
      (certifyPower 2 1111111111111180 1111111111111181 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 1111111111111181
        ((1111111111111181 - 1) / ((2, 2) : ℕ × ℕ).1) 555555555555590 1111111111111180 (by decide +kernel)
        (certifyPower 2 555555555555590 1111111111111181 1111111111111180 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 1111111111111181
        ((1111111111111181 - 1) / ((5, 1) : ℕ × ℕ).1) 222222222222236 282978009141297 (by decide +kernel)
        (certifyPower 2 222222222222236 1111111111111181 282978009141297 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 1111111111111181
        ((1111111111111181 - 1) / ((9013, 1) : ℕ × ℕ).1) 123278720860 679320748105701 (by decide +kernel)
        (certifyPower 2 123278720860 1111111111111181 679320748105701 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 1111111111111181
        ((1111111111111181 - 1) / ((17029, 1) : ℕ × ℕ).1) 65248171420 97753155715058 (by decide +kernel)
        (certifyPower 2 65248171420 1111111111111181 97753155715058 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 1111111111111181
        ((1111111111111181 - 1) / ((361967, 1) : ℕ × ℕ).1) 3069647540 34747789804252 (by decide +kernel)
        (certifyPower 2 3069647540 1111111111111181 34747789804252 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_9013
    · exact prime_17029
    · exact prime_361967

private theorem prime_37 : Nat.Prime 37 := by decide +kernel

private theorem prime_67 : Nat.Prime 67 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_269 : Nat.Prime 269 := by
  refine primeFromFactors 269 2 [(2, 2), (67, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 269 (269 - 1) 268 1 (by decide +kernel)
      (certifyPower 2 268 269 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 2 269
        ((269 - 1) / ((2, 2) : ℕ × ℕ).1) 134 268 (by decide +kernel)
        (certifyPower 2 134 269 268 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 269
        ((269 - 1) / ((67, 1) : ℕ × ℕ).1) 4 16 (by decide +kernel)
        (certifyPower 2 4 269 16 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_67

set_option maxRecDepth 10000 in
private theorem prime_16141 : Nat.Prime 16141 := by
  refine primeFromFactors 16141 6 [(2, 2), (3, 1), (5, 1), (269, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 6 16141 (16141 - 1) 16140 1 (by decide +kernel)
      (certifyPower 6 16140 16141 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 6 16141
        ((16141 - 1) / ((2, 2) : ℕ × ℕ).1) 8070 16140 (by decide +kernel)
        (certifyPower 6 8070 16141 16140 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 16141
        ((16141 - 1) / ((3, 1) : ℕ × ℕ).1) 5380 4003 (by decide +kernel)
        (certifyPower 6 5380 16141 4003 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 16141
        ((16141 - 1) / ((5, 1) : ℕ × ℕ).1) 3228 9461 (by decide +kernel)
        (certifyPower 6 3228 16141 9461 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 16141
        ((16141 - 1) / ((269, 1) : ℕ × ℕ).1) 60 6463 (by decide +kernel)
        (certifyPower 6 60 16141 6463 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_269

set_option maxRecDepth 10000 in
private theorem prime_2441 : Nat.Prime 2441 := by
  refine primeFromFactors 2441 6 [(2, 3), (5, 1), (61, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 6 2441 (2441 - 1) 2440 1 (by decide +kernel)
      (certifyPower 6 2440 2441 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 6 2441
        ((2441 - 1) / ((2, 3) : ℕ × ℕ).1) 1220 2440 (by decide +kernel)
        (certifyPower 6 1220 2441 2440 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 2441
        ((2441 - 1) / ((5, 1) : ℕ × ℕ).1) 488 590 (by decide +kernel)
        (certifyPower 6 488 2441 590 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 2441
        ((2441 - 1) / ((61, 1) : ℕ × ℕ).1) 40 739 (by decide +kernel)
        (certifyPower 6 40 2441 739 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_61

set_option maxRecDepth 10000 in
private theorem prime_12703 : Nat.Prime 12703 := by
  refine primeFromFactors 12703 3 [(2, 1), (3, 1), (29, 1), (73, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 12703 (12703 - 1) 12702 1 (by decide +kernel)
      (certifyPower 3 12702 12703 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 12703
        ((12703 - 1) / ((2, 1) : ℕ × ℕ).1) 6351 12702 (by decide +kernel)
        (certifyPower 3 6351 12703 12702 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 12703
        ((12703 - 1) / ((3, 1) : ℕ × ℕ).1) 4234 5354 (by decide +kernel)
        (certifyPower 3 4234 12703 5354 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 12703
        ((12703 - 1) / ((29, 1) : ℕ × ℕ).1) 438 9752 (by decide +kernel)
        (certifyPower 3 438 12703 9752 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 12703
        ((12703 - 1) / ((73, 1) : ℕ × ℕ).1) 174 4109 (by decide +kernel)
        (certifyPower 3 174 12703 4109 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_73

set_option maxRecDepth 10000 in
private theorem prime_620160461 : Nat.Prime 620160461 := by
  refine primeFromFactors 620160461 2 [(2, 2), (5, 1), (2441, 1), (12703, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 620160461 (620160461 - 1) 620160460 1 (by decide +kernel)
      (certifyPower 2 620160460 620160461 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 620160461
        ((620160461 - 1) / ((2, 2) : ℕ × ℕ).1) 310080230 620160460 (by decide +kernel)
        (certifyPower 2 310080230 620160461 620160460 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 620160461
        ((620160461 - 1) / ((5, 1) : ℕ × ℕ).1) 124032092 124873065 (by decide +kernel)
        (certifyPower 2 124032092 620160461 124873065 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 620160461
        ((620160461 - 1) / ((2441, 1) : ℕ × ℕ).1) 254060 615033632 (by decide +kernel)
        (certifyPower 2 254060 620160461 615033632 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 620160461
        ((620160461 - 1) / ((12703, 1) : ℕ × ℕ).1) 48820 112278358 (by decide +kernel)
        (certifyPower 2 48820 620160461 112278358 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_2441
    · exact prime_12703

set_option maxRecDepth 10000 in
private theorem prime_11111111101111111 : Nat.Prime 11111111101111111 := by
  refine primeFromFactors 11111111101111111 3 [(2, 1), (3, 1), (5, 1), (37, 1), (16141, 1), (620160461, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 11111111101111111 (11111111101111111 - 1) 11111111101111110 1 (by decide +kernel)
      (certifyPower 3 11111111101111110 11111111101111111 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 11111111101111111
        ((11111111101111111 - 1) / ((2, 1) : ℕ × ℕ).1) 5555555550555555 11111111101111110 (by decide +kernel)
        (certifyPower 3 5555555550555555 11111111101111111 11111111101111110 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 11111111101111111
        ((11111111101111111 - 1) / ((3, 1) : ℕ × ℕ).1) 3703703700370370 3172915866753506 (by decide +kernel)
        (certifyPower 3 3703703700370370 11111111101111111 3172915866753506 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 11111111101111111
        ((11111111101111111 - 1) / ((5, 1) : ℕ × ℕ).1) 2222222220222222 2581092166424323 (by decide +kernel)
        (certifyPower 3 2222222220222222 11111111101111111 2581092166424323 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 11111111101111111
        ((11111111101111111 - 1) / ((37, 1) : ℕ × ℕ).1) 300300300030030 1278835034539377 (by decide +kernel)
        (certifyPower 3 300300300030030 11111111101111111 1278835034539377 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 11111111101111111
        ((11111111101111111 - 1) / ((16141, 1) : ℕ × ℕ).1) 688378111710 7109124288297488 (by decide +kernel)
        (certifyPower 3 688378111710 11111111101111111 7109124288297488 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 11111111101111111
        ((11111111101111111 - 1) / ((620160461, 1) : ℕ × ℕ).1) 17916510 438039943163780 (by decide +kernel)
        (certifyPower 3 17916510 11111111101111111 438039943163780 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_37
    · exact prime_16141
    · exact prime_620160461

set_option maxRecDepth 10000 in
private theorem prime_211 : Nat.Prime 211 := by
  refine primeFromFactors 211 2 [(2, 1), (3, 1), (5, 1), (7, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 211 (211 - 1) 210 1 (by decide +kernel)
      (certifyPower 2 210 211 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 211
        ((211 - 1) / ((2, 1) : ℕ × ℕ).1) 105 210 (by decide +kernel)
        (certifyPower 2 105 211 210 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 211
        ((211 - 1) / ((3, 1) : ℕ × ℕ).1) 70 196 (by decide +kernel)
        (certifyPower 2 70 211 196 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 211
        ((211 - 1) / ((5, 1) : ℕ × ℕ).1) 42 107 (by decide +kernel)
        (certifyPower 2 42 211 107 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 211
        ((211 - 1) / ((7, 1) : ℕ × ℕ).1) 30 171 (by decide +kernel)
        (certifyPower 2 30 211 171 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_10973 : Nat.Prime 10973 := by
  refine primeFromFactors 10973 2 [(2, 2), (13, 1), (211, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 10973 (10973 - 1) 10972 1 (by decide +kernel)
      (certifyPower 2 10972 10973 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 10973
        ((10973 - 1) / ((2, 2) : ℕ × ℕ).1) 5486 10972 (by decide +kernel)
        (certifyPower 2 5486 10973 10972 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 10973
        ((10973 - 1) / ((13, 1) : ℕ × ℕ).1) 844 1610 (by decide +kernel)
        (certifyPower 2 844 10973 1610 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 10973
        ((10973 - 1) / ((211, 1) : ℕ × ℕ).1) 52 10871 (by decide +kernel)
        (certifyPower 2 52 10973 10871 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_211

set_option maxRecDepth 10000 in
private theorem prime_167597 : Nat.Prime 167597 := by
  refine primeFromFactors 167597 2 [(2, 2), (11, 1), (13, 1), (293, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 167597 (167597 - 1) 167596 1 (by decide +kernel)
      (certifyPower 2 167596 167597 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 167597
        ((167597 - 1) / ((2, 2) : ℕ × ℕ).1) 83798 167596 (by decide +kernel)
        (certifyPower 2 83798 167597 167596 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 167597
        ((167597 - 1) / ((11, 1) : ℕ × ℕ).1) 15236 144158 (by decide +kernel)
        (certifyPower 2 15236 167597 144158 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 167597
        ((167597 - 1) / ((13, 1) : ℕ × ℕ).1) 12892 102064 (by decide +kernel)
        (certifyPower 2 12892 167597 102064 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 167597
        ((167597 - 1) / ((293, 1) : ℕ × ℕ).1) 572 161487 (by decide +kernel)
        (certifyPower 2 572 167597 161487 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_13
    · exact prime_293

set_option maxRecDepth 10000 in
private theorem prime_57271 : Nat.Prime 57271 := by
  refine primeFromFactors 57271 3 [(2, 1), (3, 1), (5, 1), (23, 1), (83, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 57271 (57271 - 1) 57270 1 (by decide +kernel)
      (certifyPower 3 57270 57271 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 57271
        ((57271 - 1) / ((2, 1) : ℕ × ℕ).1) 28635 57270 (by decide +kernel)
        (certifyPower 3 28635 57271 57270 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 57271
        ((57271 - 1) / ((3, 1) : ℕ × ℕ).1) 19090 8538 (by decide +kernel)
        (certifyPower 3 19090 57271 8538 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 57271
        ((57271 - 1) / ((5, 1) : ℕ × ℕ).1) 11454 31893 (by decide +kernel)
        (certifyPower 3 11454 57271 31893 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 57271
        ((57271 - 1) / ((23, 1) : ℕ × ℕ).1) 2490 49537 (by decide +kernel)
        (certifyPower 3 2490 57271 49537 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 57271
        ((57271 - 1) / ((83, 1) : ℕ × ℕ).1) 690 9297 (by decide +kernel)
        (certifyPower 3 690 57271 9297 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_23
    · exact prime_83

set_option maxRecDepth 10000 in
private theorem prime_343627 : Nat.Prime 343627 := by
  refine primeFromFactors 343627 2 [(2, 1), (3, 1), (57271, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 343627 (343627 - 1) 343626 1 (by decide +kernel)
      (certifyPower 2 343626 343627 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 343627
        ((343627 - 1) / ((2, 1) : ℕ × ℕ).1) 171813 343626 (by decide +kernel)
        (certifyPower 2 171813 343627 343626 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 343627
        ((343627 - 1) / ((3, 1) : ℕ × ℕ).1) 114542 301957 (by decide +kernel)
        (certifyPower 2 114542 343627 301957 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 343627
        ((343627 - 1) / ((57271, 1) : ℕ × ℕ).1) 6 64 (by decide +kernel)
        (certifyPower 2 6 343627 64 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_57271

set_option maxRecDepth 10000 in
private theorem prime_460726834553 : Nat.Prime 460726834553 := by
  refine primeFromFactors 460726834553 3 [(2, 3), (167597, 1), (343627, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 460726834553 (460726834553 - 1) 460726834552 1 (by decide +kernel)
      (certifyPower 3 460726834552 460726834553 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 460726834553
        ((460726834553 - 1) / ((2, 3) : ℕ × ℕ).1) 230363417276 460726834552 (by decide +kernel)
        (certifyPower 3 230363417276 460726834553 460726834552 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 460726834553
        ((460726834553 - 1) / ((167597, 1) : ℕ × ℕ).1) 2749016 262355720914 (by decide +kernel)
        (certifyPower 3 2749016 460726834553 262355720914 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 460726834553
        ((460726834553 - 1) / ((343627, 1) : ℕ × ℕ).1) 1340776 317856543202 (by decide +kernel)
        (certifyPower 3 1340776 460726834553 317856543202 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_167597
    · exact prime_343627

set_option maxRecDepth 10000 in
private theorem prime_921453669107 : Nat.Prime 921453669107 := by
  refine primeFromFactors 921453669107 2 [(2, 1), (460726834553, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 921453669107 (921453669107 - 1) 921453669106 1 (by decide +kernel)
      (certifyPower 2 921453669106 921453669107 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 2 921453669107
        ((921453669107 - 1) / ((2, 1) : ℕ × ℕ).1) 460726834553 921453669106 (by decide +kernel)
        (certifyPower 2 460726834553 921453669107 921453669106 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 921453669107
        ((921453669107 - 1) / ((460726834553, 1) : ℕ × ℕ).1) 2 4 (by decide +kernel)
        (certifyPower 2 2 921453669107 4 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_460726834553

set_option maxRecDepth 10000 in
private theorem prime_101111111111111111 : Nat.Prime 101111111111111111 := by
  refine primeFromFactors 101111111111111111 17 [(2, 1), (5, 1), (10973, 1), (921453669107, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 17 101111111111111111 (101111111111111111 - 1) 101111111111111110 1 (by decide +kernel)
      (certifyPower 17 101111111111111110 101111111111111111 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 17 101111111111111111
        ((101111111111111111 - 1) / ((2, 1) : ℕ × ℕ).1) 50555555555555555 101111111111111110 (by decide +kernel)
        (certifyPower 17 50555555555555555 101111111111111111 101111111111111110 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 17 101111111111111111
        ((101111111111111111 - 1) / ((5, 1) : ℕ × ℕ).1) 20222222222222222 82505996463567982 (by decide +kernel)
        (certifyPower 17 20222222222222222 101111111111111111 82505996463567982 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 17 101111111111111111
        ((101111111111111111 - 1) / ((10973, 1) : ℕ × ℕ).1) 9214536691070 89793556055023604 (by decide +kernel)
        (certifyPower 17 9214536691070 101111111111111111 89793556055023604 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 17 101111111111111111
        ((101111111111111111 - 1) / ((921453669107, 1) : ℕ × ℕ).1) 109730 22261588387499999 (by decide +kernel)
        (certifyPower 17 109730 101111111111111111 22261588387499999 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_10973
    · exact prime_921453669107

set_option maxRecDepth 10000 in
private theorem prime_52579 : Nat.Prime 52579 := by
  refine primeFromFactors 52579 2 [(2, 1), (3, 2), (23, 1), (127, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 52579 (52579 - 1) 52578 1 (by decide +kernel)
      (certifyPower 2 52578 52579 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 52579
        ((52579 - 1) / ((2, 1) : ℕ × ℕ).1) 26289 52578 (by decide +kernel)
        (certifyPower 2 26289 52579 52578 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 52579
        ((52579 - 1) / ((3, 2) : ℕ × ℕ).1) 17526 51579 (by decide +kernel)
        (certifyPower 2 17526 52579 51579 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 52579
        ((52579 - 1) / ((23, 1) : ℕ × ℕ).1) 2286 43132 (by decide +kernel)
        (certifyPower 2 2286 52579 43132 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 52579
        ((52579 - 1) / ((127, 1) : ℕ × ℕ).1) 414 24632 (by decide +kernel)
        (certifyPower 2 414 52579 24632 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_127

set_option maxRecDepth 10000 in
private theorem prime_333667 : Nat.Prime 333667 := by
  refine primeFromFactors 333667 2 [(2, 1), (3, 3), (37, 1), (167, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 333667 (333667 - 1) 333666 1 (by decide +kernel)
      (certifyPower 2 333666 333667 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 333667
        ((333667 - 1) / ((2, 1) : ℕ × ℕ).1) 166833 333666 (by decide +kernel)
        (certifyPower 2 166833 333667 333666 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 333667
        ((333667 - 1) / ((3, 3) : ℕ × ℕ).1) 111222 332666 (by decide +kernel)
        (certifyPower 2 111222 333667 332666 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 333667
        ((333667 - 1) / ((37, 1) : ℕ × ℕ).1) 9018 204267 (by decide +kernel)
        (certifyPower 2 9018 333667 204267 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 333667
        ((333667 - 1) / ((167, 1) : ℕ × ℕ).1) 1998 31315 (by decide +kernel)
        (certifyPower 2 1998 333667 31315 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_37
    · exact prime_167

set_option maxRecDepth 10000 in
private theorem prime_1111111111111111111 : Nat.Prime 1111111111111111111 := by
  refine primeFromFactors 1111111111111111111 3 [(2, 1), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (19, 1), (37, 1), (52579, 1), (333667, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 1111111111111111111 (1111111111111111111 - 1) 1111111111111111110 1 (by decide +kernel)
      (certifyPower 3 1111111111111111110 1111111111111111111 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 1111111111111111111
        ((1111111111111111111 - 1) / ((2, 1) : ℕ × ℕ).1) 555555555555555555 1111111111111111110 (by decide +kernel)
        (certifyPower 3 555555555555555555 1111111111111111111 1111111111111111110 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1111111111111111111
        ((1111111111111111111 - 1) / ((3, 2) : ℕ × ℕ).1) 370370370370370370 933000903779960656 (by decide +kernel)
        (certifyPower 3 370370370370370370 1111111111111111111 933000903779960656 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1111111111111111111
        ((1111111111111111111 - 1) / ((5, 1) : ℕ × ℕ).1) 222222222222222222 97919522321038174 (by decide +kernel)
        (certifyPower 3 222222222222222222 1111111111111111111 97919522321038174 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1111111111111111111
        ((1111111111111111111 - 1) / ((7, 1) : ℕ × ℕ).1) 158730158730158730 742392324159673027 (by decide +kernel)
        (certifyPower 3 158730158730158730 1111111111111111111 742392324159673027 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1111111111111111111
        ((1111111111111111111 - 1) / ((11, 1) : ℕ × ℕ).1) 101010101010101010 920873402557886628 (by decide +kernel)
        (certifyPower 3 101010101010101010 1111111111111111111 920873402557886628 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1111111111111111111
        ((1111111111111111111 - 1) / ((13, 1) : ℕ × ℕ).1) 85470085470085470 114592042672083983 (by decide +kernel)
        (certifyPower 3 85470085470085470 1111111111111111111 114592042672083983 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1111111111111111111
        ((1111111111111111111 - 1) / ((19, 1) : ℕ × ℕ).1) 58479532163742690 100000000000 (by decide +kernel)
        (certifyPower 3 58479532163742690 1111111111111111111 100000000000 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1111111111111111111
        ((1111111111111111111 - 1) / ((37, 1) : ℕ × ℕ).1) 30030030030030030 397724716798816350 (by decide +kernel)
        (certifyPower 3 30030030030030030 1111111111111111111 397724716798816350 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1111111111111111111
        ((1111111111111111111 - 1) / ((52579, 1) : ℕ × ℕ).1) 21132222201090 760105763664485871 (by decide +kernel)
        (certifyPower 3 21132222201090 1111111111111111111 760105763664485871 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1111111111111111111
        ((1111111111111111111 - 1) / ((333667, 1) : ℕ × ℕ).1) 3330000003330 555602369615218524 (by decide +kernel)
        (certifyPower 3 3330000003330 1111111111111111111 555602369615218524 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_19
    · exact prime_37
    · exact prime_52579
    · exact prime_333667

set_option maxRecDepth 10000 in
private theorem prime_149 : Nat.Prime 149 := by
  refine primeFromFactors 149 2 [(2, 2), (37, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 149 (149 - 1) 148 1 (by decide +kernel)
      (certifyPower 2 148 149 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 2 149
        ((149 - 1) / ((2, 2) : ℕ × ℕ).1) 74 148 (by decide +kernel)
        (certifyPower 2 74 149 148 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 149
        ((149 - 1) / ((37, 1) : ℕ × ℕ).1) 4 16 (by decide +kernel)
        (certifyPower 2 4 149 16 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_37

set_option maxRecDepth 10000 in
private theorem prime_11027 : Nat.Prime 11027 := by
  refine primeFromFactors 11027 2 [(2, 1), (37, 1), (149, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 11027 (11027 - 1) 11026 1 (by decide +kernel)
      (certifyPower 2 11026 11027 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 11027
        ((11027 - 1) / ((2, 1) : ℕ × ℕ).1) 5513 11026 (by decide +kernel)
        (certifyPower 2 5513 11027 11026 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 11027
        ((11027 - 1) / ((37, 1) : ℕ × ℕ).1) 298 7822 (by decide +kernel)
        (certifyPower 2 298 11027 7822 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 11027
        ((11027 - 1) / ((149, 1) : ℕ × ℕ).1) 74 6578 (by decide +kernel)
        (certifyPower 2 74 11027 6578 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_37
    · exact prime_149

private theorem prime_41 : Nat.Prime 41 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_500693 : Nat.Prime 500693 := by
  refine primeFromFactors 500693 2 [(2, 2), (41, 1), (43, 1), (71, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 500693 (500693 - 1) 500692 1 (by decide +kernel)
      (certifyPower 2 500692 500693 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 500693
        ((500693 - 1) / ((2, 2) : ℕ × ℕ).1) 250346 500692 (by decide +kernel)
        (certifyPower 2 250346 500693 500692 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 500693
        ((500693 - 1) / ((41, 1) : ℕ × ℕ).1) 12212 50809 (by decide +kernel)
        (certifyPower 2 12212 500693 50809 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 500693
        ((500693 - 1) / ((43, 1) : ℕ × ℕ).1) 11644 45362 (by decide +kernel)
        (certifyPower 2 11644 500693 45362 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 500693
        ((500693 - 1) / ((71, 1) : ℕ × ℕ).1) 7052 358629 (by decide +kernel)
        (certifyPower 2 7052 500693 358629 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_41
    · exact prime_43
    · exact prime_71

private theorem prime_59 : Nat.Prime 59 := by decide +kernel

private theorem prime_97 : Nat.Prime 97 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_1007249 : Nat.Prime 1007249 := by
  refine primeFromFactors 1007249 3 [(2, 4), (11, 1), (59, 1), (97, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 1007249 (1007249 - 1) 1007248 1 (by decide +kernel)
      (certifyPower 3 1007248 1007249 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 1007249
        ((1007249 - 1) / ((2, 4) : ℕ × ℕ).1) 503624 1007248 (by decide +kernel)
        (certifyPower 3 503624 1007249 1007248 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1007249
        ((1007249 - 1) / ((11, 1) : ℕ × ℕ).1) 91568 742674 (by decide +kernel)
        (certifyPower 3 91568 1007249 742674 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1007249
        ((1007249 - 1) / ((59, 1) : ℕ × ℕ).1) 17072 111771 (by decide +kernel)
        (certifyPower 3 17072 1007249 111771 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1007249
        ((1007249 - 1) / ((97, 1) : ℕ × ℕ).1) 10384 42925 (by decide +kernel)
        (certifyPower 3 10384 1007249 42925 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_59
    · exact prime_97

set_option maxRecDepth 10000 in
private theorem prime_2014499 : Nat.Prime 2014499 := by
  refine primeFromFactors 2014499 2 [(2, 1), (1007249, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 2014499 (2014499 - 1) 2014498 1 (by decide +kernel)
      (certifyPower 2 2014498 2014499 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 2 2014499
        ((2014499 - 1) / ((2, 1) : ℕ × ℕ).1) 1007249 2014498 (by decide +kernel)
        (certifyPower 2 1007249 2014499 2014498 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 2014499
        ((2014499 - 1) / ((1007249, 1) : ℕ × ℕ).1) 2 4 (by decide +kernel)
        (certifyPower 2 2 2014499 4 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_1007249

set_option maxRecDepth 10000 in
private theorem prime_11011111111111111111 : Nat.Prime 11011111111111111111 := by
  refine primeFromFactors 11011111111111111111 3 [(2, 1), (3, 2), (5, 1), (11, 1), (11027, 1), (500693, 1), (2014499, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 11011111111111111111 (11011111111111111111 - 1) 11011111111111111110 1 (by decide +kernel)
      (certifyPower 3 11011111111111111110 11011111111111111111 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 11011111111111111111
        ((11011111111111111111 - 1) / ((2, 1) : ℕ × ℕ).1) 5505555555555555555 11011111111111111110 (by decide +kernel)
        (certifyPower 3 5505555555555555555 11011111111111111111 11011111111111111110 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 11011111111111111111
        ((11011111111111111111 - 1) / ((3, 2) : ℕ × ℕ).1) 3670370370370370370 8654761784966251849 (by decide +kernel)
        (certifyPower 3 3670370370370370370 11011111111111111111 8654761784966251849 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 11011111111111111111
        ((11011111111111111111 - 1) / ((5, 1) : ℕ × ℕ).1) 2202222222222222222 3333348811224541142 (by decide +kernel)
        (certifyPower 3 2202222222222222222 11011111111111111111 3333348811224541142 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 11011111111111111111
        ((11011111111111111111 - 1) / ((11, 1) : ℕ × ℕ).1) 1001010101010101010 6337589333093623374 (by decide +kernel)
        (certifyPower 3 1001010101010101010 11011111111111111111 6337589333093623374 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 11011111111111111111
        ((11011111111111111111 - 1) / ((11027, 1) : ℕ × ℕ).1) 998559092328930 3307955359865403350 (by decide +kernel)
        (certifyPower 3 998559092328930 11011111111111111111 3307955359865403350 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 11011111111111111111
        ((11011111111111111111 - 1) / ((500693, 1) : ℕ × ℕ).1) 21991741668270 10275040803671111797 (by decide +kernel)
        (certifyPower 3 21991741668270 11011111111111111111 10275040803671111797 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 11011111111111111111
        ((11011111111111111111 - 1) / ((2014499, 1) : ℕ × ℕ).1) 5465930293890 858459699529606181 (by decide +kernel)
        (certifyPower 3 5465930293890 11011111111111111111 858459699529606181 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_11027
    · exact prime_500693
    · exact prime_2014499

set_option maxRecDepth 10000 in
private theorem prime_8093 : Nat.Prime 8093 := by
  refine primeFromFactors 8093 2 [(2, 2), (7, 1), (17, 2)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 8093 (8093 - 1) 8092 1 (by decide +kernel)
      (certifyPower 2 8092 8093 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 8093
        ((8093 - 1) / ((2, 2) : ℕ × ℕ).1) 4046 8092 (by decide +kernel)
        (certifyPower 2 4046 8093 8092 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 8093
        ((8093 - 1) / ((7, 1) : ℕ × ℕ).1) 1156 6198 (by decide +kernel)
        (certifyPower 2 1156 8093 6198 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 8093
        ((8093 - 1) / ((17, 2) : ℕ × ℕ).1) 476 2474 (by decide +kernel)
        (certifyPower 2 476 8093 2474 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_409 : Nat.Prime 409 := by
  refine primeFromFactors 409 21 [(2, 3), (3, 1), (17, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 21 409 (409 - 1) 408 1 (by decide +kernel)
      (certifyPower 21 408 409 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 21 409
        ((409 - 1) / ((2, 3) : ℕ × ℕ).1) 204 408 (by decide +kernel)
        (certifyPower 21 204 409 408 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 21 409
        ((409 - 1) / ((3, 1) : ℕ × ℕ).1) 136 355 (by decide +kernel)
        (certifyPower 21 136 409 355 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 21 409
        ((409 - 1) / ((17, 1) : ℕ × ℕ).1) 24 5 (by decide +kernel)
        (certifyPower 21 24 409 5 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_8999 : Nat.Prime 8999 := by
  refine primeFromFactors 8999 7 [(2, 1), (11, 1), (409, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 7 8999 (8999 - 1) 8998 1 (by decide +kernel)
      (certifyPower 7 8998 8999 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 7 8999
        ((8999 - 1) / ((2, 1) : ℕ × ℕ).1) 4499 8998 (by decide +kernel)
        (certifyPower 7 4499 8999 8998 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 8999
        ((8999 - 1) / ((11, 1) : ℕ × ℕ).1) 818 2225 (by decide +kernel)
        (certifyPower 7 818 8999 2225 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 8999
        ((8999 - 1) / ((409, 1) : ℕ × ℕ).1) 22 238 (by decide +kernel)
        (certifyPower 7 22 8999 238 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_409

set_option maxRecDepth 10000 in
private theorem prime_169471 : Nat.Prime 169471 := by
  refine primeFromFactors 169471 3 [(2, 1), (3, 2), (5, 1), (7, 1), (269, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 169471 (169471 - 1) 169470 1 (by decide +kernel)
      (certifyPower 3 169470 169471 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 169471
        ((169471 - 1) / ((2, 1) : ℕ × ℕ).1) 84735 169470 (by decide +kernel)
        (certifyPower 3 84735 169471 169470 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 169471
        ((169471 - 1) / ((3, 2) : ℕ × ℕ).1) 56490 114598 (by decide +kernel)
        (certifyPower 3 56490 169471 114598 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 169471
        ((169471 - 1) / ((5, 1) : ℕ × ℕ).1) 33894 107544 (by decide +kernel)
        (certifyPower 3 33894 169471 107544 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 169471
        ((169471 - 1) / ((7, 1) : ℕ × ℕ).1) 24210 10555 (by decide +kernel)
        (certifyPower 3 24210 169471 10555 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 169471
        ((169471 - 1) / ((269, 1) : ℕ × ℕ).1) 630 155984 (by decide +kernel)
        (certifyPower 3 630 169471 155984 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_269

set_option maxRecDepth 10000 in
private theorem prime_1155792221 : Nat.Prime 1155792221 := by
  refine primeFromFactors 1155792221 3 [(2, 2), (5, 1), (11, 1), (31, 1), (169471, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 1155792221 (1155792221 - 1) 1155792220 1 (by decide +kernel)
      (certifyPower 3 1155792220 1155792221 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 1155792221
        ((1155792221 - 1) / ((2, 2) : ℕ × ℕ).1) 577896110 1155792220 (by decide +kernel)
        (certifyPower 3 577896110 1155792221 1155792220 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1155792221
        ((1155792221 - 1) / ((5, 1) : ℕ × ℕ).1) 231158444 702363945 (by decide +kernel)
        (certifyPower 3 231158444 1155792221 702363945 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1155792221
        ((1155792221 - 1) / ((11, 1) : ℕ × ℕ).1) 105072020 353187689 (by decide +kernel)
        (certifyPower 3 105072020 1155792221 353187689 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1155792221
        ((1155792221 - 1) / ((31, 1) : ℕ × ℕ).1) 37283620 514059979 (by decide +kernel)
        (certifyPower 3 37283620 1155792221 514059979 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1155792221
        ((1155792221 - 1) / ((169471, 1) : ℕ × ℕ).1) 6820 802885154 (by decide +kernel)
        (certifyPower 3 6820 1155792221 802885154 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_31
    · exact prime_169471

set_option maxRecDepth 10000 in
private theorem prime_152564573173 : Nat.Prime 152564573173 := by
  refine primeFromFactors 152564573173 2 [(2, 2), (3, 1), (11, 1), (1155792221, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 152564573173 (152564573173 - 1) 152564573172 1 (by decide +kernel)
      (certifyPower 2 152564573172 152564573173 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 152564573173
        ((152564573173 - 1) / ((2, 2) : ℕ × ℕ).1) 76282286586 152564573172 (by decide +kernel)
        (certifyPower 2 76282286586 152564573173 152564573172 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 152564573173
        ((152564573173 - 1) / ((3, 1) : ℕ × ℕ).1) 50854857724 67031816338 (by decide +kernel)
        (certifyPower 2 50854857724 152564573173 67031816338 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 152564573173
        ((152564573173 - 1) / ((11, 1) : ℕ × ℕ).1) 13869506652 140850091841 (by decide +kernel)
        (certifyPower 2 13869506652 152564573173 140850091841 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 152564573173
        ((152564573173 - 1) / ((1155792221, 1) : ℕ × ℕ).1) 132 126484514791 (by decide +kernel)
        (certifyPower 2 132 152564573173 126484514791 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_1155792221

set_option maxRecDepth 10000 in
private theorem prime_111111111111111119111 : Nat.Prime 111111111111111119111 := by
  refine primeFromFactors 111111111111111119111 11 [(2, 1), (5, 1), (8093, 1), (8999, 1), (152564573173, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 11 111111111111111119111 (111111111111111119111 - 1) 111111111111111119110 1 (by decide +kernel)
      (certifyPower 11 111111111111111119110 111111111111111119111 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 11 111111111111111119111
        ((111111111111111119111 - 1) / ((2, 1) : ℕ × ℕ).1) 55555555555555559555 111111111111111119110 (by decide +kernel)
        (certifyPower 11 55555555555555559555 111111111111111119111 111111111111111119110 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 111111111111111119111
        ((111111111111111119111 - 1) / ((5, 1) : ℕ × ℕ).1) 22222222222222223822 35820203657777528073 (by decide +kernel)
        (certifyPower 11 22222222222222223822 111111111111111119111 35820203657777528073 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 111111111111111119111
        ((111111111111111119111 - 1) / ((8093, 1) : ℕ × ℕ).1) 13729285939838270 80427644994155811208 (by decide +kernel)
        (certifyPower 11 13729285939838270 111111111111111119111 80427644994155811208 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 111111111111111119111
        ((111111111111111119111 - 1) / ((8999, 1) : ℕ × ℕ).1) 12347050906890890 15273956992768930515 (by decide +kernel)
        (certifyPower 11 12347050906890890 111111111111111119111 15273956992768930515 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 111111111111111119111
        ((111111111111111119111 - 1) / ((152564573173, 1) : ℕ × ℕ).1) 728289070 52564207004009743633 (by decide +kernel)
        (certifyPower 11 728289070 111111111111111119111 52564207004009743633 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_8093
    · exact prime_8999
    · exact prime_152564573173

set_option maxRecDepth 10000 in
private theorem prime_271 : Nat.Prime 271 := by
  refine primeFromFactors 271 6 [(2, 1), (3, 3), (5, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 6 271 (271 - 1) 270 1 (by decide +kernel)
      (certifyPower 6 270 271 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 6 271
        ((271 - 1) / ((2, 1) : ℕ × ℕ).1) 135 270 (by decide +kernel)
        (certifyPower 6 135 271 270 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 271
        ((271 - 1) / ((3, 3) : ℕ × ℕ).1) 90 242 (by decide +kernel)
        (certifyPower 6 90 271 242 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 271
        ((271 - 1) / ((5, 1) : ℕ × ℕ).1) 54 10 (by decide +kernel)
        (certifyPower 6 54 271 10 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_3541 : Nat.Prime 3541 := by
  refine primeFromFactors 3541 7 [(2, 2), (3, 1), (5, 1), (59, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 7 3541 (3541 - 1) 3540 1 (by decide +kernel)
      (certifyPower 7 3540 3541 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 7 3541
        ((3541 - 1) / ((2, 2) : ℕ × ℕ).1) 1770 3540 (by decide +kernel)
        (certifyPower 7 1770 3541 3540 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 3541
        ((3541 - 1) / ((3, 1) : ℕ × ℕ).1) 1180 59 (by decide +kernel)
        (certifyPower 7 1180 3541 59 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 3541
        ((3541 - 1) / ((5, 1) : ℕ × ℕ).1) 708 2160 (by decide +kernel)
        (certifyPower 7 708 3541 2160 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 3541
        ((3541 - 1) / ((59, 1) : ℕ × ℕ).1) 60 3499 (by decide +kernel)
        (certifyPower 7 60 3541 3499 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_59

set_option maxRecDepth 10000 in
private theorem prime_9091 : Nat.Prime 9091 := by
  refine primeFromFactors 9091 3 [(2, 1), (3, 2), (5, 1), (101, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 9091 (9091 - 1) 9090 1 (by decide +kernel)
      (certifyPower 3 9090 9091 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 9091
        ((9091 - 1) / ((2, 1) : ℕ × ℕ).1) 4545 9090 (by decide +kernel)
        (certifyPower 3 4545 9091 9090 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 9091
        ((9091 - 1) / ((3, 2) : ℕ × ℕ).1) 3030 5702 (by decide +kernel)
        (certifyPower 3 3030 9091 5702 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 9091
        ((9091 - 1) / ((5, 1) : ℕ × ℕ).1) 1818 100 (by decide +kernel)
        (certifyPower 3 1818 9091 100 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 9091
        ((9091 - 1) / ((101, 1) : ℕ × ℕ).1) 90 4329 (by decide +kernel)
        (certifyPower 3 90 9091 4329 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_101

set_option maxRecDepth 10000 in
private theorem prime_233 : Nat.Prime 233 := by
  refine primeFromFactors 233 3 [(2, 3), (29, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 233 (233 - 1) 232 1 (by decide +kernel)
      (certifyPower 3 232 233 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 3 233
        ((233 - 1) / ((2, 3) : ℕ × ℕ).1) 116 232 (by decide +kernel)
        (certifyPower 3 116 233 232 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 233
        ((233 - 1) / ((29, 1) : ℕ × ℕ).1) 8 37 (by decide +kernel)
        (certifyPower 3 8 233 37 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_29

set_option maxRecDepth 10000 in
private theorem prime_27961 : Nat.Prime 27961 := by
  refine primeFromFactors 27961 13 [(2, 3), (3, 1), (5, 1), (233, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 13 27961 (27961 - 1) 27960 1 (by decide +kernel)
      (certifyPower 13 27960 27961 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 13 27961
        ((27961 - 1) / ((2, 3) : ℕ × ℕ).1) 13980 27960 (by decide +kernel)
        (certifyPower 13 13980 27961 27960 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 13 27961
        ((27961 - 1) / ((3, 1) : ℕ × ℕ).1) 9320 11418 (by decide +kernel)
        (certifyPower 13 9320 27961 11418 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 13 27961
        ((27961 - 1) / ((5, 1) : ℕ × ℕ).1) 5592 10000 (by decide +kernel)
        (certifyPower 13 5592 27961 10000 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 13 27961
        ((27961 - 1) / ((233, 1) : ℕ × ℕ).1) 120 3188 (by decide +kernel)
        (certifyPower 13 120 27961 3188 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_233

set_option maxRecDepth 10000 in
private theorem prime_2710027100271002711 : Nat.Prime 2710027100271002711 := by
  refine primeFromFactors 2710027100271002711 11 [(2, 1), (5, 1), (11, 1), (101, 1), (271, 1), (3541, 1), (9091, 1), (27961, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 11 2710027100271002711 (2710027100271002711 - 1) 2710027100271002710 1 (by decide +kernel)
      (certifyPower 11 2710027100271002710 2710027100271002711 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 11 2710027100271002711
        ((2710027100271002711 - 1) / ((2, 1) : ℕ × ℕ).1) 1355013550135501355 2710027100271002710 (by decide +kernel)
        (certifyPower 11 1355013550135501355 2710027100271002711 2710027100271002710 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 2710027100271002711
        ((2710027100271002711 - 1) / ((5, 1) : ℕ × ℕ).1) 542005420054200542 1312991055812285673 (by decide +kernel)
        (certifyPower 11 542005420054200542 2710027100271002711 1312991055812285673 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 2710027100271002711
        ((2710027100271002711 - 1) / ((11, 1) : ℕ × ℕ).1) 246366100024636610 1181907680747493514 (by decide +kernel)
        (certifyPower 11 246366100024636610 2710027100271002711 1181907680747493514 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 2710027100271002711
        ((2710027100271002711 - 1) / ((101, 1) : ℕ × ℕ).1) 26831951487831710 888691411629026315 (by decide +kernel)
        (certifyPower 11 26831951487831710 2710027100271002711 888691411629026315 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 2710027100271002711
        ((2710027100271002711 - 1) / ((271, 1) : ℕ × ℕ).1) 10000100001000010 969528256466771261 (by decide +kernel)
        (certifyPower 11 10000100001000010 2710027100271002711 969528256466771261 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 2710027100271002711
        ((2710027100271002711 - 1) / ((3541, 1) : ℕ × ℕ).1) 765328184205310 1459200730539647948 (by decide +kernel)
        (certifyPower 11 765328184205310 2710027100271002711 1459200730539647948 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 2710027100271002711
        ((2710027100271002711 - 1) / ((9091, 1) : ℕ × ℕ).1) 298100000029810 285256899770877174 (by decide +kernel)
        (certifyPower 11 298100000029810 2710027100271002711 285256899770877174 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 2710027100271002711
        ((2710027100271002711 - 1) / ((27961, 1) : ℕ × ℕ).1) 96921680207110 1914987274437587345 (by decide +kernel)
        (certifyPower 11 96921680207110 2710027100271002711 1914987274437587345 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_101
    · exact prime_271
    · exact prime_3541
    · exact prime_9091
    · exact prime_27961

set_option maxRecDepth 10000 in
private theorem prime_1111111111111111111511 : Nat.Prime 1111111111111111111511 := by
  refine primeFromFactors 1111111111111111111511 11 [(2, 1), (5, 1), (41, 1), (2710027100271002711, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 11 1111111111111111111511 (1111111111111111111511 - 1) 1111111111111111111510 1 (by decide +kernel)
      (certifyPower 11 1111111111111111111510 1111111111111111111511 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 11 1111111111111111111511
        ((1111111111111111111511 - 1) / ((2, 1) : ℕ × ℕ).1) 555555555555555555755 1111111111111111111510 (by decide +kernel)
        (certifyPower 11 555555555555555555755 1111111111111111111511 1111111111111111111510 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 1111111111111111111511
        ((1111111111111111111511 - 1) / ((5, 1) : ℕ × ℕ).1) 222222222222222222302 459740766247346760560 (by decide +kernel)
        (certifyPower 11 222222222222222222302 1111111111111111111511 459740766247346760560 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 1111111111111111111511
        ((1111111111111111111511 - 1) / ((41, 1) : ℕ × ℕ).1) 27100271002710027110 805466759929917104327 (by decide +kernel)
        (certifyPower 11 27100271002710027110 1111111111111111111511 805466759929917104327 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 1111111111111111111511
        ((1111111111111111111511 - 1) / ((2710027100271002711, 1) : ℕ × ℕ).1) 410 382823737262896318469 (by decide +kernel)
        (certifyPower 11 410 1111111111111111111511 382823737262896318469 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_41
    · exact prime_2710027100271002711

set_option maxRecDepth 10000 in
private theorem prime_4093 : Nat.Prime 4093 := by
  refine primeFromFactors 4093 2 [(2, 2), (3, 1), (11, 1), (31, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 4093 (4093 - 1) 4092 1 (by decide +kernel)
      (certifyPower 2 4092 4093 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 4093
        ((4093 - 1) / ((2, 2) : ℕ × ℕ).1) 2046 4092 (by decide +kernel)
        (certifyPower 2 2046 4093 4092 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 4093
        ((4093 - 1) / ((3, 1) : ℕ × ℕ).1) 1364 902 (by decide +kernel)
        (certifyPower 2 1364 4093 902 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 4093
        ((4093 - 1) / ((11, 1) : ℕ × ℕ).1) 372 100 (by decide +kernel)
        (certifyPower 2 372 4093 100 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 4093
        ((4093 - 1) / ((31, 1) : ℕ × ℕ).1) 132 1148 (by decide +kernel)
        (certifyPower 2 132 4093 1148 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_31

set_option maxRecDepth 10000 in
private theorem prime_8779 : Nat.Prime 8779 := by
  refine primeFromFactors 8779 11 [(2, 1), (3, 1), (7, 1), (11, 1), (19, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 11 8779 (8779 - 1) 8778 1 (by decide +kernel)
      (certifyPower 11 8778 8779 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 11 8779
        ((8779 - 1) / ((2, 1) : ℕ × ℕ).1) 4389 8778 (by decide +kernel)
        (certifyPower 11 4389 8779 8778 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 8779
        ((8779 - 1) / ((3, 1) : ℕ × ℕ).1) 2926 7511 (by decide +kernel)
        (certifyPower 11 2926 8779 7511 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 8779
        ((8779 - 1) / ((7, 1) : ℕ × ℕ).1) 1254 4427 (by decide +kernel)
        (certifyPower 11 1254 8779 4427 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 8779
        ((8779 - 1) / ((11, 1) : ℕ × ℕ).1) 798 7190 (by decide +kernel)
        (certifyPower 11 798 8779 7190 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 8779
        ((8779 - 1) / ((19, 1) : ℕ × ℕ).1) 462 8675 (by decide +kernel)
        (certifyPower 11 462 8779 8675 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_19

set_option maxRecDepth 10000 in
private theorem prime_21649 : Nat.Prime 21649 := by
  refine primeFromFactors 21649 14 [(2, 4), (3, 1), (11, 1), (41, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 14 21649 (21649 - 1) 21648 1 (by decide +kernel)
      (certifyPower 14 21648 21649 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 14 21649
        ((21649 - 1) / ((2, 4) : ℕ × ℕ).1) 10824 21648 (by decide +kernel)
        (certifyPower 14 10824 21649 21648 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 14 21649
        ((21649 - 1) / ((3, 1) : ℕ × ℕ).1) 7216 14609 (by decide +kernel)
        (certifyPower 14 7216 21649 14609 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 14 21649
        ((21649 - 1) / ((11, 1) : ℕ × ℕ).1) 1968 10000 (by decide +kernel)
        (certifyPower 14 1968 21649 10000 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 14 21649
        ((21649 - 1) / ((41, 1) : ℕ × ℕ).1) 528 17708 (by decide +kernel)
        (certifyPower 14 528 21649 17708 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_41

set_option maxRecDepth 10000 in
private theorem prime_569 : Nat.Prime 569 := by
  refine primeFromFactors 569 3 [(2, 3), (71, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 569 (569 - 1) 568 1 (by decide +kernel)
      (certifyPower 3 568 569 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 3 569
        ((569 - 1) / ((2, 3) : ℕ × ℕ).1) 284 568 (by decide +kernel)
        (certifyPower 3 284 569 568 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 569
        ((569 - 1) / ((71, 1) : ℕ × ℕ).1) 8 302 (by decide +kernel)
        (certifyPower 3 8 569 302 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_71

set_option maxRecDepth 10000 in
private theorem prime_513239 : Nat.Prime 513239 := by
  refine primeFromFactors 513239 11 [(2, 1), (11, 1), (41, 1), (569, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 11 513239 (513239 - 1) 513238 1 (by decide +kernel)
      (certifyPower 11 513238 513239 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 11 513239
        ((513239 - 1) / ((2, 1) : ℕ × ℕ).1) 256619 513238 (by decide +kernel)
        (certifyPower 11 256619 513239 513238 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 513239
        ((513239 - 1) / ((11, 1) : ℕ × ℕ).1) 46658 248459 (by decide +kernel)
        (certifyPower 11 46658 513239 248459 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 513239
        ((513239 - 1) / ((41, 1) : ℕ × ℕ).1) 12518 235551 (by decide +kernel)
        (certifyPower 11 12518 513239 235551 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 513239
        ((513239 - 1) / ((569, 1) : ℕ × ℕ).1) 902 204732 (by decide +kernel)
        (certifyPower 11 902 513239 204732 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_41
    · exact prime_569

set_option maxRecDepth 10000 in
private theorem prime_11111111111111111111111 : Nat.Prime 11111111111111111111111 := by
  refine primeFromFactors 11111111111111111111111 11 [(2, 1), (5, 1), (11, 2), (23, 1), (4093, 1), (8779, 1), (21649, 1), (513239, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 11 11111111111111111111111 (11111111111111111111111 - 1) 11111111111111111111110 1 (by decide +kernel)
      (certifyPower 11 11111111111111111111110 11111111111111111111111 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 11 11111111111111111111111
        ((11111111111111111111111 - 1) / ((2, 1) : ℕ × ℕ).1) 5555555555555555555555 11111111111111111111110 (by decide +kernel)
        (certifyPower 11 5555555555555555555555 11111111111111111111111 11111111111111111111110 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 11111111111111111111111
        ((11111111111111111111111 - 1) / ((5, 1) : ℕ × ℕ).1) 2222222222222222222222 5377703061176866466164 (by decide +kernel)
        (certifyPower 11 2222222222222222222222 11111111111111111111111 5377703061176866466164 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 11111111111111111111111
        ((11111111111111111111111 - 1) / ((11, 2) : ℕ × ℕ).1) 1010101010101010101010 9819808773394829497336 (by decide +kernel)
        (certifyPower 11 1010101010101010101010 11111111111111111111111 9819808773394829497336 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 11111111111111111111111
        ((11111111111111111111111 - 1) / ((23, 1) : ℕ × ℕ).1) 483091787439613526570 1000 (by decide +kernel)
        (certifyPower 11 483091787439613526570 11111111111111111111111 1000 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 11111111111111111111111
        ((11111111111111111111111 - 1) / ((4093, 1) : ℕ × ℕ).1) 2714661888861742270 6869680499138125330855 (by decide +kernel)
        (certifyPower 11 2714661888861742270 11111111111111111111111 6869680499138125330855 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 11111111111111111111111
        ((11111111111111111111111 - 1) / ((8779, 1) : ℕ × ℕ).1) 1265646555542899090 5523680250213453961701 (by decide +kernel)
        (certifyPower 11 1265646555542899090 11111111111111111111111 5523680250213453961701 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 11111111111111111111111
        ((11111111111111111111111 - 1) / ((21649, 1) : ℕ × ℕ).1) 513239000005132390 8541468742226406455944 (by decide +kernel)
        (certifyPower 11 513239000005132390 11111111111111111111111 8541468742226406455944 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 11111111111111111111111
        ((11111111111111111111111 - 1) / ((513239, 1) : ℕ × ℕ).1) 21649000000216490 10285654293302278381846 (by decide +kernel)
        (certifyPower 11 21649000000216490 11111111111111111111111 10285654293302278381846 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_23
    · exact prime_4093
    · exact prime_8779
    · exact prime_21649
    · exact prime_513239

set_option maxRecDepth 10000 in
private theorem prime_137 : Nat.Prime 137 := by
  refine primeFromFactors 137 3 [(2, 3), (17, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 137 (137 - 1) 136 1 (by decide +kernel)
      (certifyPower 3 136 137 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 3 137
        ((137 - 1) / ((2, 3) : ℕ × ℕ).1) 68 136 (by decide +kernel)
        (certifyPower 3 68 137 136 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 137
        ((137 - 1) / ((17, 1) : ℕ × ℕ).1) 8 122 (by decide +kernel)
        (certifyPower 3 8 137 122 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_6761 : Nat.Prime 6761 := by
  refine primeFromFactors 6761 3 [(2, 3), (5, 1), (13, 2)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 6761 (6761 - 1) 6760 1 (by decide +kernel)
      (certifyPower 3 6760 6761 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 6761
        ((6761 - 1) / ((2, 3) : ℕ × ℕ).1) 3380 6760 (by decide +kernel)
        (certifyPower 3 3380 6761 6760 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 6761
        ((6761 - 1) / ((5, 1) : ℕ × ℕ).1) 1352 3514 (by decide +kernel)
        (certifyPower 3 1352 6761 3514 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 6761
        ((6761 - 1) / ((13, 2) : ℕ × ℕ).1) 520 5653 (by decide +kernel)
        (certifyPower 3 520 6761 5653 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_13523 : Nat.Prime 13523 := by
  refine primeFromFactors 13523 2 [(2, 1), (6761, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 13523 (13523 - 1) 13522 1 (by decide +kernel)
      (certifyPower 2 13522 13523 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 2 13523
        ((13523 - 1) / ((2, 1) : ℕ × ℕ).1) 6761 13522 (by decide +kernel)
        (certifyPower 2 6761 13523 13522 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 13523
        ((13523 - 1) / ((6761, 1) : ℕ × ℕ).1) 2 4 (by decide +kernel)
        (certifyPower 2 2 13523 4 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_6761

set_option maxRecDepth 10000 in
private theorem prime_1601 : Nat.Prime 1601 := by
  refine primeFromFactors 1601 3 [(2, 6), (5, 2)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 1601 (1601 - 1) 1600 1 (by decide +kernel)
      (certifyPower 3 1600 1601 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 3 1601
        ((1601 - 1) / ((2, 6) : ℕ × ℕ).1) 800 1600 (by decide +kernel)
        (certifyPower 3 800 1601 1600 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1601
        ((1601 - 1) / ((5, 2) : ℕ × ℕ).1) 320 442 (by decide +kernel)
        (certifyPower 3 320 1601 442 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_105667 : Nat.Prime 105667 := by
  refine primeFromFactors 105667 3 [(2, 1), (3, 1), (11, 1), (1601, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 105667 (105667 - 1) 105666 1 (by decide +kernel)
      (certifyPower 3 105666 105667 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 105667
        ((105667 - 1) / ((2, 1) : ℕ × ℕ).1) 52833 105666 (by decide +kernel)
        (certifyPower 3 52833 105667 105666 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 105667
        ((105667 - 1) / ((3, 1) : ℕ × ℕ).1) 35222 68848 (by decide +kernel)
        (certifyPower 3 35222 105667 68848 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 105667
        ((105667 - 1) / ((11, 1) : ℕ × ℕ).1) 9606 17863 (by decide +kernel)
        (certifyPower 3 9606 105667 17863 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 105667
        ((105667 - 1) / ((1601, 1) : ℕ × ℕ).1) 66 101728 (by decide +kernel)
        (certifyPower 3 66 105667 101728 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_1601

set_option maxRecDepth 10000 in
private theorem prime_85853 : Nat.Prime 85853 := by
  refine primeFromFactors 85853 2 [(2, 2), (13, 2), (127, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 85853 (85853 - 1) 85852 1 (by decide +kernel)
      (certifyPower 2 85852 85853 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 85853
        ((85853 - 1) / ((2, 2) : ℕ × ℕ).1) 42926 85852 (by decide +kernel)
        (certifyPower 2 42926 85853 85852 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 85853
        ((85853 - 1) / ((13, 2) : ℕ × ℕ).1) 6604 22559 (by decide +kernel)
        (certifyPower 2 6604 85853 22559 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 85853
        ((85853 - 1) / ((127, 1) : ℕ × ℕ).1) 676 19747 (by decide +kernel)
        (certifyPower 2 676 85853 19747 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_127

set_option maxRecDepth 10000 in
private theorem prime_171707 : Nat.Prime 171707 := by
  refine primeFromFactors 171707 2 [(2, 1), (85853, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 171707 (171707 - 1) 171706 1 (by decide +kernel)
      (certifyPower 2 171706 171707 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 2 171707
        ((171707 - 1) / ((2, 1) : ℕ × ℕ).1) 85853 171706 (by decide +kernel)
        (certifyPower 2 85853 171707 171706 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 171707
        ((171707 - 1) / ((85853, 1) : ℕ × ℕ).1) 2 4 (by decide +kernel)
        (certifyPower 2 2 171707 4 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_85853

set_option maxRecDepth 10000 in
private theorem prime_82082386386157 : Nat.Prime 82082386386157 := by
  refine primeFromFactors 82082386386157 5 [(2, 2), (3, 1), (13, 1), (29, 1), (105667, 1), (171707, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 82082386386157 (82082386386157 - 1) 82082386386156 1 (by decide +kernel)
      (certifyPower 5 82082386386156 82082386386157 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 82082386386157
        ((82082386386157 - 1) / ((2, 2) : ℕ × ℕ).1) 41041193193078 82082386386156 (by decide +kernel)
        (certifyPower 5 41041193193078 82082386386157 82082386386156 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 82082386386157
        ((82082386386157 - 1) / ((3, 1) : ℕ × ℕ).1) 27360795462052 22164415079966 (by decide +kernel)
        (certifyPower 5 27360795462052 82082386386157 22164415079966 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 82082386386157
        ((82082386386157 - 1) / ((13, 1) : ℕ × ℕ).1) 6314029722012 18349149389176 (by decide +kernel)
        (certifyPower 5 6314029722012 82082386386157 18349149389176 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 82082386386157
        ((82082386386157 - 1) / ((29, 1) : ℕ × ℕ).1) 2830427116764 29826362690978 (by decide +kernel)
        (certifyPower 5 2830427116764 82082386386157 29826362690978 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 82082386386157
        ((82082386386157 - 1) / ((105667, 1) : ℕ × ℕ).1) 776802468 53172249549967 (by decide +kernel)
        (certifyPower 5 776802468 82082386386157 53172249549967 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 82082386386157
        ((82082386386157 - 1) / ((171707, 1) : ℕ × ℕ).1) 478037508 81681464129579 (by decide +kernel)
        (certifyPower 5 478037508 82082386386157 81681464129579 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_29
    · exact prime_105667
    · exact prime_171707

set_option maxRecDepth 10000 in
private theorem prime_111011111111111111111111 : Nat.Prime 111011111111111111111111 := by
  refine primeFromFactors 111011111111111111111111 23 [(2, 1), (5, 1), (73, 1), (137, 1), (13523, 1), (82082386386157, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 23 111011111111111111111111 (111011111111111111111111 - 1) 111011111111111111111110 1 (by decide +kernel)
      (certifyPower 23 111011111111111111111110 111011111111111111111111 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 23 111011111111111111111111
        ((111011111111111111111111 - 1) / ((2, 1) : ℕ × ℕ).1) 55505555555555555555555 111011111111111111111110 (by decide +kernel)
        (certifyPower 23 55505555555555555555555 111011111111111111111111 111011111111111111111110 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 23 111011111111111111111111
        ((111011111111111111111111 - 1) / ((5, 1) : ℕ × ℕ).1) 22202222222222222222222 75152913675504069614443 (by decide +kernel)
        (certifyPower 23 22202222222222222222222 111011111111111111111111 75152913675504069614443 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 23 111011111111111111111111
        ((111011111111111111111111 - 1) / ((73, 1) : ℕ × ℕ).1) 1520700152207001522070 8951110427454017801187 (by decide +kernel)
        (certifyPower 23 1520700152207001522070 111011111111111111111111 8951110427454017801187 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 23 111011111111111111111111
        ((111011111111111111111111 - 1) / ((137, 1) : ℕ × ℕ).1) 810300081103000811030 106087043081614877322477 (by decide +kernel)
        (certifyPower 23 810300081103000811030 111011111111111111111111 106087043081614877322477 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 23 111011111111111111111111
        ((111011111111111111111111 - 1) / ((13523, 1) : ℕ × ℕ).1) 8209059462479561570 7689628314326211303402 (by decide +kernel)
        (certifyPower 23 8209059462479561570 111011111111111111111111 7689628314326211303402 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 23 111011111111111111111111
        ((111011111111111111111111 - 1) / ((82082386386157, 1) : ℕ × ℕ).1) 1352435230 20367122677022041720125 (by decide +kernel)
        (certifyPower 23 1352435230 111011111111111111111111 20367122677022041720125 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_73
    · exact prime_137
    · exact prime_13523
    · exact prime_82082386386157

set_option maxRecDepth 10000 in
private theorem prime_4651 : Nat.Prime 4651 := by
  refine primeFromFactors 4651 3 [(2, 1), (3, 1), (5, 2), (31, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 4651 (4651 - 1) 4650 1 (by decide +kernel)
      (certifyPower 3 4650 4651 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 4651
        ((4651 - 1) / ((2, 1) : ℕ × ℕ).1) 2325 4650 (by decide +kernel)
        (certifyPower 3 2325 4651 4650 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 4651
        ((4651 - 1) / ((3, 1) : ℕ × ℕ).1) 1550 3864 (by decide +kernel)
        (certifyPower 3 1550 4651 3864 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 4651
        ((4651 - 1) / ((5, 2) : ℕ × ℕ).1) 930 3722 (by decide +kernel)
        (certifyPower 3 930 4651 3722 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 4651
        ((4651 - 1) / ((31, 1) : ℕ × ℕ).1) 150 2427 (by decide +kernel)
        (certifyPower 3 150 4651 2427 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_31

set_option maxRecDepth 10000 in
private theorem prime_5801 : Nat.Prime 5801 := by
  refine primeFromFactors 5801 3 [(2, 3), (5, 2), (29, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 5801 (5801 - 1) 5800 1 (by decide +kernel)
      (certifyPower 3 5800 5801 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 5801
        ((5801 - 1) / ((2, 3) : ℕ × ℕ).1) 2900 5800 (by decide +kernel)
        (certifyPower 3 2900 5801 5800 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 5801
        ((5801 - 1) / ((5, 2) : ℕ × ℕ).1) 1160 5189 (by decide +kernel)
        (certifyPower 3 1160 5801 5189 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 5801
        ((5801 - 1) / ((29, 1) : ℕ × ℕ).1) 200 4002 (by decide +kernel)
        (certifyPower 3 200 5801 4002 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_29

set_option maxRecDepth 10000 in
private theorem prime_461 : Nat.Prime 461 := by
  refine primeFromFactors 461 2 [(2, 2), (5, 1), (23, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 461 (461 - 1) 460 1 (by decide +kernel)
      (certifyPower 2 460 461 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 461
        ((461 - 1) / ((2, 2) : ℕ × ℕ).1) 230 460 (by decide +kernel)
        (certifyPower 2 230 461 460 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 461
        ((461 - 1) / ((5, 1) : ℕ × ℕ).1) 92 88 (by decide +kernel)
        (certifyPower 2 92 461 88 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 461
        ((461 - 1) / ((23, 1) : ℕ × ℕ).1) 20 262 (by decide +kernel)
        (certifyPower 2 20 461 262 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_23

set_option maxRecDepth 10000 in
private theorem prime_661 : Nat.Prime 661 := by
  refine primeFromFactors 661 2 [(2, 2), (3, 1), (5, 1), (11, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 661 (661 - 1) 660 1 (by decide +kernel)
      (certifyPower 2 660 661 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 661
        ((661 - 1) / ((2, 2) : ℕ × ℕ).1) 330 660 (by decide +kernel)
        (certifyPower 2 330 661 660 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 661
        ((661 - 1) / ((3, 1) : ℕ × ℕ).1) 220 296 (by decide +kernel)
        (certifyPower 2 220 661 296 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 661
        ((661 - 1) / ((5, 1) : ℕ × ℕ).1) 132 247 (by decide +kernel)
        (certifyPower 2 132 661 247 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 661
        ((661 - 1) / ((11, 1) : ℕ × ℕ).1) 60 634 (by decide +kernel)
        (certifyPower 2 60 661 634 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11

set_option maxRecDepth 10000 in
private theorem prime_46271 : Nat.Prime 46271 := by
  refine primeFromFactors 46271 7 [(2, 1), (5, 1), (7, 1), (661, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 7 46271 (46271 - 1) 46270 1 (by decide +kernel)
      (certifyPower 7 46270 46271 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 7 46271
        ((46271 - 1) / ((2, 1) : ℕ × ℕ).1) 23135 46270 (by decide +kernel)
        (certifyPower 7 23135 46271 46270 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 46271
        ((46271 - 1) / ((5, 1) : ℕ × ℕ).1) 9254 33314 (by decide +kernel)
        (certifyPower 7 9254 46271 33314 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 46271
        ((46271 - 1) / ((7, 1) : ℕ × ℕ).1) 6610 27265 (by decide +kernel)
        (certifyPower 7 6610 46271 27265 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 46271
        ((46271 - 1) / ((661, 1) : ℕ × ℕ).1) 70 24765 (by decide +kernel)
        (certifyPower 7 70 46271 24765 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_661

set_option maxRecDepth 10000 in
private theorem prime_2444774557 : Nat.Prime 2444774557 := by
  refine primeFromFactors 2444774557 2 [(2, 2), (3, 1), (7, 1), (17, 1), (37, 1), (46271, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 2444774557 (2444774557 - 1) 2444774556 1 (by decide +kernel)
      (certifyPower 2 2444774556 2444774557 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 2444774557
        ((2444774557 - 1) / ((2, 2) : ℕ × ℕ).1) 1222387278 2444774556 (by decide +kernel)
        (certifyPower 2 1222387278 2444774557 2444774556 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 2444774557
        ((2444774557 - 1) / ((3, 1) : ℕ × ℕ).1) 814924852 1461554064 (by decide +kernel)
        (certifyPower 2 814924852 2444774557 1461554064 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 2444774557
        ((2444774557 - 1) / ((7, 1) : ℕ × ℕ).1) 349253508 825096201 (by decide +kernel)
        (certifyPower 2 349253508 2444774557 825096201 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 2444774557
        ((2444774557 - 1) / ((17, 1) : ℕ × ℕ).1) 143810268 349076592 (by decide +kernel)
        (certifyPower 2 143810268 2444774557 349076592 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 2444774557
        ((2444774557 - 1) / ((37, 1) : ℕ × ℕ).1) 66074988 1655562679 (by decide +kernel)
        (certifyPower 2 66074988 2444774557 1655562679 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 2444774557
        ((2444774557 - 1) / ((46271, 1) : ℕ × ℕ).1) 52836 2240015185 (by decide +kernel)
        (certifyPower 2 52836 2444774557 2240015185 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_17
    · exact prime_37
    · exact prime_46271

set_option maxRecDepth 10000 in
private theorem prime_20286739273987 : Nat.Prime 20286739273987 := by
  refine primeFromFactors 20286739273987 2 [(2, 1), (3, 2), (461, 1), (2444774557, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 20286739273987 (20286739273987 - 1) 20286739273986 1 (by decide +kernel)
      (certifyPower 2 20286739273986 20286739273987 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 20286739273987
        ((20286739273987 - 1) / ((2, 1) : ℕ × ℕ).1) 10143369636993 20286739273986 (by decide +kernel)
        (certifyPower 2 10143369636993 20286739273987 20286739273986 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 20286739273987
        ((20286739273987 - 1) / ((3, 2) : ℕ × ℕ).1) 6762246424662 8731582156761 (by decide +kernel)
        (certifyPower 2 6762246424662 20286739273987 8731582156761 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 20286739273987
        ((20286739273987 - 1) / ((461, 1) : ℕ × ℕ).1) 44005942026 570353701774 (by decide +kernel)
        (certifyPower 2 44005942026 20286739273987 570353701774 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 20286739273987
        ((20286739273987 - 1) / ((2444774557, 1) : ℕ × ℕ).1) 8298 17173410582144 (by decide +kernel)
        (certifyPower 2 8298 20286739273987 17173410582144 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_461
    · exact prime_2444774557

set_option maxRecDepth 10000 in
private theorem prime_1111111111111111111118111 : Nat.Prime 1111111111111111111118111 := by
  refine primeFromFactors 1111111111111111111118111 11 [(2, 1), (5, 1), (7, 1), (29, 1), (4651, 1), (5801, 1), (20286739273987, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 11 1111111111111111111118111 (1111111111111111111118111 - 1) 1111111111111111111118110 1 (by decide +kernel)
      (certifyPower 11 1111111111111111111118110 1111111111111111111118111 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 11 1111111111111111111118111
        ((1111111111111111111118111 - 1) / ((2, 1) : ℕ × ℕ).1) 555555555555555555559055 1111111111111111111118110 (by decide +kernel)
        (certifyPower 11 555555555555555555559055 1111111111111111111118111 1111111111111111111118110 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 1111111111111111111118111
        ((1111111111111111111118111 - 1) / ((5, 1) : ℕ × ℕ).1) 222222222222222222223622 44437133383447218460058 (by decide +kernel)
        (certifyPower 11 222222222222222222223622 1111111111111111111118111 44437133383447218460058 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 1111111111111111111118111
        ((1111111111111111111118111 - 1) / ((7, 1) : ℕ × ℕ).1) 158730158730158730159730 629030297038524724258994 (by decide +kernel)
        (certifyPower 11 158730158730158730159730 1111111111111111111118111 629030297038524724258994 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 1111111111111111111118111
        ((1111111111111111111118111 - 1) / ((29, 1) : ℕ × ℕ).1) 38314176245210727969590 742844663286273822558034 (by decide +kernel)
        (certifyPower 11 38314176245210727969590 1111111111111111111118111 742844663286273822558034 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 1111111111111111111118111
        ((1111111111111111111118111 - 1) / ((4651, 1) : ℕ × ℕ).1) 238897250292649131610 164250491692946950090390 (by decide +kernel)
        (certifyPower 11 238897250292649131610 1111111111111111111118111 164250491692946950090390 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 1111111111111111111118111
        ((1111111111111111111118111 - 1) / ((5801, 1) : ℕ × ℕ).1) 191537857457526480110 156673715905492724278854 (by decide +kernel)
        (certifyPower 11 191537857457526480110 1111111111111111111118111 156673715905492724278854 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 1111111111111111111118111
        ((1111111111111111111118111 - 1) / ((20286739273987, 1) : ℕ × ℕ).1) 54770315530 226867522322358167245800 (by decide +kernel)
        (certifyPower 11 54770315530 1111111111111111111118111 226867522322358167245800 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_29
    · exact prime_4651
    · exact prime_5801
    · exact prime_20286739273987

set_option maxRecDepth 10000 in
private theorem prime_859 : Nat.Prime 859 := by
  refine primeFromFactors 859 2 [(2, 1), (3, 1), (11, 1), (13, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 859 (859 - 1) 858 1 (by decide +kernel)
      (certifyPower 2 858 859 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 859
        ((859 - 1) / ((2, 1) : ℕ × ℕ).1) 429 858 (by decide +kernel)
        (certifyPower 2 429 859 858 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 859
        ((859 - 1) / ((3, 1) : ℕ × ℕ).1) 286 260 (by decide +kernel)
        (certifyPower 2 286 859 260 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 859
        ((859 - 1) / ((11, 1) : ℕ × ℕ).1) 78 793 (by decide +kernel)
        (certifyPower 2 78 859 793 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 859
        ((859 - 1) / ((13, 1) : ℕ × ℕ).1) 66 773 (by decide +kernel)
        (certifyPower 2 66 859 773 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_9901 : Nat.Prime 9901 := by
  refine primeFromFactors 9901 2 [(2, 2), (3, 2), (5, 2), (11, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 9901 (9901 - 1) 9900 1 (by decide +kernel)
      (certifyPower 2 9900 9901 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 9901
        ((9901 - 1) / ((2, 2) : ℕ × ℕ).1) 4950 9900 (by decide +kernel)
        (certifyPower 2 4950 9901 9900 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 9901
        ((9901 - 1) / ((3, 2) : ℕ × ℕ).1) 3300 99 (by decide +kernel)
        (certifyPower 2 3300 9901 99 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 9901
        ((9901 - 1) / ((5, 2) : ℕ × ℕ).1) 1980 7611 (by decide +kernel)
        (certifyPower 2 1980 9901 7611 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 9901
        ((9901 - 1) / ((11, 1) : ℕ × ℕ).1) 900 9458 (by decide +kernel)
        (certifyPower 2 900 9901 9458 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11

set_option maxRecDepth 10000 in
private theorem prime_919 : Nat.Prime 919 := by
  refine primeFromFactors 919 7 [(2, 1), (3, 3), (17, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 7 919 (919 - 1) 918 1 (by decide +kernel)
      (certifyPower 7 918 919 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 7 919
        ((919 - 1) / ((2, 1) : ℕ × ℕ).1) 459 918 (by decide +kernel)
        (certifyPower 7 459 919 918 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 919
        ((919 - 1) / ((3, 3) : ℕ × ℕ).1) 306 866 (by decide +kernel)
        (certifyPower 7 306 919 866 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 919
        ((919 - 1) / ((17, 1) : ℕ × ℕ).1) 54 703 (by decide +kernel)
        (certifyPower 7 54 919 703 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_3691 : Nat.Prime 3691 := by
  refine primeFromFactors 3691 2 [(2, 1), (3, 2), (5, 1), (41, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 3691 (3691 - 1) 3690 1 (by decide +kernel)
      (certifyPower 2 3690 3691 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 3691
        ((3691 - 1) / ((2, 1) : ℕ × ℕ).1) 1845 3690 (by decide +kernel)
        (certifyPower 2 1845 3691 3690 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 3691
        ((3691 - 1) / ((3, 2) : ℕ × ℕ).1) 1230 3216 (by decide +kernel)
        (certifyPower 2 1230 3691 3216 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 3691
        ((3691 - 1) / ((5, 1) : ℕ × ℕ).1) 738 643 (by decide +kernel)
        (certifyPower 2 738 3691 643 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 3691
        ((3691 - 1) / ((41, 1) : ℕ × ℕ).1) 90 1752 (by decide +kernel)
        (certifyPower 2 90 3691 1752 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_41

set_option maxRecDepth 10000 in
private theorem prime_1058313049 : Nat.Prime 1058313049 := by
  refine primeFromFactors 1058313049 7 [(2, 3), (3, 1), (13, 1), (919, 1), (3691, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 7 1058313049 (1058313049 - 1) 1058313048 1 (by decide +kernel)
      (certifyPower 7 1058313048 1058313049 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 7 1058313049
        ((1058313049 - 1) / ((2, 3) : ℕ × ℕ).1) 529156524 1058313048 (by decide +kernel)
        (certifyPower 7 529156524 1058313049 1058313048 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 1058313049
        ((1058313049 - 1) / ((3, 1) : ℕ × ℕ).1) 352771016 794347569 (by decide +kernel)
        (certifyPower 7 352771016 1058313049 794347569 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 1058313049
        ((1058313049 - 1) / ((13, 1) : ℕ × ℕ).1) 81408696 1058313039 (by decide +kernel)
        (certifyPower 7 81408696 1058313049 1058313039 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 1058313049
        ((1058313049 - 1) / ((919, 1) : ℕ × ℕ).1) 1151592 124318761 (by decide +kernel)
        (certifyPower 7 1151592 1058313049 124318761 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 1058313049
        ((1058313049 - 1) / ((3691, 1) : ℕ × ℕ).1) 286728 270650462 (by decide +kernel)
        (certifyPower 7 286728 1058313049 270650462 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_919
    · exact prime_3691

set_option maxRecDepth 10000 in
private theorem prime_11111111111101111111111111 : Nat.Prime 11111111111101111111111111 := by
  refine primeFromFactors 11111111111101111111111111 3 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 2), (13, 1), (37, 1), (101, 1), (859, 1), (9901, 1), (1058313049, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 11111111111101111111111111 (11111111111101111111111111 - 1) 11111111111101111111111110 1 (by decide +kernel)
      (certifyPower 3 11111111111101111111111110 11111111111101111111111111 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 11111111111101111111111111
        ((11111111111101111111111111 - 1) / ((2, 1) : ℕ × ℕ).1) 5555555555550555555555555 11111111111101111111111110 (by decide +kernel)
        (certifyPower 3 5555555555550555555555555 11111111111101111111111111 11111111111101111111111110 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 11111111111101111111111111
        ((11111111111101111111111111 - 1) / ((3, 1) : ℕ × ℕ).1) 3703703703700370370370370 7625506708367311319901985 (by decide +kernel)
        (certifyPower 3 3703703703700370370370370 11111111111101111111111111 7625506708367311319901985 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 11111111111101111111111111
        ((11111111111101111111111111 - 1) / ((5, 1) : ℕ × ℕ).1) 2222222222220222222222222 9712381939707462923109390 (by decide +kernel)
        (certifyPower 3 2222222222220222222222222 11111111111101111111111111 9712381939707462923109390 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 11111111111101111111111111
        ((11111111111101111111111111 - 1) / ((7, 1) : ℕ × ℕ).1) 1587301587300158730158730 1826183136374621402646732 (by decide +kernel)
        (certifyPower 3 1587301587300158730158730 11111111111101111111111111 1826183136374621402646732 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 11111111111101111111111111
        ((11111111111101111111111111 - 1) / ((11, 2) : ℕ × ℕ).1) 1010101010100101010101010 4805418085007369810058493 (by decide +kernel)
        (certifyPower 3 1010101010100101010101010 11111111111101111111111111 4805418085007369810058493 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 11111111111101111111111111
        ((11111111111101111111111111 - 1) / ((13, 1) : ℕ × ℕ).1) 854700854700085470085470 1723598821292308146166390 (by decide +kernel)
        (certifyPower 3 854700854700085470085470 11111111111101111111111111 1723598821292308146166390 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 11111111111101111111111111
        ((11111111111101111111111111 - 1) / ((37, 1) : ℕ × ℕ).1) 300300300300030030030030 79852145060095712795521 (by decide +kernel)
        (certifyPower 3 300300300300030030030030 11111111111101111111111111 79852145060095712795521 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 11111111111101111111111111
        ((11111111111101111111111111 - 1) / ((101, 1) : ℕ × ℕ).1) 110011001100011001100110 5543487601047621861289961 (by decide +kernel)
        (certifyPower 3 110011001100011001100110 11111111111101111111111111 5543487601047621861289961 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 11111111111101111111111111
        ((11111111111101111111111111 - 1) / ((859, 1) : ℕ × ℕ).1) 12934937265542620618290 1120349985037812410415795 (by decide +kernel)
        (certifyPower 3 12934937265542620618290 11111111111101111111111111 1120349985037812410415795 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 11111111111101111111111111
        ((11111111111101111111111111 - 1) / ((9901, 1) : ℕ × ℕ).1) 1122221100000112222110 77545724098717137353097 (by decide +kernel)
        (certifyPower 3 1122221100000112222110 11111111111101111111111111 77545724098717137353097 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 11111111111101111111111111
        ((11111111111101111111111111 - 1) / ((1058313049, 1) : ℕ × ℕ).1) 10498888888878390 9883958255427013283971612 (by decide +kernel)
        (certifyPower 3 10498888888878390 11111111111101111111111111 9883958255427013283971612 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_37
    · exact prime_101
    · exact prime_859
    · exact prime_9901
    · exact prime_1058313049

set_option maxRecDepth 10000 in
private theorem prime_45979 : Nat.Prime 45979 := by
  refine primeFromFactors 45979 2 [(2, 1), (3, 1), (79, 1), (97, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 45979 (45979 - 1) 45978 1 (by decide +kernel)
      (certifyPower 2 45978 45979 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 45979
        ((45979 - 1) / ((2, 1) : ℕ × ℕ).1) 22989 45978 (by decide +kernel)
        (certifyPower 2 22989 45979 45978 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 45979
        ((45979 - 1) / ((3, 1) : ℕ × ℕ).1) 15326 17982 (by decide +kernel)
        (certifyPower 2 15326 45979 17982 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 45979
        ((45979 - 1) / ((79, 1) : ℕ × ℕ).1) 582 14218 (by decide +kernel)
        (certifyPower 2 582 45979 14218 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 45979
        ((45979 - 1) / ((97, 1) : ℕ × ℕ).1) 474 8301 (by decide +kernel)
        (certifyPower 2 474 45979 8301 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_79
    · exact prime_97

set_option maxRecDepth 10000 in
private theorem prime_6451 : Nat.Prime 6451 := by
  refine primeFromFactors 6451 3 [(2, 1), (3, 1), (5, 2), (43, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 6451 (6451 - 1) 6450 1 (by decide +kernel)
      (certifyPower 3 6450 6451 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 6451
        ((6451 - 1) / ((2, 1) : ℕ × ℕ).1) 3225 6450 (by decide +kernel)
        (certifyPower 3 3225 6451 6450 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 6451
        ((6451 - 1) / ((3, 1) : ℕ × ℕ).1) 2150 212 (by decide +kernel)
        (certifyPower 3 2150 6451 212 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 6451
        ((6451 - 1) / ((5, 2) : ℕ × ℕ).1) 1290 1968 (by decide +kernel)
        (certifyPower 3 1290 6451 1968 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 6451
        ((6451 - 1) / ((43, 1) : ℕ × ℕ).1) 150 5691 (by decide +kernel)
        (certifyPower 3 150 6451 5691 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_43

set_option maxRecDepth 10000 in
private theorem prime_180629 : Nat.Prime 180629 := by
  refine primeFromFactors 180629 2 [(2, 2), (7, 1), (6451, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 180629 (180629 - 1) 180628 1 (by decide +kernel)
      (certifyPower 2 180628 180629 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 180629
        ((180629 - 1) / ((2, 2) : ℕ × ℕ).1) 90314 180628 (by decide +kernel)
        (certifyPower 2 90314 180629 180628 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 180629
        ((180629 - 1) / ((7, 1) : ℕ × ℕ).1) 25804 54926 (by decide +kernel)
        (certifyPower 2 25804 180629 54926 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 180629
        ((180629 - 1) / ((6451, 1) : ℕ × ℕ).1) 28 20762 (by decide +kernel)
        (certifyPower 2 28 180629 20762 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_6451

set_option maxRecDepth 10000 in
private theorem prime_99661689493 : Nat.Prime 99661689493 := by
  refine primeFromFactors 99661689493 2 [(2, 2), (3, 1), (45979, 1), (180629, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 99661689493 (99661689493 - 1) 99661689492 1 (by decide +kernel)
      (certifyPower 2 99661689492 99661689493 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 99661689493
        ((99661689493 - 1) / ((2, 2) : ℕ × ℕ).1) 49830844746 99661689492 (by decide +kernel)
        (certifyPower 2 49830844746 99661689493 99661689492 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 99661689493
        ((99661689493 - 1) / ((3, 1) : ℕ × ℕ).1) 33220563164 63629678203 (by decide +kernel)
        (certifyPower 2 33220563164 99661689493 63629678203 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 99661689493
        ((99661689493 - 1) / ((45979, 1) : ℕ × ℕ).1) 2167548 53355221910 (by decide +kernel)
        (certifyPower 2 2167548 99661689493 53355221910 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 99661689493
        ((99661689493 - 1) / ((180629, 1) : ℕ × ℕ).1) 551748 24215058370 (by decide +kernel)
        (certifyPower 2 551748 99661689493 24215058370 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_45979
    · exact prime_180629

private theorem prime_47 : Nat.Prime 47 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_157 : Nat.Prime 157 := by
  refine primeFromFactors 157 5 [(2, 2), (3, 1), (13, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 157 (157 - 1) 156 1 (by decide +kernel)
      (certifyPower 5 156 157 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 157
        ((157 - 1) / ((2, 2) : ℕ × ℕ).1) 78 156 (by decide +kernel)
        (certifyPower 5 78 157 156 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 157
        ((157 - 1) / ((3, 1) : ℕ × ℕ).1) 52 12 (by decide +kernel)
        (certifyPower 5 52 157 12 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 157
        ((157 - 1) / ((13, 1) : ℕ × ℕ).1) 12 130 (by decide +kernel)
        (certifyPower 5 12 157 130 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_4337 : Nat.Prime 4337 := by
  refine primeFromFactors 4337 3 [(2, 4), (271, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 4337 (4337 - 1) 4336 1 (by decide +kernel)
      (certifyPower 3 4336 4337 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 3 4337
        ((4337 - 1) / ((2, 4) : ℕ × ℕ).1) 2168 4336 (by decide +kernel)
        (certifyPower 3 2168 4337 4336 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 4337
        ((4337 - 1) / ((271, 1) : ℕ × ℕ).1) 16 1996 (by decide +kernel)
        (certifyPower 3 16 4337 1996 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_271

set_option maxRecDepth 10000 in
private theorem prime_60719 : Nat.Prime 60719 := by
  refine primeFromFactors 60719 7 [(2, 1), (7, 1), (4337, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 7 60719 (60719 - 1) 60718 1 (by decide +kernel)
      (certifyPower 7 60718 60719 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 7 60719
        ((60719 - 1) / ((2, 1) : ℕ × ℕ).1) 30359 60718 (by decide +kernel)
        (certifyPower 7 30359 60719 60718 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 60719
        ((60719 - 1) / ((7, 1) : ℕ × ℕ).1) 8674 41063 (by decide +kernel)
        (certifyPower 7 8674 60719 41063 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 60719
        ((60719 - 1) / ((4337, 1) : ℕ × ℕ).1) 14 39914 (by decide +kernel)
        (certifyPower 7 14 60719 39914 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_4337

set_option maxRecDepth 10000 in
private theorem prime_485753 : Nat.Prime 485753 := by
  refine primeFromFactors 485753 3 [(2, 3), (60719, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 485753 (485753 - 1) 485752 1 (by decide +kernel)
      (certifyPower 3 485752 485753 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 3 485753
        ((485753 - 1) / ((2, 3) : ℕ × ℕ).1) 242876 485752 (by decide +kernel)
        (certifyPower 3 242876 485753 485752 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 485753
        ((485753 - 1) / ((60719, 1) : ℕ × ℕ).1) 8 6561 (by decide +kernel)
        (certifyPower 3 8 485753 6561 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_60719

set_option maxRecDepth 10000 in
private theorem prime_1372737979 : Nat.Prime 1372737979 := by
  refine primeFromFactors 1372737979 2 [(2, 1), (3, 2), (157, 1), (485753, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 1372737979 (1372737979 - 1) 1372737978 1 (by decide +kernel)
      (certifyPower 2 1372737978 1372737979 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 1372737979
        ((1372737979 - 1) / ((2, 1) : ℕ × ℕ).1) 686368989 1372737978 (by decide +kernel)
        (certifyPower 2 686368989 1372737979 1372737978 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 1372737979
        ((1372737979 - 1) / ((3, 2) : ℕ × ℕ).1) 457579326 1312774746 (by decide +kernel)
        (certifyPower 2 457579326 1372737979 1312774746 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 1372737979
        ((1372737979 - 1) / ((157, 1) : ℕ × ℕ).1) 8743554 1055461528 (by decide +kernel)
        (certifyPower 2 8743554 1372737979 1055461528 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 1372737979
        ((1372737979 - 1) / ((485753, 1) : ℕ × ℕ).1) 2826 446315484 (by decide +kernel)
        (certifyPower 2 2826 1372737979 446315484 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_157
    · exact prime_485753

set_option maxRecDepth 10000 in
private theorem prime_6193793761249 : Nat.Prime 6193793761249 := by
  refine primeFromFactors 6193793761249 7 [(2, 5), (3, 1), (47, 1), (1372737979, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 7 6193793761249 (6193793761249 - 1) 6193793761248 1 (by decide +kernel)
      (certifyPower 7 6193793761248 6193793761249 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 7 6193793761249
        ((6193793761249 - 1) / ((2, 5) : ℕ × ℕ).1) 3096896880624 6193793761248 (by decide +kernel)
        (certifyPower 7 3096896880624 6193793761249 6193793761248 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 6193793761249
        ((6193793761249 - 1) / ((3, 1) : ℕ × ℕ).1) 2064597920416 3755026059180 (by decide +kernel)
        (certifyPower 7 2064597920416 6193793761249 3755026059180 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 6193793761249
        ((6193793761249 - 1) / ((47, 1) : ℕ × ℕ).1) 131782845984 4763585820970 (by decide +kernel)
        (certifyPower 7 131782845984 6193793761249 4763585820970 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 6193793761249
        ((6193793761249 - 1) / ((1372737979, 1) : ℕ × ℕ).1) 4512 2875939817446 (by decide +kernel)
        (certifyPower 7 4512 6193793761249 2875939817446 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_47
    · exact prime_1372737979

set_option maxRecDepth 10000 in
private theorem prime_111488287702483 : Nat.Prime 111488287702483 := by
  refine primeFromFactors 111488287702483 3 [(2, 1), (3, 2), (6193793761249, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 111488287702483 (111488287702483 - 1) 111488287702482 1 (by decide +kernel)
      (certifyPower 3 111488287702482 111488287702483 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 111488287702483
        ((111488287702483 - 1) / ((2, 1) : ℕ × ℕ).1) 55744143851241 111488287702482 (by decide +kernel)
        (certifyPower 3 55744143851241 111488287702483 111488287702482 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 111488287702483
        ((111488287702483 - 1) / ((3, 2) : ℕ × ℕ).1) 37162762567494 88334777882464 (by decide +kernel)
        (certifyPower 3 37162762567494 111488287702483 88334777882464 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 111488287702483
        ((111488287702483 - 1) / ((6193793761249, 1) : ℕ × ℕ).1) 18 387420489 (by decide +kernel)
        (certifyPower 3 18 111488287702483 387420489 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_6193793761249

set_option maxRecDepth 10000 in
private theorem prime_111111111111111111111111191 : Nat.Prime 111111111111111111111111191 := by
  refine primeFromFactors 111111111111111111111111191 7 [(2, 1), (5, 1), (99661689493, 1), (111488287702483, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 7 111111111111111111111111191 (111111111111111111111111191 - 1) 111111111111111111111111190 1 (by decide +kernel)
      (certifyPower 7 111111111111111111111111190 111111111111111111111111191 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 7 111111111111111111111111191
        ((111111111111111111111111191 - 1) / ((2, 1) : ℕ × ℕ).1) 55555555555555555555555595 111111111111111111111111190 (by decide +kernel)
        (certifyPower 7 55555555555555555555555595 111111111111111111111111191 111111111111111111111111190 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 111111111111111111111111191
        ((111111111111111111111111191 - 1) / ((5, 1) : ℕ × ℕ).1) 22222222222222222222222238 24189379704821860071119333 (by decide +kernel)
        (certifyPower 7 22222222222222222222222238 111111111111111111111111191 24189379704821860071119333 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 111111111111111111111111191
        ((111111111111111111111111191 - 1) / ((99661689493, 1) : ℕ × ℕ).1) 1114882877024830 77040611264626756738116493 (by decide +kernel)
        (certifyPower 7 1114882877024830 111111111111111111111111191 77040611264626756738116493 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 111111111111111111111111191
        ((111111111111111111111111191 - 1) / ((111488287702483, 1) : ℕ × ℕ).1) 996616894930 86438430381469413504556038 (by decide +kernel)
        (certifyPower 7 996616894930 111111111111111111111111191 86438430381469413504556038 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_99661689493
    · exact prime_111488287702483

set_option maxRecDepth 10000 in
private theorem prime_1049 : Nat.Prime 1049 := by
  refine primeFromFactors 1049 3 [(2, 3), (131, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 1049 (1049 - 1) 1048 1 (by decide +kernel)
      (certifyPower 3 1048 1049 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 3 1049
        ((1049 - 1) / ((2, 3) : ℕ × ℕ).1) 524 1048 (by decide +kernel)
        (certifyPower 3 524 1049 1048 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1049
        ((1049 - 1) / ((131, 1) : ℕ × ℕ).1) 8 267 (by decide +kernel)
        (certifyPower 3 8 1049 267 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_131

set_option maxRecDepth 10000 in
private theorem prime_15601 : Nat.Prime 15601 := by
  refine primeFromFactors 15601 23 [(2, 4), (3, 1), (5, 2), (13, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 23 15601 (15601 - 1) 15600 1 (by decide +kernel)
      (certifyPower 23 15600 15601 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 23 15601
        ((15601 - 1) / ((2, 4) : ℕ × ℕ).1) 7800 15600 (by decide +kernel)
        (certifyPower 23 7800 15601 15600 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 23 15601
        ((15601 - 1) / ((3, 1) : ℕ × ℕ).1) 5200 3358 (by decide +kernel)
        (certifyPower 23 5200 15601 3358 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 23 15601
        ((15601 - 1) / ((5, 2) : ℕ × ℕ).1) 3120 6623 (by decide +kernel)
        (certifyPower 23 3120 15601 6623 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 23 15601
        ((15601 - 1) / ((13, 1) : ℕ × ℕ).1) 1200 14312 (by decide +kernel)
        (certifyPower 23 1200 15601 14312 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_261597569 : Nat.Prime 261597569 := by
  refine primeFromFactors 261597569 3 [(2, 7), (131, 1), (15601, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 261597569 (261597569 - 1) 261597568 1 (by decide +kernel)
      (certifyPower 3 261597568 261597569 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 261597569
        ((261597569 - 1) / ((2, 7) : ℕ × ℕ).1) 130798784 261597568 (by decide +kernel)
        (certifyPower 3 130798784 261597569 261597568 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 261597569
        ((261597569 - 1) / ((131, 1) : ℕ × ℕ).1) 1996928 73324368 (by decide +kernel)
        (certifyPower 3 1996928 261597569 73324368 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 261597569
        ((261597569 - 1) / ((15601, 1) : ℕ × ℕ).1) 16768 190298256 (by decide +kernel)
        (certifyPower 3 16768 261597569 190298256 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_131
    · exact prime_15601

set_option maxRecDepth 10000 in
private theorem prime_311 : Nat.Prime 311 := by
  refine primeFromFactors 311 17 [(2, 1), (5, 1), (31, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 17 311 (311 - 1) 310 1 (by decide +kernel)
      (certifyPower 17 310 311 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 17 311
        ((311 - 1) / ((2, 1) : ℕ × ℕ).1) 155 310 (by decide +kernel)
        (certifyPower 17 155 311 310 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 17 311
        ((311 - 1) / ((5, 1) : ℕ × ℕ).1) 62 36 (by decide +kernel)
        (certifyPower 17 62 311 36 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 17 311
        ((311 - 1) / ((31, 1) : ℕ × ℕ).1) 10 260 (by decide +kernel)
        (certifyPower 17 10 311 260 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_31

set_option maxRecDepth 10000 in
private theorem prime_113 : Nat.Prime 113 := by
  refine primeFromFactors 113 3 [(2, 4), (7, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 113 (113 - 1) 112 1 (by decide +kernel)
      (certifyPower 3 112 113 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 3 113
        ((113 - 1) / ((2, 4) : ℕ × ℕ).1) 56 112 (by decide +kernel)
        (certifyPower 3 56 113 112 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 113
        ((113 - 1) / ((7, 1) : ℕ × ℕ).1) 16 49 (by decide +kernel)
        (certifyPower 3 16 113 49 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_487 : Nat.Prime 487 := by
  refine primeFromFactors 487 3 [(2, 1), (3, 5)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 487 (487 - 1) 486 1 (by decide +kernel)
      (certifyPower 3 486 487 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 3 487
        ((487 - 1) / ((2, 1) : ℕ × ℕ).1) 243 486 (by decide +kernel)
        (certifyPower 3 243 487 486 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 487
        ((487 - 1) / ((3, 5) : ℕ × ℕ).1) 162 232 (by decide +kernel)
        (certifyPower 3 162 487 232 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_3

set_option maxRecDepth 10000 in
private theorem prime_110063 : Nat.Prime 110063 := by
  refine primeFromFactors 110063 5 [(2, 1), (113, 1), (487, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 110063 (110063 - 1) 110062 1 (by decide +kernel)
      (certifyPower 5 110062 110063 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 110063
        ((110063 - 1) / ((2, 1) : ℕ × ℕ).1) 55031 110062 (by decide +kernel)
        (certifyPower 5 55031 110063 110062 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 110063
        ((110063 - 1) / ((113, 1) : ℕ × ℕ).1) 974 103382 (by decide +kernel)
        (certifyPower 5 974 110063 103382 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 110063
        ((110063 - 1) / ((487, 1) : ℕ × ℕ).1) 226 51607 (by decide +kernel)
        (certifyPower 5 226 110063 51607 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_113
    · exact prime_487

set_option maxRecDepth 10000 in
private theorem prime_7530510461 : Nat.Prime 7530510461 := by
  refine primeFromFactors 7530510461 2 [(2, 2), (5, 1), (11, 1), (311, 1), (110063, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 7530510461 (7530510461 - 1) 7530510460 1 (by decide +kernel)
      (certifyPower 2 7530510460 7530510461 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 7530510461
        ((7530510461 - 1) / ((2, 2) : ℕ × ℕ).1) 3765255230 7530510460 (by decide +kernel)
        (certifyPower 2 3765255230 7530510461 7530510460 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 7530510461
        ((7530510461 - 1) / ((5, 1) : ℕ × ℕ).1) 1506102092 4573579388 (by decide +kernel)
        (certifyPower 2 1506102092 7530510461 4573579388 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 7530510461
        ((7530510461 - 1) / ((11, 1) : ℕ × ℕ).1) 684591860 1352315188 (by decide +kernel)
        (certifyPower 2 684591860 7530510461 1352315188 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 7530510461
        ((7530510461 - 1) / ((311, 1) : ℕ × ℕ).1) 24213860 1494323215 (by decide +kernel)
        (certifyPower 2 24213860 7530510461 1494323215 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 7530510461
        ((7530510461 - 1) / ((110063, 1) : ℕ × ℕ).1) 68420 5374219243 (by decide +kernel)
        (certifyPower 2 68420 7530510461 5374219243 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_311
    · exact prime_110063

set_option maxRecDepth 10000 in
private theorem prime_4307451983693 : Nat.Prime 4307451983693 := by
  refine primeFromFactors 4307451983693 2 [(2, 2), (11, 1), (13, 1), (7530510461, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 4307451983693 (4307451983693 - 1) 4307451983692 1 (by decide +kernel)
      (certifyPower 2 4307451983692 4307451983693 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 4307451983693
        ((4307451983693 - 1) / ((2, 2) : ℕ × ℕ).1) 2153725991846 4307451983692 (by decide +kernel)
        (certifyPower 2 2153725991846 4307451983693 4307451983692 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 4307451983693
        ((4307451983693 - 1) / ((11, 1) : ℕ × ℕ).1) 391586543972 1772968967354 (by decide +kernel)
        (certifyPower 2 391586543972 4307451983693 1772968967354 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 4307451983693
        ((4307451983693 - 1) / ((13, 1) : ℕ × ℕ).1) 331342460284 975696380658 (by decide +kernel)
        (certifyPower 2 331342460284 4307451983693 975696380658 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 4307451983693
        ((4307451983693 - 1) / ((7530510461, 1) : ℕ × ℕ).1) 572 303365406142 (by decide +kernel)
        (certifyPower 2 572 4307451983693 303365406142 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_13
    · exact prime_7530510461

set_option maxRecDepth 10000 in
private theorem prime_105920982946721745577799 : Nat.Prime 105920982946721745577799 := by
  refine primeFromFactors 105920982946721745577799 13 [(2, 1), (47, 1), (261597569, 1), (4307451983693, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 13 105920982946721745577799 (105920982946721745577799 - 1) 105920982946721745577798 1 (by decide +kernel)
      (certifyPower 13 105920982946721745577798 105920982946721745577799 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 13 105920982946721745577799
        ((105920982946721745577799 - 1) / ((2, 1) : ℕ × ℕ).1) 52960491473360872788899 105920982946721745577798 (by decide +kernel)
        (certifyPower 13 52960491473360872788899 105920982946721745577799 105920982946721745577798 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 13 105920982946721745577799
        ((105920982946721745577799 - 1) / ((47, 1) : ℕ × ℕ).1) 2253637935036632884634 22103541942258538079929 (by decide +kernel)
        (certifyPower 13 2253637935036632884634 105920982946721745577799 22103541942258538079929 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 13 105920982946721745577799
        ((105920982946721745577799 - 1) / ((261597569, 1) : ℕ × ℕ).1) 404900486467142 94142424489425744594346 (by decide +kernel)
        (certifyPower 13 404900486467142 105920982946721745577799 94142424489425744594346 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 13 105920982946721745577799
        ((105920982946721745577799 - 1) / ((4307451983693, 1) : ℕ × ℕ).1) 24590171486 21190707667409309356799 (by decide +kernel)
        (certifyPower 13 24590171486 105920982946721745577799 21190707667409309356799 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_47
    · exact prime_261597569
    · exact prime_4307451983693

set_option maxRecDepth 10000 in
private theorem prime_1111111111111111111111111511 : Nat.Prime 1111111111111111111111111511 := by
  refine primeFromFactors 1111111111111111111111111511 11 [(2, 1), (5, 1), (1049, 1), (105920982946721745577799, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 11 1111111111111111111111111511 (1111111111111111111111111511 - 1) 1111111111111111111111111510 1 (by decide +kernel)
      (certifyPower 11 1111111111111111111111111510 1111111111111111111111111511 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 11 1111111111111111111111111511
        ((1111111111111111111111111511 - 1) / ((2, 1) : ℕ × ℕ).1) 555555555555555555555555755 1111111111111111111111111510 (by decide +kernel)
        (certifyPower 11 555555555555555555555555755 1111111111111111111111111511 1111111111111111111111111510 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 1111111111111111111111111511
        ((1111111111111111111111111511 - 1) / ((5, 1) : ℕ × ℕ).1) 222222222222222222222222302 424702593600629781188853743 (by decide +kernel)
        (certifyPower 11 222222222222222222222222302 1111111111111111111111111511 424702593600629781188853743 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 1111111111111111111111111511
        ((1111111111111111111111111511 - 1) / ((1049, 1) : ℕ × ℕ).1) 1059209829467217455777990 31078385044647445733764521 (by decide +kernel)
        (certifyPower 11 1059209829467217455777990 1111111111111111111111111511 31078385044647445733764521 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 1111111111111111111111111511
        ((1111111111111111111111111511 - 1) / ((105920982946721745577799, 1) : ℕ × ℕ).1) 10490 1102536450513819652950412776 (by decide +kernel)
        (certifyPower 11 10490 1111111111111111111111111511 1102536450513819652950412776 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_1049
    · exact prime_105920982946721745577799

set_option maxRecDepth 10000 in
private theorem prime_1567 : Nat.Prime 1567 := by
  refine primeFromFactors 1567 3 [(2, 1), (3, 3), (29, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 1567 (1567 - 1) 1566 1 (by decide +kernel)
      (certifyPower 3 1566 1567 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 1567
        ((1567 - 1) / ((2, 1) : ℕ × ℕ).1) 783 1566 (by decide +kernel)
        (certifyPower 3 783 1567 1566 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1567
        ((1567 - 1) / ((3, 3) : ℕ × ℕ).1) 522 535 (by decide +kernel)
        (certifyPower 3 522 1567 535 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 1567
        ((1567 - 1) / ((29, 1) : ℕ × ℕ).1) 54 617 (by decide +kernel)
        (certifyPower 3 54 1567 617 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_29

set_option maxRecDepth 10000 in
private theorem prime_12094507153 : Nat.Prime 12094507153 := by
  refine primeFromFactors 12094507153 5 [(2, 4), (3, 2), (7, 1), (13, 1), (19, 1), (31, 1), (1567, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 12094507153 (12094507153 - 1) 12094507152 1 (by decide +kernel)
      (certifyPower 5 12094507152 12094507153 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 12094507153
        ((12094507153 - 1) / ((2, 4) : ℕ × ℕ).1) 6047253576 12094507152 (by decide +kernel)
        (certifyPower 5 6047253576 12094507153 12094507152 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 12094507153
        ((12094507153 - 1) / ((3, 2) : ℕ × ℕ).1) 4031502384 11615938064 (by decide +kernel)
        (certifyPower 5 4031502384 12094507153 11615938064 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 12094507153
        ((12094507153 - 1) / ((7, 1) : ℕ × ℕ).1) 1727786736 4224678471 (by decide +kernel)
        (certifyPower 5 1727786736 12094507153 4224678471 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 12094507153
        ((12094507153 - 1) / ((13, 1) : ℕ × ℕ).1) 930346704 10683438773 (by decide +kernel)
        (certifyPower 5 930346704 12094507153 10683438773 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 12094507153
        ((12094507153 - 1) / ((19, 1) : ℕ × ℕ).1) 636553008 7954633042 (by decide +kernel)
        (certifyPower 5 636553008 12094507153 7954633042 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 12094507153
        ((12094507153 - 1) / ((31, 1) : ℕ × ℕ).1) 390145392 3394004385 (by decide +kernel)
        (certifyPower 5 390145392 12094507153 3394004385 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 12094507153
        ((12094507153 - 1) / ((1567, 1) : ℕ × ℕ).1) 7718256 8770956105 (by decide +kernel)
        (certifyPower 5 7718256 12094507153 8770956105 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_19
    · exact prime_31
    · exact prime_1567

private theorem prime_53 : Nat.Prime 53 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_2741 : Nat.Prime 2741 := by
  refine primeFromFactors 2741 2 [(2, 2), (5, 1), (137, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 2741 (2741 - 1) 2740 1 (by decide +kernel)
      (certifyPower 2 2740 2741 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 2741
        ((2741 - 1) / ((2, 2) : ℕ × ℕ).1) 1370 2740 (by decide +kernel)
        (certifyPower 2 1370 2741 2740 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 2741
        ((2741 - 1) / ((5, 1) : ℕ × ℕ).1) 548 1775 (by decide +kernel)
        (certifyPower 2 548 2741 1775 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 2741
        ((2741 - 1) / ((137, 1) : ℕ × ℕ).1) 20 1514 (by decide +kernel)
        (certifyPower 2 20 2741 1514 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_137

set_option maxRecDepth 10000 in
private theorem prime_227 : Nat.Prime 227 := by
  refine primeFromFactors 227 2 [(2, 1), (113, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 227 (227 - 1) 226 1 (by decide +kernel)
      (certifyPower 2 226 227 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 2 227
        ((227 - 1) / ((2, 1) : ℕ × ℕ).1) 113 226 (by decide +kernel)
        (certifyPower 2 113 227 226 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 227
        ((227 - 1) / ((113, 1) : ℕ × ℕ).1) 2 4 (by decide +kernel)
        (certifyPower 2 2 227 4 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_113

set_option maxRecDepth 10000 in
private theorem prime_1873 : Nat.Prime 1873 := by
  refine primeFromFactors 1873 10 [(2, 4), (3, 2), (13, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 10 1873 (1873 - 1) 1872 1 (by decide +kernel)
      (certifyPower 10 1872 1873 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 10 1873
        ((1873 - 1) / ((2, 4) : ℕ × ℕ).1) 936 1872 (by decide +kernel)
        (certifyPower 10 936 1873 1872 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 10 1873
        ((1873 - 1) / ((3, 2) : ℕ × ℕ).1) 624 114 (by decide +kernel)
        (certifyPower 10 624 1873 114 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 10 1873
        ((1873 - 1) / ((13, 1) : ℕ × ℕ).1) 144 917 (by decide +kernel)
        (certifyPower 10 144 1873 917 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_77384869 : Nat.Prime 77384869 := by
  refine primeFromFactors 77384869 2 [(2, 2), (3, 1), (11, 1), (313, 1), (1873, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 77384869 (77384869 - 1) 77384868 1 (by decide +kernel)
      (certifyPower 2 77384868 77384869 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 77384869
        ((77384869 - 1) / ((2, 2) : ℕ × ℕ).1) 38692434 77384868 (by decide +kernel)
        (certifyPower 2 38692434 77384869 77384868 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 77384869
        ((77384869 - 1) / ((3, 1) : ℕ × ℕ).1) 25794956 72518865 (by decide +kernel)
        (certifyPower 2 25794956 77384869 72518865 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 77384869
        ((77384869 - 1) / ((11, 1) : ℕ × ℕ).1) 7034988 24300189 (by decide +kernel)
        (certifyPower 2 7034988 77384869 24300189 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 77384869
        ((77384869 - 1) / ((313, 1) : ℕ × ℕ).1) 247236 3715548 (by decide +kernel)
        (certifyPower 2 247236 77384869 3715548 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 77384869
        ((77384869 - 1) / ((1873, 1) : ℕ × ℕ).1) 41316 18898276 (by decide +kernel)
        (certifyPower 2 41316 77384869 18898276 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_313
    · exact prime_1873

set_option maxRecDepth 10000 in
private theorem prime_35132730527 : Nat.Prime 35132730527 := by
  refine primeFromFactors 35132730527 5 [(2, 1), (227, 1), (77384869, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 35132730527 (35132730527 - 1) 35132730526 1 (by decide +kernel)
      (certifyPower 5 35132730526 35132730527 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 35132730527
        ((35132730527 - 1) / ((2, 1) : ℕ × ℕ).1) 17566365263 35132730526 (by decide +kernel)
        (certifyPower 5 17566365263 35132730527 35132730526 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 35132730527
        ((35132730527 - 1) / ((227, 1) : ℕ × ℕ).1) 154769738 11577110237 (by decide +kernel)
        (certifyPower 5 154769738 35132730527 11577110237 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 35132730527
        ((35132730527 - 1) / ((77384869, 1) : ℕ × ℕ).1) 454 28344798066 (by decide +kernel)
        (certifyPower 5 454 35132730527 28344798066 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_2
    · exact prime_227
    · exact prime_77384869

set_option maxRecDepth 10000 in
private theorem prime_10207674323697743 : Nat.Prime 10207674323697743 := by
  refine primeFromFactors 10207674323697743 5 [(2, 1), (53, 1), (2741, 1), (35132730527, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 10207674323697743 (10207674323697743 - 1) 10207674323697742 1 (by decide +kernel)
      (certifyPower 5 10207674323697742 10207674323697743 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 10207674323697743
        ((10207674323697743 - 1) / ((2, 1) : ℕ × ℕ).1) 5103837161848871 10207674323697742 (by decide +kernel)
        (certifyPower 5 5103837161848871 10207674323697743 10207674323697742 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 10207674323697743
        ((10207674323697743 - 1) / ((53, 1) : ℕ × ℕ).1) 192597628749014 3637281691087251 (by decide +kernel)
        (certifyPower 5 192597628749014 10207674323697743 3637281691087251 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 10207674323697743
        ((10207674323697743 - 1) / ((2741, 1) : ℕ × ℕ).1) 3724069435862 9395913961860477 (by decide +kernel)
        (certifyPower 5 3724069435862 10207674323697743 9395913961860477 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 10207674323697743
        ((10207674323697743 - 1) / ((35132730527, 1) : ℕ × ℕ).1) 290546 8708119080622419 (by decide +kernel)
        (certifyPower 5 290546 10207674323697743 8708119080622419 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_53
    · exact prime_2741
    · exact prime_35132730527

set_option maxRecDepth 10000 in
private theorem prime_11111111111111111111111011111 : Nat.Prime 11111111111111111111111011111 := by
  refine primeFromFactors 11111111111111111111111011111 6 [(2, 1), (3, 2), (5, 1), (12094507153, 1), (10207674323697743, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 6 11111111111111111111111011111 (11111111111111111111111011111 - 1) 11111111111111111111111011110 1 (by decide +kernel)
      (certifyPower 6 11111111111111111111111011110 11111111111111111111111011111 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 6 11111111111111111111111011111
        ((11111111111111111111111011111 - 1) / ((2, 1) : ℕ × ℕ).1) 5555555555555555555555505555 11111111111111111111111011110 (by decide +kernel)
        (certifyPower 6 5555555555555555555555505555 11111111111111111111111011111 11111111111111111111111011110 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 11111111111111111111111011111
        ((11111111111111111111111011111 - 1) / ((3, 2) : ℕ × ℕ).1) 3703703703703703703703670370 920210403784806337241981315 (by decide +kernel)
        (certifyPower 6 3703703703703703703703670370 11111111111111111111111011111 920210403784806337241981315 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 11111111111111111111111011111
        ((11111111111111111111111011111 - 1) / ((5, 1) : ℕ × ℕ).1) 2222222222222222222222202222 3183178645429101591969993643 (by decide +kernel)
        (certifyPower 6 2222222222222222222222202222 11111111111111111111111011111 3183178645429101591969993643 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 11111111111111111111111011111
        ((11111111111111111111111011111 - 1) / ((12094507153, 1) : ℕ × ℕ).1) 918690689132796870 4031102070858702233625383556 (by decide +kernel)
        (certifyPower 6 918690689132796870 11111111111111111111111011111 4031102070858702233625383556 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 11111111111111111111111011111
        ((11111111111111111111111011111 - 1) / ((10207674323697743, 1) : ℕ × ℕ).1) 1088505643770 2249413315789515883793755839 (by decide +kernel)
        (certifyPower 6 1088505643770 11111111111111111111111011111 2249413315789515883793755839 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_12094507153
    · exact prime_10207674323697743

set_option maxRecDepth 10000 in
private theorem prime_463 : Nat.Prime 463 := by
  refine primeFromFactors 463 3 [(2, 1), (3, 1), (7, 1), (11, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 463 (463 - 1) 462 1 (by decide +kernel)
      (certifyPower 3 462 463 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 463
        ((463 - 1) / ((2, 1) : ℕ × ℕ).1) 231 462 (by decide +kernel)
        (certifyPower 3 231 463 462 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 463
        ((463 - 1) / ((3, 1) : ℕ × ℕ).1) 154 21 (by decide +kernel)
        (certifyPower 3 154 463 21 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 463
        ((463 - 1) / ((7, 1) : ℕ × ℕ).1) 66 412 (by decide +kernel)
        (certifyPower 3 66 463 412 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 463
        ((463 - 1) / ((11, 1) : ℕ × ℕ).1) 42 158 (by decide +kernel)
        (certifyPower 3 42 463 158 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11

set_option maxRecDepth 10000 in
private theorem prime_30559 : Nat.Prime 30559 := by
  refine primeFromFactors 30559 7 [(2, 1), (3, 1), (11, 1), (463, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 7 30559 (30559 - 1) 30558 1 (by decide +kernel)
      (certifyPower 7 30558 30559 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 7 30559
        ((30559 - 1) / ((2, 1) : ℕ × ℕ).1) 15279 30558 (by decide +kernel)
        (certifyPower 7 15279 30559 30558 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 30559
        ((30559 - 1) / ((3, 1) : ℕ × ℕ).1) 10186 10340 (by decide +kernel)
        (certifyPower 7 10186 30559 10340 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 30559
        ((30559 - 1) / ((11, 1) : ℕ × ℕ).1) 2778 15488 (by decide +kernel)
        (certifyPower 7 2778 30559 15488 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 7 30559
        ((30559 - 1) / ((463, 1) : ℕ × ℕ).1) 66 3399 (by decide +kernel)
        (certifyPower 7 66 30559 3399 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_463

set_option maxRecDepth 10000 in
private theorem prime_3301 : Nat.Prime 3301 := by
  refine primeFromFactors 3301 6 [(2, 2), (3, 1), (5, 2), (11, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 6 3301 (3301 - 1) 3300 1 (by decide +kernel)
      (certifyPower 6 3300 3301 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 6 3301
        ((3301 - 1) / ((2, 2) : ℕ × ℕ).1) 1650 3300 (by decide +kernel)
        (certifyPower 6 1650 3301 3300 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 3301
        ((3301 - 1) / ((3, 1) : ℕ × ℕ).1) 1100 1726 (by decide +kernel)
        (certifyPower 6 1100 3301 1726 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 3301
        ((3301 - 1) / ((5, 2) : ℕ × ℕ).1) 660 3217 (by decide +kernel)
        (certifyPower 6 660 3301 3217 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 6 3301
        ((3301 - 1) / ((11, 1) : ℕ × ℕ).1) 300 2906 (by decide +kernel)
        (certifyPower 6 300 3301 2906 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11

set_option maxRecDepth 10000 in
private theorem prime_26183 : Nat.Prime 26183 := by
  refine primeFromFactors 26183 5 [(2, 1), (13, 1), (19, 1), (53, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 5 26183 (26183 - 1) 26182 1 (by decide +kernel)
      (certifyPower 5 26182 26183 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 5 26183
        ((26183 - 1) / ((2, 1) : ℕ × ℕ).1) 13091 26182 (by decide +kernel)
        (certifyPower 5 13091 26183 26182 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 26183
        ((26183 - 1) / ((13, 1) : ℕ × ℕ).1) 2014 1540 (by decide +kernel)
        (certifyPower 5 2014 26183 1540 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 26183
        ((26183 - 1) / ((19, 1) : ℕ × ℕ).1) 1378 6553 (by decide +kernel)
        (certifyPower 5 1378 26183 6553 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 5 26183
        ((26183 - 1) / ((53, 1) : ℕ × ℕ).1) 494 18854 (by decide +kernel)
        (certifyPower 5 494 26183 18854 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_19
    · exact prime_53

set_option maxRecDepth 10000 in
private theorem prime_2880131 : Nat.Prime 2880131 := by
  refine primeFromFactors 2880131 2 [(2, 1), (5, 1), (11, 1), (26183, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 2880131 (2880131 - 1) 2880130 1 (by decide +kernel)
      (certifyPower 2 2880130 2880131 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 2 2880131
        ((2880131 - 1) / ((2, 1) : ℕ × ℕ).1) 1440065 2880130 (by decide +kernel)
        (certifyPower 2 1440065 2880131 2880130 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 2880131
        ((2880131 - 1) / ((5, 1) : ℕ × ℕ).1) 576026 2306697 (by decide +kernel)
        (certifyPower 2 576026 2880131 2306697 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 2880131
        ((2880131 - 1) / ((11, 1) : ℕ × ℕ).1) 261830 711328 (by decide +kernel)
        (certifyPower 2 261830 2880131 711328 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 2880131
        ((2880131 - 1) / ((26183, 1) : ℕ × ℕ).1) 110 460355 (by decide +kernel)
        (certifyPower 2 110 2880131 460355 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_26183

set_option maxRecDepth 10000 in
private theorem prime_107 : Nat.Prime 107 := by
  refine primeFromFactors 107 2 [(2, 1), (53, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 2 107 (107 - 1) 106 1 (by decide +kernel)
      (certifyPower 2 106 107 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 2 107
        ((107 - 1) / ((2, 1) : ℕ × ℕ).1) 53 106 (by decide +kernel)
        (certifyPower 2 53 107 106 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 2 107
        ((107 - 1) / ((53, 1) : ℕ × ℕ).1) 2 4 (by decide +kernel)
        (certifyPower 2 2 107 4 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_53

set_option maxRecDepth 10000 in
private theorem prime_649063 : Nat.Prime 649063 := by
  refine primeFromFactors 649063 3 [(2, 1), (3, 2), (107, 1), (337, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 649063 (649063 - 1) 649062 1 (by decide +kernel)
      (certifyPower 3 649062 649063 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 649063
        ((649063 - 1) / ((2, 1) : ℕ × ℕ).1) 324531 649062 (by decide +kernel)
        (certifyPower 3 324531 649063 649062 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 649063
        ((649063 - 1) / ((3, 2) : ℕ × ℕ).1) 216354 448917 (by decide +kernel)
        (certifyPower 3 216354 649063 448917 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 649063
        ((649063 - 1) / ((107, 1) : ℕ × ℕ).1) 6066 525346 (by decide +kernel)
        (certifyPower 3 6066 649063 525346 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 649063
        ((649063 - 1) / ((337, 1) : ℕ × ℕ).1) 1926 63520 (by decide +kernel)
        (certifyPower 3 1926 649063 63520 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_107
    · exact prime_337

set_option maxRecDepth 10000 in
private theorem prime_41540033 : Nat.Prime 41540033 := by
  refine primeFromFactors 41540033 3 [(2, 6), (649063, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 41540033 (41540033 - 1) 41540032 1 (by decide +kernel)
      (certifyPower 3 41540032 41540033 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact remainderNotOneAtExponent 3 41540033
        ((41540033 - 1) / ((2, 6) : ℕ × ℕ).1) 20770016 41540032 (by decide +kernel)
        (certifyPower 3 20770016 41540033 41540032 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 41540033
        ((41540033 - 1) / ((649063, 1) : ℕ × ℕ).1) 64 35064484 (by decide +kernel)
        (certifyPower 3 64 41540033 35064484 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime_2
    · exact prime_649063

set_option maxRecDepth 10000 in
private theorem prime_227639380841 : Nat.Prime 227639380841 := by
  refine primeFromFactors 227639380841 3 [(2, 3), (5, 1), (137, 1), (41540033, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 3 227639380841 (227639380841 - 1) 227639380840 1 (by decide +kernel)
      (certifyPower 3 227639380840 227639380841 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 3 227639380841
        ((227639380841 - 1) / ((2, 3) : ℕ × ℕ).1) 113819690420 227639380840 (by decide +kernel)
        (certifyPower 3 113819690420 227639380841 227639380840 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 227639380841
        ((227639380841 - 1) / ((5, 1) : ℕ × ℕ).1) 45527876168 143489271697 (by decide +kernel)
        (certifyPower 3 45527876168 227639380841 143489271697 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 227639380841
        ((227639380841 - 1) / ((137, 1) : ℕ × ℕ).1) 1661601320 99928164607 (by decide +kernel)
        (certifyPower 3 1661601320 227639380841 99928164607 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 3 227639380841
        ((227639380841 - 1) / ((41540033, 1) : ℕ × ℕ).1) 5480 67218581672 (by decide +kernel)
        (certifyPower 3 5480 227639380841 67218581672 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_137
    · exact prime_41540033

set_option maxRecDepth 10000 in
private theorem prime_363592104162803465791129 : Nat.Prime 363592104162803465791129 := by
  refine primeFromFactors 363592104162803465791129 11 [(2, 3), (3, 1), (7, 1), (3301, 1), (2880131, 1), (227639380841, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 11 363592104162803465791129 (363592104162803465791129 - 1) 363592104162803465791128 1 (by decide +kernel)
      (certifyPower 11 363592104162803465791128 363592104162803465791129 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 11 363592104162803465791129
        ((363592104162803465791129 - 1) / ((2, 3) : ℕ × ℕ).1) 181796052081401732895564 363592104162803465791128 (by decide +kernel)
        (certifyPower 11 181796052081401732895564 363592104162803465791129 363592104162803465791128 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 363592104162803465791129
        ((363592104162803465791129 - 1) / ((3, 1) : ℕ × ℕ).1) 121197368054267821930376 51153727748244674602103 (by decide +kernel)
        (certifyPower 11 121197368054267821930376 363592104162803465791129 51153727748244674602103 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 363592104162803465791129
        ((363592104162803465791129 - 1) / ((7, 1) : ℕ × ℕ).1) 51941729166114780827304 197141746360461113615982 (by decide +kernel)
        (certifyPower 11 51941729166114780827304 363592104162803465791129 197141746360461113615982 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 363592104162803465791129
        ((363592104162803465791129 - 1) / ((3301, 1) : ℕ × ℕ).1) 110146047913602988728 27661582986577946858877 (by decide +kernel)
        (certifyPower 11 110146047913602988728 363592104162803465791129 27661582986577946858877 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 363592104162803465791129
        ((363592104162803465791129 - 1) / ((2880131, 1) : ℕ × ℕ).1) 126241516154231688 81260868971777066914411 (by decide +kernel)
        (certifyPower 11 126241516154231688 363592104162803465791129 81260868971777066914411 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 11 363592104162803465791129
        ((363592104162803465791129 - 1) / ((227639380841, 1) : ℕ × ℕ).1) 1597228488408 249567918841612206716458 (by decide +kernel)
        (certifyPower 11 1597228488408 363592104162803465791129 249567918841612206716458 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_3301
    · exact prime_2880131
    · exact prime_227639380841

set_option maxRecDepth 10000 in
private theorem prime_111110111111111111111111111111 : Nat.Prime 111110111111111111111111111111 := by
  refine primeFromFactors 111110111111111111111111111111 29 [(2, 1), (5, 1), (30559, 1), (363592104162803465791129, 1)] (by decide +kernel) ?_ ?_ (by decide) ?_
  · exact remainderAtExponent 29 111110111111111111111111111111 (111110111111111111111111111111 - 1) 111110111111111111111111111110 1 (by decide +kernel)
      (certifyPower 29 111110111111111111111111111110 111110111111111111111111111111 1 (by decide +kernel) (by decide +kernel))
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact remainderNotOneAtExponent 29 111110111111111111111111111111
        ((111110111111111111111111111111 - 1) / ((2, 1) : ℕ × ℕ).1) 55555055555555555555555555555 111110111111111111111111111110 (by decide +kernel)
        (certifyPower 29 55555055555555555555555555555 111110111111111111111111111111 111110111111111111111111111110 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 29 111110111111111111111111111111
        ((111110111111111111111111111111 - 1) / ((5, 1) : ℕ × ℕ).1) 22222022222222222222222222222 36212882541029868525704031299 (by decide +kernel)
        (certifyPower 29 22222022222222222222222222222 111110111111111111111111111111 36212882541029868525704031299 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 29 111110111111111111111111111111
        ((111110111111111111111111111111 - 1) / ((30559, 1) : ℕ × ℕ).1) 3635921041628034657911290 92172032058186645126750487522 (by decide +kernel)
        (certifyPower 29 3635921041628034657911290 111110111111111111111111111111 92172032058186645126750487522 (by decide +kernel) (by decide +kernel)) (by decide)
    · exact remainderNotOneAtExponent 29 111110111111111111111111111111
        ((111110111111111111111111111111 - 1) / ((363592104162803465791129, 1) : ℕ × ℕ).1) 305590 79657658829232742123092793485 (by decide +kernel)
        (certifyPower 29 305590 111110111111111111111111111111 79657658829232742123092793485 (by decide +kernel) (by decide +kernel)) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_30559
    · exact prime_363592104162803465791129

private theorem smallWitness (n : ℕ) (hn : 1 ≤ n) (hcap : n ≤ 30) :
    ∃ p : ℕ, IsCandidate n p ∧ p < 12 * 10 ^ (n - 2) := by
  interval_cases n
  · exact ⟨2, ⟨prime_2, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨11, ⟨prime_11, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨101, ⟨prime_101, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨1117, ⟨prime_1117, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨10111, ⟨prime_10111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨101111, ⟨prime_101111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨1111151, ⟨prime_1111151, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨11110111, ⟨prime_11110111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨101111111, ⟨prime_101111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨1111111121, ⟨prime_1111111121, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨11111111113, ⟨prime_11111111113, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨101111111111, ⟨prime_101111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨1111111118111, ⟨prime_1111111118111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨11111111111411, ⟨prime_11111111111411, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨111111111116111, ⟨prime_111111111116111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨1111111111111181, ⟨prime_1111111111111181, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨11111111101111111, ⟨prime_11111111101111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨101111111111111111, ⟨prime_101111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨1111111111111111111, ⟨prime_1111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨11011111111111111111, ⟨prime_11011111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨111111111111111119111, ⟨prime_111111111111111119111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨1111111111111111111511, ⟨prime_1111111111111111111511, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨11111111111111111111111, ⟨prime_11111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨111011111111111111111111, ⟨prime_111011111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨1111111111111111111118111, ⟨prime_1111111111111111111118111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨11111111111101111111111111, ⟨prime_11111111111101111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨111111111111111111111111191, ⟨prime_111111111111111111111111191, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨1111111111111111111111111511, ⟨prime_1111111111111111111111111511, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨11111111111111111111111011111, ⟨prime_11111111111111111111111011111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨111110111111111111111111111111, ⟨prime_111110111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩

theorem computed : OMA.R_oeis_a241100_R1_H1_R1.H1 := by
  intro n hn hcap
  obtain ⟨w, hw, hsmall⟩ := smallWitness n hn hcap
  exact least_of_witness hn hw hsmall

end A241100Finite

theorem OMA.solution : OMA.R_oeis_a241100_R1_H1_R1.H1 := A241100Finite.computed
