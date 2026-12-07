import OMAReductions.R_oeis_a241100_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.IntervalCases

/- The digit comparison and Lucas certificate construction follow the earlier
   Interne52105110 certificate for oeis-a241100.R1.H1.R1.H1 (1 to 30 digits). -/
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

private def residue (a e m : ℕ) := chunkRemainder a m (1 % m) (powerBits e)

private theorem residue_eq (a e m : ℕ) (h : chunkExponent 0 (powerBits e) = e) :
    a ^ e % m = residue a e m := by
  exact certifyPower a e m _ h rfl

private theorem primeFromData (p a : ℕ) (fs : List (ℕ × ℕ))
    (hprod : (fs.map (fun qk => qk.1 ^ qk.2)).prod = p - 1)
    (hbits : chunkExponent 0 (powerBits (p - 1)) = p - 1)
    (hpow : residue a (p - 1) p = 1)
    (hall : fs.all (fun qk =>
      let e := (p - 1) / qk.1
      decide (chunkExponent 0 (powerBits e) = e ∧ residue a e p ≠ 1)) = true)
    (hp : 1 < p) (hprime : ∀ qk ∈ fs, qk.1.Prime) : p.Prime := by
  refine primeFromFactors p a fs hprod ((residue_eq a _ p hbits).trans hpow) ?_ hp hprime
  intro q hq
  have entry := of_decide_eq_true (List.all_eq_true.mp hall q hq)
  rw [residue_eq a _ p entry.1]
  exact entry.2

private theorem prime_2 : Nat.Prime 2 := by decide +kernel

private theorem prime_5 : Nat.Prime 5 := by decide +kernel

private theorem prime_7 : Nat.Prime 7 := by decide +kernel

private theorem prime_3 : Nat.Prime 3 := by decide +kernel

private theorem prime_17 : Nat.Prime 17 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_919 : Nat.Prime 919 := by
  refine primeFromData 919 7 [(2, 1), (3, 3), (17, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_113 : Nat.Prime 113 := by
  refine primeFromData 113 3 [(2, 4), (7, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_1583 : Nat.Prime 1583 := by
  refine primeFromData 1583 5 [(2, 1), (7, 1), (113, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_113

set_option maxRecDepth 10000 in
private theorem prime_137 : Nat.Prime 137 := by
  refine primeFromData 137 3 [(2, 3), (17, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_17

private theorem prime_61 : Nat.Prime 61 := by decide +kernel

private theorem prime_73 : Nat.Prime 73 := by decide +kernel

private theorem prime_43 : Nat.Prime 43 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_173 : Nat.Prime 173 := by
  refine primeFromData 173 2 [(2, 2), (43, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_43

set_option maxRecDepth 10000 in
private theorem prime_347 : Nat.Prime 347 := by
  refine primeFromData 347 2 [(2, 1), (173, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_173

set_option maxRecDepth 10000 in
private theorem prime_3090383 : Nat.Prime 3090383 := by
  refine primeFromData 3090383 5 [(2, 1), (61, 1), (73, 1), (347, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_61
  · exact prime_73
  · exact prime_347

private theorem prime_19 : Nat.Prime 19 := by decide +kernel

private theorem prime_13 : Nat.Prime 13 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_131 : Nat.Prime 131 := by
  refine primeFromData 131 2 [(2, 1), (5, 1), (13, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_3407 : Nat.Prime 3407 := by
  refine primeFromData 3407 5 [(2, 1), (13, 1), (131, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_131

private theorem prime_11 : Nat.Prime 11 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_9043 : Nat.Prime 9043 := by
  refine primeFromData 9043 3 [(2, 1), (3, 1), (11, 1), (137, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_137

set_option maxRecDepth 10000 in
private theorem prime_379 : Nat.Prime 379 := by
  refine primeFromData 379 2 [(2, 1), (3, 3), (7, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_631 : Nat.Prime 631 := by
  refine primeFromData 631 3 [(2, 1), (3, 2), (5, 1), (7, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_7174471 : Nat.Prime 7174471 := by
  refine primeFromData 7174471 3 [(2, 1), (3, 1), (5, 1), (379, 1), (631, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_379
  · exact prime_631

set_option maxRecDepth 10000 in
private theorem prime_352782826832557717 : Nat.Prime 352782826832557717 := by
  refine primeFromData 352782826832557717 2 [(2, 2), (3, 1), (7, 1), (19, 1), (3407, 1), (9043, 1), (7174471, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_19
  · exact prime_3407
  · exact prime_9043
  · exact prime_7174471

set_option maxRecDepth 10000 in
private theorem prime_2467 : Nat.Prime 2467 := by
  refine primeFromData 2467 2 [(2, 1), (3, 2), (137, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_137

private theorem prime_71 : Nat.Prime 71 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_337 : Nat.Prime 337 := by
  refine primeFromData 337 10 [(2, 4), (3, 1), (7, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_51899 : Nat.Prime 51899 := by
  refine primeFromData 51899 2 [(2, 1), (7, 1), (11, 1), (337, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_11
  · exact prime_337

set_option maxRecDepth 10000 in
private theorem prime_191611109 : Nat.Prime 191611109 := by
  refine primeFromData 191611109 2 [(2, 2), (13, 1), (71, 1), (51899, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_71
  · exact prime_51899

set_option maxRecDepth 10000 in
private theorem prime_945409211807 : Nat.Prime 945409211807 := by
  refine primeFromData 945409211807 5 [(2, 1), (2467, 1), (191611109, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2467
  · exact prime_191611109

set_option maxRecDepth 10000 in
private theorem prime_18908184236141 : Nat.Prime 18908184236141 := by
  refine primeFromData 18908184236141 2 [(2, 2), (5, 1), (945409211807, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_945409211807

set_option maxRecDepth 10000 in
private theorem prime_4537964216673841 : Nat.Prime 4537964216673841 := by
  refine primeFromData 4537964216673841 11 [(2, 4), (3, 1), (5, 1), (18908184236141, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_18908184236141

private theorem prime_37 : Nat.Prime 37 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_149 : Nat.Prime 149 := by
  refine primeFromData 149 2 [(2, 2), (37, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_37

set_option maxRecDepth 10000 in
private theorem prime_2087 : Nat.Prime 2087 := by
  refine primeFromData 2087 5 [(2, 1), (7, 1), (149, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_149

set_option maxRecDepth 10000 in
private theorem prime_125221 : Nat.Prime 125221 := by
  refine primeFromData 125221 2 [(2, 2), (3, 1), (5, 1), (2087, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_2087

set_option maxRecDepth 10000 in
private theorem prime_751327 : Nat.Prime 751327 := by
  refine primeFromData 751327 3 [(2, 1), (3, 1), (125221, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_125221

private theorem prime_23 : Nat.Prime 23 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_139 : Nat.Prime 139 := by
  refine primeFromData 139 2 [(2, 1), (3, 1), (23, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23

set_option maxRecDepth 10000 in
private theorem prime_557 : Nat.Prime 557 := by
  refine primeFromData 557 2 [(2, 2), (139, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_139

private theorem prime_29 : Nat.Prime 29 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_101 : Nat.Prime 101 := by
  refine primeFromData 101 2 [(2, 2), (5, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_607 : Nat.Prime 607 := by
  refine primeFromData 607 3 [(2, 1), (3, 1), (101, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_101

set_option maxRecDepth 10000 in
private theorem prime_105619 : Nat.Prime 105619 := by
  refine primeFromData 105619 3 [(2, 1), (3, 1), (29, 1), (607, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29
  · exact prime_607

set_option maxRecDepth 10000 in
private theorem prime_9294473 : Nat.Prime 9294473 := by
  refine primeFromData 9294473 3 [(2, 3), (11, 1), (105619, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_105619

set_option maxRecDepth 10000 in
private theorem prime_31062128767 : Nat.Prime 31062128767 := by
  refine primeFromData 31062128767 5 [(2, 1), (3, 1), (557, 1), (9294473, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_557
  · exact prime_9294473

set_option maxRecDepth 10000 in
private theorem prime_513431952442723799 : Nat.Prime 513431952442723799 := by
  refine primeFromData 513431952442723799 7 [(2, 1), (11, 1), (751327, 1), (31062128767, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_751327
  · exact prime_31062128767

private theorem prime_67 : Nat.Prime 67 := by decide +kernel

private theorem prime_47 : Nat.Prime 47 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_283 : Nat.Prime 283 := by
  refine primeFromData 283 3 [(2, 1), (3, 1), (47, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_47

set_option maxRecDepth 10000 in
private theorem prime_239 : Nat.Prime 239 := by
  refine primeFromData 239 7 [(2, 1), (7, 1), (17, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_479 : Nat.Prime 479 := by
  refine primeFromData 479 13 [(2, 1), (239, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_239

set_option maxRecDepth 10000 in
private theorem prime_18164639 : Nat.Prime 18164639 := by
  refine primeFromData 18164639 11 [(2, 1), (67, 1), (283, 1), (479, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_67
  · exact prime_283
  · exact prime_479

set_option maxRecDepth 10000 in
private theorem prime_2011 : Nat.Prime 2011 := by
  refine primeFromData 2011 3 [(2, 1), (3, 1), (5, 1), (67, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_67

set_option maxRecDepth 10000 in
private theorem prime_16061 : Nat.Prime 16061 := by
  refine primeFromData 16061 12 [(2, 2), (5, 1), (11, 1), (73, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_73

private theorem prime_89 : Nat.Prime 89 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_25633 : Nat.Prime 25633 := by
  refine primeFromData 25633 5 [(2, 5), (3, 2), (89, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_89

private theorem prime_97 : Nat.Prime 97 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_971 : Nat.Prime 971 := by
  refine primeFromData 971 6 [(2, 1), (5, 1), (97, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_97

set_option maxRecDepth 10000 in
private theorem prime_577 : Nat.Prime 577 := by
  refine primeFromData 577 5 [(2, 6), (3, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_3

set_option maxRecDepth 10000 in
private theorem prime_3463 : Nat.Prime 3463 := by
  refine primeFromData 3463 3 [(2, 1), (3, 1), (577, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_577

set_option maxRecDepth 10000 in
private theorem prime_6032455963 : Nat.Prime 6032455963 := by
  refine primeFromData 6032455963 2 [(2, 1), (3, 1), (13, 1), (23, 1), (971, 1), (3463, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_23
  · exact prime_971
  · exact prime_3463

set_option maxRecDepth 10000 in
private theorem prime_59932100139614699514109 : Nat.Prime 59932100139614699514109 := by
  refine primeFromData 59932100139614699514109 2 [(2, 2), (3, 1), (2011, 1), (16061, 1), (25633, 1), (6032455963, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2011
  · exact prime_16061
  · exact prime_25633
  · exact prime_6032455963

set_option maxRecDepth 10000 in
private theorem prime_39191218687726222167621554099437 : Nat.Prime 39191218687726222167621554099437 := by
  refine primeFromData 39191218687726222167621554099437 2 [(2, 2), (3, 2), (18164639, 1), (59932100139614699514109, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_18164639
  · exact prime_59932100139614699514109

set_option maxRecDepth 10000 in
private theorem prime_109109615240108092277187609324424795112055083858322430282256427431942304668502566874619773449 : Nat.Prime 109109615240108092277187609324424795112055083858322430282256427431942304668502566874619773449 := by
  refine primeFromData 109109615240108092277187609324424795112055083858322430282256427431942304668502566874619773449 3 [(2, 3), (137, 1), (3090383, 1), (352782826832557717, 1), (4537964216673841, 1), (513431952442723799, 1), (39191218687726222167621554099437, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_137
  · exact prime_3090383
  · exact prime_352782826832557717
  · exact prime_4537964216673841
  · exact prime_513431952442723799
  · exact prime_39191218687726222167621554099437

set_option maxRecDepth 10000 in
private theorem prime_11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111117111111 : Nat.Prime 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111117111111 := by
  refine primeFromData 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111117111111 7 [(2, 1), (5, 1), (7, 1), (919, 1), (1583, 1), (109109615240108092277187609324424795112055083858322430282256427431942304668502566874619773449, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_919
  · exact prime_1583
  · exact prime_109109615240108092277187609324424795112055083858322430282256427431942304668502566874619773449

set_option maxRecDepth 10000 in
private theorem prime_461 : Nat.Prime 461 := by
  refine primeFromData 461 2 [(2, 2), (5, 1), (23, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_23

set_option maxRecDepth 10000 in
private theorem prime_2591 : Nat.Prime 2591 := by
  refine primeFromData 2591 7 [(2, 1), (5, 1), (7, 1), (37, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_37

set_option maxRecDepth 10000 in
private theorem prime_11551 : Nat.Prime 11551 := by
  refine primeFromData 11551 7 [(2, 1), (3, 1), (5, 2), (7, 1), (11, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_11

private theorem prime_79 : Nat.Prime 79 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_179 : Nat.Prime 179 := by
  refine primeFromData 179 2 [(2, 1), (89, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_89

set_option maxRecDepth 10000 in
private theorem prime_359 : Nat.Prime 359 := by
  refine primeFromData 359 7 [(2, 1), (179, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_179

set_option maxRecDepth 10000 in
private theorem prime_1753 : Nat.Prime 1753 := by
  refine primeFromData 1753 7 [(2, 3), (3, 1), (73, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_73

set_option maxRecDepth 10000 in
private theorem prime_103 : Nat.Prime 103 := by
  refine primeFromData 103 5 [(2, 1), (3, 1), (17, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17

private theorem prime_53 : Nat.Prime 53 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_107 : Nat.Prime 107 := by
  refine primeFromData 107 2 [(2, 1), (53, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_53

set_option maxRecDepth 10000 in
private theorem prime_2029 : Nat.Prime 2029 := by
  refine primeFromData 2029 2 [(2, 2), (3, 1), (13, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_2647353983 : Nat.Prime 2647353983 := by
  refine primeFromData 2647353983 7 [(2, 1), (7, 1), (13, 1), (67, 1), (107, 1), (2029, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_13
  · exact prime_67
  · exact prime_107
  · exact prime_2029

set_option maxRecDepth 10000 in
private theorem prime_545354920499 : Nat.Prime 545354920499 := by
  refine primeFromData 545354920499 2 [(2, 1), (103, 1), (2647353983, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_103
  · exact prime_2647353983

set_option maxRecDepth 10000 in
private theorem prime_32721295229941 : Nat.Prime 32721295229941 := by
  refine primeFromData 32721295229941 2 [(2, 2), (3, 1), (5, 1), (545354920499, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_545354920499

set_option maxRecDepth 10000 in
private theorem prime_3253598340981346593707 : Nat.Prime 3253598340981346593707 := by
  refine primeFromData 3253598340981346593707 2 [(2, 1), (79, 1), (359, 1), (1753, 1), (32721295229941, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_79
  · exact prime_359
  · exact prime_1753
  · exact prime_32721295229941

set_option maxRecDepth 10000 in
private theorem prime_859 : Nat.Prime 859 := by
  refine primeFromData 859 2 [(2, 1), (3, 1), (11, 1), (13, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_443 : Nat.Prime 443 := by
  refine primeFromData 443 2 [(2, 1), (13, 1), (17, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_887 : Nat.Prime 887 := by
  refine primeFromData 887 5 [(2, 1), (443, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_443

set_option maxRecDepth 10000 in
private theorem prime_2531 : Nat.Prime 2531 := by
  refine primeFromData 2531 2 [(2, 1), (5, 1), (11, 1), (23, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_23

set_option maxRecDepth 10000 in
private theorem prime_20249 : Nat.Prime 20249 := by
  refine primeFromData 20249 3 [(2, 3), (2531, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_2531

set_option maxRecDepth 10000 in
private theorem prime_40499 : Nat.Prime 40499 := by
  refine primeFromData 40499 2 [(2, 1), (20249, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_20249

private theorem prime_31 : Nat.Prime 31 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_25169 : Nat.Prime 25169 := by
  refine primeFromData 25169 3 [(2, 4), (11, 2), (13, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_85675277 : Nat.Prime 85675277 := by
  refine primeFromData 85675277 2 [(2, 2), (23, 1), (37, 1), (25169, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_37
  · exact prime_25169

set_option maxRecDepth 10000 in
private theorem prime_233 : Nat.Prime 233 := by
  refine primeFromData 233 3 [(2, 3), (29, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_29

set_option maxRecDepth 10000 in
private theorem prime_310357 : Nat.Prime 310357 := by
  refine primeFromData 310357 5 [(2, 2), (3, 2), (37, 1), (233, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_37
  · exact prime_233

set_option maxRecDepth 10000 in
private theorem prime_242078461 : Nat.Prime 242078461 := by
  refine primeFromData 242078461 2 [(2, 2), (3, 1), (5, 1), (13, 1), (310357, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_310357

private theorem prime_59 : Nat.Prime 59 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_3541 : Nat.Prime 3541 := by
  refine primeFromData 3541 7 [(2, 2), (3, 1), (5, 1), (59, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_59

set_option maxRecDepth 10000 in
private theorem prime_21247 : Nat.Prime 21247 := by
  refine primeFromData 21247 3 [(2, 1), (3, 1), (3541, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3541

set_option maxRecDepth 10000 in
private theorem prime_194919979 : Nat.Prime 194919979 := by
  refine primeFromData 194919979 7 [(2, 1), (3, 1), (11, 1), (139, 1), (21247, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_139
  · exact prime_21247

set_option maxRecDepth 10000 in
private theorem prime_22220877607 : Nat.Prime 22220877607 := by
  refine primeFromData 22220877607 3 [(2, 1), (3, 1), (19, 1), (194919979, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_194919979

private theorem prime_83 : Nat.Prime 83 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_42829 : Nat.Prime 42829 := by
  refine primeFromData 42829 2 [(2, 2), (3, 1), (43, 1), (83, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_43
  · exact prime_83

set_option maxRecDepth 10000 in
private theorem prime_409 : Nat.Prime 409 := by
  refine primeFromData 409 21 [(2, 3), (3, 1), (17, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_163601 : Nat.Prime 163601 := by
  refine primeFromData 163601 6 [(2, 4), (5, 2), (409, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_409

set_option maxRecDepth 10000 in
private theorem prime_12760879 : Nat.Prime 12760879 := by
  refine primeFromData 12760879 3 [(2, 1), (3, 1), (13, 1), (163601, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_163601

set_option maxRecDepth 10000 in
private theorem prime_280739339 : Nat.Prime 280739339 := by
  refine primeFromData 280739339 2 [(2, 1), (11, 1), (12760879, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_12760879

set_option maxRecDepth 10000 in
private theorem prime_98561 : Nat.Prime 98561 := by
  refine primeFromData 98561 3 [(2, 8), (5, 1), (7, 1), (11, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_11

set_option maxRecDepth 10000 in
private theorem prime_2370392051 : Nat.Prime 2370392051 := by
  refine primeFromData 2370392051 2 [(2, 1), (5, 2), (13, 1), (37, 1), (98561, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_37
  · exact prime_98561

set_option maxRecDepth 10000 in
private theorem prime_71111761531 : Nat.Prime 71111761531 := by
  refine primeFromData 71111761531 3 [(2, 1), (3, 1), (5, 1), (2370392051, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_2370392051

set_option maxRecDepth 10000 in
private theorem prime_39927737854677136019 : Nat.Prime 39927737854677136019 := by
  refine primeFromData 39927737854677136019 2 [(2, 1), (280739339, 1), (71111761531, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_280739339
  · exact prime_71111761531

set_option maxRecDepth 10000 in
private theorem prime_51301952537339011756732531 : Nat.Prime 51301952537339011756732531 := by
  refine primeFromData 51301952537339011756732531 14 [(2, 1), (3, 1), (5, 1), (42829, 1), (39927737854677136019, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_42829
  · exact prime_39927737854677136019

set_option maxRecDepth 10000 in
private theorem prime_8795280784538508371858844669494135036806733200054757029 : Nat.Prime 8795280784538508371858844669494135036806733200054757029 := by
  refine primeFromData 8795280784538508371858844669494135036806733200054757029 6 [(2, 2), (3, 1), (31, 1), (85675277, 1), (242078461, 1), (22220877607, 1), (51301952537339011756732531, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_31
  · exact prime_85675277
  · exact prime_242078461
  · exact prime_22220877607
  · exact prime_51301952537339011756732531

set_option maxRecDepth 10000 in
private theorem prime_4342409486120960893474711533522436277770867503227267052281334903089 : Nat.Prime 4342409486120960893474711533522436277770867503227267052281334903089 := by
  refine primeFromData 4342409486120960893474711533522436277770867503227267052281334903089 3 [(2, 4), (859, 1), (887, 1), (40499, 1), (8795280784538508371858844669494135036806733200054757029, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_859
  · exact prime_887
  · exact prime_40499
  · exact prime_8795280784538508371858844669494135036806733200054757029

set_option maxRecDepth 10000 in
private theorem prime_111111111111111111111111111111111111111111111111111111111111111111111111111111111111111121111111111111 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111121111111111111 := by
  refine primeFromData 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111121111111111111 6 [(2, 1), (3, 1), (5, 1), (19, 1), (461, 1), (2591, 1), (11551, 1), (3253598340981346593707, 1), (4342409486120960893474711533522436277770867503227267052281334903089, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_19
  · exact prime_461
  · exact prime_2591
  · exact prime_11551
  · exact prime_3253598340981346593707
  · exact prime_4342409486120960893474711533522436277770867503227267052281334903089

set_option maxRecDepth 10000 in
private theorem prime_691 : Nat.Prime 691 := by
  refine primeFromData 691 3 [(2, 1), (3, 1), (5, 1), (23, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_23

set_option maxRecDepth 10000 in
private theorem prime_757 : Nat.Prime 757 := by
  refine primeFromData 757 2 [(2, 2), (3, 3), (7, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_3539 : Nat.Prime 3539 := by
  refine primeFromData 3539 2 [(2, 1), (29, 1), (61, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_29
  · exact prime_61

set_option maxRecDepth 10000 in
private theorem prime_1783 : Nat.Prime 1783 := by
  refine primeFromData 1783 10 [(2, 1), (3, 4), (11, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11

set_option maxRecDepth 10000 in
private theorem prime_862973 : Nat.Prime 862973 := by
  refine primeFromData 862973 3 [(2, 2), (11, 2), (1783, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_1783

set_option maxRecDepth 10000 in
private theorem prime_1237 : Nat.Prime 1237 := by
  refine primeFromData 1237 2 [(2, 2), (3, 1), (103, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_103

set_option maxRecDepth 10000 in
private theorem prime_197921 : Nat.Prime 197921 := by
  refine primeFromData 197921 3 [(2, 5), (5, 1), (1237, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_1237

private theorem prime_41 : Nat.Prime 41 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_257 : Nat.Prime 257 := by
  refine primeFromData 257 3 [(2, 8)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  · exact prime_2

set_option maxRecDepth 10000 in
private theorem prime_307 : Nat.Prime 307 := by
  refine primeFromData 307 5 [(2, 1), (3, 2), (17, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_157799 : Nat.Prime 157799 := by
  refine primeFromData 157799 11 [(2, 1), (257, 1), (307, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_257
  · exact prime_307

set_option maxRecDepth 10000 in
private theorem prime_229 : Nat.Prime 229 := by
  refine primeFromData 229 6 [(2, 2), (3, 1), (19, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19

set_option maxRecDepth 10000 in
private theorem prime_2137 : Nat.Prime 2137 := by
  refine primeFromData 2137 10 [(2, 3), (3, 1), (89, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_89

set_option maxRecDepth 10000 in
private theorem prime_783975547 : Nat.Prime 783975547 := by
  refine primeFromData 783975547 3 [(2, 1), (3, 2), (89, 1), (229, 1), (2137, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_89
  · exact prime_229
  · exact prime_2137

set_option maxRecDepth 10000 in
private theorem prime_247421114682107 : Nat.Prime 247421114682107 := by
  refine primeFromData 247421114682107 2 [(2, 1), (157799, 1), (783975547, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_157799
  · exact prime_783975547

set_option maxRecDepth 10000 in
private theorem prime_313 : Nat.Prime 313 := by
  refine primeFromData 313 10 [(2, 3), (3, 1), (13, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_457 : Nat.Prime 457 := by
  refine primeFromData 457 13 [(2, 3), (3, 1), (19, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19

set_option maxRecDepth 10000 in
private theorem prime_613 : Nat.Prime 613 := by
  refine primeFromData 613 2 [(2, 2), (3, 2), (17, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_6131 : Nat.Prime 6131 := by
  refine primeFromData 6131 2 [(2, 1), (5, 1), (613, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_613

set_option maxRecDepth 10000 in
private theorem prime_281 : Nat.Prime 281 := by
  refine primeFromData 281 3 [(2, 3), (5, 1), (7, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_563 : Nat.Prime 563 := by
  refine primeFromData 563 2 [(2, 1), (281, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_281

set_option maxRecDepth 10000 in
private theorem prime_27809 : Nat.Prime 27809 := by
  refine primeFromData 27809 3 [(2, 5), (11, 1), (79, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_79

set_option maxRecDepth 10000 in
private theorem prime_643 : Nat.Prime 643 := by
  refine primeFromData 643 11 [(2, 1), (3, 1), (107, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_107

set_option maxRecDepth 10000 in
private theorem prime_3343 : Nat.Prime 3343 := by
  refine primeFromData 3343 5 [(2, 1), (3, 1), (557, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_557

set_option maxRecDepth 10000 in
private theorem prime_7011828839 : Nat.Prime 7011828839 := by
  refine primeFromData 7011828839 7 [(2, 1), (7, 1), (233, 1), (643, 1), (3343, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_233
  · exact prime_643
  · exact prime_3343

set_option maxRecDepth 10000 in
private theorem prime_7245510810611819659 : Nat.Prime 7245510810611819659 := by
  refine primeFromData 7245510810611819659 10 [(2, 1), (3, 1), (11, 1), (563, 1), (27809, 1), (7011828839, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_563
  · exact prime_27809
  · exact prime_7011828839

set_option maxRecDepth 10000 in
private theorem prime_293 : Nat.Prime 293 := by
  refine primeFromData 293 2 [(2, 2), (73, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_73

set_option maxRecDepth 10000 in
private theorem prime_227 : Nat.Prime 227 := by
  refine primeFromData 227 2 [(2, 1), (113, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_113

set_option maxRecDepth 10000 in
private theorem prime_1409 : Nat.Prime 1409 := by
  refine primeFromData 1409 3 [(2, 7), (11, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_11

set_option maxRecDepth 10000 in
private theorem prime_5855279 : Nat.Prime 5855279 := by
  refine primeFromData 5855279 11 [(2, 1), (11, 1), (13, 1), (59, 1), (347, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_13
  · exact prime_59
  · exact prime_347

set_option maxRecDepth 10000 in
private theorem prime_1100792453 : Nat.Prime 1100792453 := by
  refine primeFromData 1100792453 2 [(2, 2), (47, 1), (5855279, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_47
  · exact prime_5855279

set_option maxRecDepth 10000 in
private theorem prime_9306099397663 : Nat.Prime 9306099397663 := by
  refine primeFromData 9306099397663 3 [(2, 1), (3, 1), (1409, 1), (1100792453, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1409
  · exact prime_1100792453

set_option maxRecDepth 10000 in
private theorem prime_8517537759102628033 : Nat.Prime 8517537759102628033 := by
  refine primeFromData 8517537759102628033 11 [(2, 6), (3, 2), (7, 1), (227, 1), (9306099397663, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_227
  · exact prime_9306099397663

set_option maxRecDepth 10000 in
private theorem prime_669050751189355465824494873 : Nat.Prime 669050751189355465824494873 := by
  refine primeFromData 669050751189355465824494873 3 [(2, 3), (23, 1), (31, 1), (47, 1), (293, 1), (8517537759102628033, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_31
  · exact prime_47
  · exact prime_293
  · exact prime_8517537759102628033

set_option maxRecDepth 10000 in
private theorem prime_162750685700417043725725933421786177821491382605468293 : Nat.Prime 162750685700417043725725933421786177821491382605468293 := by
  refine primeFromData 162750685700417043725725933421786177821491382605468293 2 [(2, 2), (37, 2), (6131, 1), (7245510810611819659, 1), (669050751189355465824494873, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_37
  · exact prime_6131
  · exact prime_7245510810611819659
  · exact prime_669050751189355465824494873

set_option maxRecDepth 10000 in
private theorem prime_7728966916646753644721758996538457931705631021277238312872317 : Nat.Prime 7728966916646753644721758996538457931705631021277238312872317 := by
  refine primeFromData 7728966916646753644721758996538457931705631021277238312872317 2 [(2, 2), (83, 1), (313, 1), (457, 1), (162750685700417043725725933421786177821491382605468293, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_83
  · exact prime_313
  · exact prime_457
  · exact prime_162750685700417043725725933421786177821491382605468293

set_option maxRecDepth 10000 in
private theorem prime_156809388008345124165650371582869966070841287885902998950065597273921913617359 : Nat.Prime 156809388008345124165650371582869966070841287885902998950065597273921913617359 := by
  refine primeFromData 156809388008345124165650371582869966070841287885902998950065597273921913617359 7 [(2, 1), (41, 1), (247421114682107, 1), (7728966916646753644721758996538457931705631021277238312872317, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_41
  · exact prime_247421114682107
  · exact prime_7728966916646753644721758996538457931705631021277238312872317

set_option maxRecDepth 10000 in
private theorem prime_1111111111111111111111111111111111111111111111111111111111111111111111171111111111111111111111111111111 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111111111171111111111111111111111111111111 := by
  refine primeFromData 1111111111111111111111111111111111111111111111111111111111111111111111171111111111111111111111111111111 3 [(2, 1), (3, 3), (5, 1), (83, 1), (691, 1), (757, 1), (3539, 1), (862973, 1), (197921, 1), (156809388008345124165650371582869966070841287885902998950065597273921913617359, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_83
  · exact prime_691
  · exact prime_757
  · exact prime_3539
  · exact prime_862973
  · exact prime_197921
  · exact prime_156809388008345124165650371582869966070841287885902998950065597273921913617359

set_option maxRecDepth 10000 in
private theorem prime_751 : Nat.Prime 751 := by
  refine primeFromData 751 3 [(2, 1), (3, 1), (5, 3)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_6481 : Nat.Prime 6481 := by
  refine primeFromData 6481 7 [(2, 4), (3, 4), (5, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_77773 : Nat.Prime 77773 := by
  refine primeFromData 77773 2 [(2, 2), (3, 1), (6481, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_6481

set_option maxRecDepth 10000 in
private theorem prime_15549097 : Nat.Prime 15549097 := by
  refine primeFromData 15549097 5 [(2, 3), (3, 1), (59, 1), (79, 1), (139, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_59
  · exact prime_79
  · exact prime_139

set_option maxRecDepth 10000 in
private theorem prime_1151 : Nat.Prime 1151 := by
  refine primeFromData 1151 17 [(2, 1), (5, 2), (23, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_23

set_option maxRecDepth 10000 in
private theorem prime_9209 : Nat.Prime 9209 := by
  refine primeFromData 9209 3 [(2, 3), (1151, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_1151

set_option maxRecDepth 10000 in
private theorem prime_421 : Nat.Prime 421 := by
  refine primeFromData 421 2 [(2, 2), (3, 1), (5, 1), (7, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_4211 : Nat.Prime 4211 := by
  refine primeFromData 4211 6 [(2, 1), (5, 1), (421, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_421

set_option maxRecDepth 10000 in
private theorem prime_26175577 : Nat.Prime 26175577 := by
  refine primeFromData 26175577 5 [(2, 3), (3, 1), (7, 1), (37, 1), (4211, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_37
  · exact prime_4211

set_option maxRecDepth 10000 in
private theorem prime_1413481159 : Nat.Prime 1413481159 := by
  refine primeFromData 1413481159 3 [(2, 1), (3, 3), (26175577, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_26175577

set_option maxRecDepth 10000 in
private theorem prime_5653924637 : Nat.Prime 5653924637 := by
  refine primeFromData 5653924637 2 [(2, 2), (1413481159, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_1413481159

set_option maxRecDepth 10000 in
private theorem prime_163 : Nat.Prime 163 := by
  refine primeFromData 163 2 [(2, 1), (3, 4)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_3

set_option maxRecDepth 10000 in
private theorem prime_653 : Nat.Prime 653 := by
  refine primeFromData 653 2 [(2, 2), (163, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_163

set_option maxRecDepth 10000 in
private theorem prime_3919 : Nat.Prime 3919 := by
  refine primeFromData 3919 3 [(2, 1), (3, 1), (653, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_653

set_option maxRecDepth 10000 in
private theorem prime_227303 : Nat.Prime 227303 := by
  refine primeFromData 227303 5 [(2, 1), (29, 1), (3919, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_29
  · exact prime_3919

set_option maxRecDepth 10000 in
private theorem prime_14092787 : Nat.Prime 14092787 := by
  refine primeFromData 14092787 2 [(2, 1), (31, 1), (227303, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_31
  · exact prime_227303

set_option maxRecDepth 10000 in
private theorem prime_845567221 : Nat.Prime 845567221 := by
  refine primeFromData 845567221 2 [(2, 2), (3, 1), (5, 1), (14092787, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_14092787

set_option maxRecDepth 10000 in
private theorem prime_31247 : Nat.Prime 31247 := by
  refine primeFromData 31247 5 [(2, 1), (17, 1), (919, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_919

set_option maxRecDepth 10000 in
private theorem prime_1187387 : Nat.Prime 1187387 := by
  refine primeFromData 1187387 2 [(2, 1), (19, 1), (31247, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_31247

set_option maxRecDepth 10000 in
private theorem prime_6991334657 : Nat.Prime 6991334657 := by
  refine primeFromData 6991334657 3 [(2, 8), (23, 1), (1187387, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_1187387

set_option maxRecDepth 10000 in
private theorem prime_265670716967 : Nat.Prime 265670716967 := by
  refine primeFromData 265670716967 5 [(2, 1), (19, 1), (6991334657, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_6991334657

set_option maxRecDepth 10000 in
private theorem prime_13283535848351 : Nat.Prime 13283535848351 := by
  refine primeFromData 13283535848351 13 [(2, 1), (5, 2), (265670716967, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_265670716967

set_option maxRecDepth 10000 in
private theorem prime_177511 : Nat.Prime 177511 := by
  refine primeFromData 177511 3 [(2, 1), (3, 1), (5, 1), (61, 1), (97, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_61
  · exact prime_97

set_option maxRecDepth 10000 in
private theorem prime_2678605487801 : Nat.Prime 2678605487801 := by
  refine primeFromData 2678605487801 3 [(2, 3), (5, 2), (11, 1), (19, 3), (177511, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_19
  · exact prime_177511

set_option maxRecDepth 10000 in
private theorem prime_263 : Nat.Prime 263 := by
  refine primeFromData 263 5 [(2, 1), (131, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_131

set_option maxRecDepth 10000 in
private theorem prime_16561 : Nat.Prime 16561 := by
  refine primeFromData 16561 7 [(2, 4), (3, 2), (5, 1), (23, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_23

set_option maxRecDepth 10000 in
private theorem prime_54960791969 : Nat.Prime 54960791969 := by
  refine primeFromData 54960791969 3 [(2, 5), (137, 1), (757, 1), (16561, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_137
  · exact prime_757
  · exact prime_16561

set_option maxRecDepth 10000 in
private theorem prime_65437 : Nat.Prime 65437 := by
  refine primeFromData 65437 6 [(2, 2), (3, 1), (7, 1), (19, 1), (41, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_19
  · exact prime_41

set_option maxRecDepth 10000 in
private theorem prime_761 : Nat.Prime 761 := by
  refine primeFromData 761 6 [(2, 3), (5, 1), (19, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_19

set_option maxRecDepth 10000 in
private theorem prime_291971 : Nat.Prime 291971 := by
  refine primeFromData 291971 6 [(2, 1), (5, 1), (7, 1), (43, 1), (97, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_43
  · exact prime_97

set_option maxRecDepth 10000 in
private theorem prime_9331977103 : Nat.Prime 9331977103 := by
  refine primeFromData 9331977103 6 [(2, 1), (3, 1), (7, 1), (761, 1), (291971, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_761
  · exact prime_291971

set_option maxRecDepth 10000 in
private theorem prime_578902443233182429 : Nat.Prime 578902443233182429 := by
  refine primeFromData 578902443233182429 2 [(2, 2), (3, 1), (79, 1), (65437, 1), (9331977103, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_79
  · exact prime_65437
  · exact prime_9331977103

set_option maxRecDepth 10000 in
private theorem prime_251035630980260845068570439210891 : Nat.Prime 251035630980260845068570439210891 := by
  refine primeFromData 251035630980260845068570439210891 2 [(2, 1), (3, 1), (5, 1), (263, 1), (54960791969, 1), (578902443233182429, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_263
  · exact prime_54960791969
  · exact prime_578902443233182429

set_option maxRecDepth 10000 in
private theorem prime_1572998950203373428004295150631421077545540355220540801253784322340901536271218453 : Nat.Prime 1572998950203373428004295150631421077545540355220540801253784322340901536271218453 := by
  refine primeFromData 1572998950203373428004295150631421077545540355220540801253784322340901536271218453 2 [(2, 2), (9209, 1), (5653924637, 1), (845567221, 1), (13283535848351, 1), (2678605487801, 1), (251035630980260845068570439210891, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_9209
  · exact prime_5653924637
  · exact prime_845567221
  · exact prime_13283535848351
  · exact prime_2678605487801
  · exact prime_251035630980260845068570439210891

set_option maxRecDepth 10000 in
private theorem prime_11111111111111111111111111111111111111111111111111111101111111111111111111111111111111111111111111111111 : Nat.Prime 11111111111111111111111111111111111111111111111111111101111111111111111111111111111111111111111111111111 := by
  refine primeFromData 11111111111111111111111111111111111111111111111111111101111111111111111111111111111111111111111111111111 17 [(2, 1), (3, 1), (5, 1), (7, 2), (11, 1), (13, 1), (37, 1), (751, 1), (77773, 1), (15549097, 1), (1572998950203373428004295150631421077545540355220540801253784322340901536271218453, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_11
  · exact prime_13
  · exact prime_37
  · exact prime_751
  · exact prime_77773
  · exact prime_15549097
  · exact prime_1572998950203373428004295150631421077545540355220540801253784322340901536271218453

private theorem boundedWitness (n : ℕ) (hn : 100 < n) (hcap : n ≤ 104) :
    ∃ p : ℕ, IsCandidate n p ∧ p < 12 * 10 ^ (n - 2) := by
  interval_cases n
  · exact ⟨11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111117111111, ⟨prime_11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111117111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨111111111111111111111111111111111111111111111111111111111111111111111111111111111111111121111111111111, ⟨prime_111111111111111111111111111111111111111111111111111111111111111111111111111111111111111121111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨1111111111111111111111111111111111111111111111111111111111111111111111171111111111111111111111111111111, ⟨prime_1111111111111111111111111111111111111111111111111111111111111111111111171111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨11111111111111111111111111111111111111111111111111111101111111111111111111111111111111111111111111111111, ⟨prime_11111111111111111111111111111111111111111111111111111101111111111111111111111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩

theorem computed : OMA.R_oeis_a241100_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro n hn hcap
  obtain ⟨w, hw, hsmall⟩ := boundedWitness n hn hcap
  exact least_of_witness (by omega) hw hsmall

end A241100Finite

theorem OMA.solution : OMA.R_oeis_a241100_R1_H1_R1_H2_R1_H2_R1.H4 := A241100Finite.computed
