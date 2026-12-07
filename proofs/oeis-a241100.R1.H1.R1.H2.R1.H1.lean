import OMAReductions.R_oeis_a241100_R1_H1_R1_H2_R1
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

private theorem prime_23 : Nat.Prime 23 := by decide +kernel

private theorem prime_11 : Nat.Prime 11 := by decide +kernel

private theorem prime_53 : Nat.Prime 53 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_1061 : Nat.Prime 1061 := by
  refine primeFromData 1061 2 [(2, 2), (5, 1), (53, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_53

private theorem prime_3 : Nat.Prime 3 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_193 : Nat.Prime 193 := by
  refine primeFromData 193 5 [(2, 6), (3, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_3

set_option maxRecDepth 10000 in
private theorem prime_1931 : Nat.Prime 1931 := by
  refine primeFromData 1931 2 [(2, 1), (5, 1), (193, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_193

private theorem prime_31 : Nat.Prime 31 := by decide +kernel

private theorem prime_89 : Nat.Prime 89 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_5519 : Nat.Prime 5519 := by
  refine primeFromData 5519 13 [(2, 1), (31, 1), (89, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_31
  · exact prime_89

set_option maxRecDepth 10000 in
private theorem prime_109 : Nat.Prime 109 := by
  refine primeFromData 109 6 [(2, 2), (3, 3)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_3

set_option maxRecDepth 10000 in
private theorem prime_17659 : Nat.Prime 17659 := by
  refine primeFromData 17659 3 [(2, 1), (3, 4), (109, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_109

private theorem prime_83 : Nat.Prime 83 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_26561 : Nat.Prime 26561 := by
  refine primeFromData 26561 3 [(2, 6), (5, 1), (83, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_83

set_option maxRecDepth 10000 in
private theorem prime_1646783 : Nat.Prime 1646783 := by
  refine primeFromData 1646783 5 [(2, 1), (31, 1), (26561, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_31
  · exact prime_26561

set_option maxRecDepth 10000 in
private theorem prime_19761397 : Nat.Prime 19761397 := by
  refine primeFromData 19761397 5 [(2, 2), (3, 1), (1646783, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1646783

set_option maxRecDepth 10000 in
private theorem prime_118568383 : Nat.Prime 118568383 := by
  refine primeFromData 118568383 23 [(2, 1), (3, 1), (19761397, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19761397

set_option maxRecDepth 10000 in
private theorem prime_690131124914168391994478951 : Nat.Prime 690131124914168391994478951 := by
  refine primeFromData 690131124914168391994478951 11 [(2, 1), (5, 2), (11, 1), (53, 1), (1061, 1), (1931, 1), (5519, 1), (17659, 1), (118568383, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_53
  · exact prime_1061
  · exact prime_1931
  · exact prime_5519
  · exact prime_17659
  · exact prime_118568383

set_option maxRecDepth 10000 in
private theorem prime_1111111111111811111111111111111 : Nat.Prime 1111111111111811111111111111111 := by
  refine primeFromData 1111111111111811111111111111111 14 [(2, 1), (5, 1), (7, 1), (23, 1), (690131124914168391994478951, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_23
  · exact prime_690131124914168391994478951

set_option maxRecDepth 10000 in
private theorem prime_101 : Nat.Prime 101 := by
  refine primeFromData 101 2 [(2, 2), (5, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_5

private theorem prime_13 : Nat.Prime 13 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_521 : Nat.Prime 521 := by
  refine primeFromData 521 3 [(2, 3), (5, 1), (13, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13

private theorem prime_19 : Nat.Prime 19 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_1901 : Nat.Prime 1901 := by
  refine primeFromData 1901 2 [(2, 2), (5, 2), (19, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_19

private theorem prime_17 : Nat.Prime 17 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_3163 : Nat.Prime 3163 := by
  refine primeFromData 3163 3 [(2, 1), (3, 1), (17, 1), (31, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_31

private theorem prime_97 : Nat.Prime 97 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_52769 : Nat.Prime 52769 := by
  refine primeFromData 52769 3 [(2, 5), (17, 1), (97, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_97

set_option maxRecDepth 10000 in
private theorem prime_151 : Nat.Prime 151 := by
  refine primeFromData 151 6 [(2, 1), (3, 1), (5, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_907 : Nat.Prime 907 := by
  refine primeFromData 907 2 [(2, 1), (3, 1), (151, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_151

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

set_option maxRecDepth 10000 in
private theorem prime_1031 : Nat.Prime 1031 := by
  refine primeFromData 1031 14 [(2, 1), (5, 1), (103, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_103

set_option maxRecDepth 10000 in
private theorem prime_89771233 : Nat.Prime 89771233 := by
  refine primeFromData 89771233 5 [(2, 5), (3, 1), (907, 1), (1031, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_907
  · exact prime_1031

set_option maxRecDepth 10000 in
private theorem prime_28422829165063 : Nat.Prime 28422829165063 := by
  refine primeFromData 28422829165063 3 [(2, 1), (3, 1), (52769, 1), (89771233, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_52769
  · exact prime_89771233

set_option maxRecDepth 10000 in
private theorem prime_7038451765841971209916897 : Nat.Prime 7038451765841971209916897 := by
  refine primeFromData 7038451765841971209916897 10 [(2, 5), (3, 2), (11, 1), (13, 1), (1901, 1), (3163, 1), (28422829165063, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_13
  · exact prime_1901
  · exact prime_3163
  · exact prime_28422829165063

set_option maxRecDepth 10000 in
private theorem prime_11111111111111111011111111111111 : Nat.Prime 11111111111111111011111111111111 := by
  refine primeFromData 11111111111111111011111111111111 3 [(2, 1), (3, 1), (5, 1), (101, 1), (521, 1), (7038451765841971209916897, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_101
  · exact prime_521
  · exact prime_7038451765841971209916897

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

private theorem prime_67 : Nat.Prime 67 := by decide +kernel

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
private theorem prime_269 : Nat.Prime 269 := by
  refine primeFromData 269 2 [(2, 2), (67, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_67

set_option maxRecDepth 10000 in
private theorem prime_571 : Nat.Prime 571 := by
  refine primeFromData 571 3 [(2, 1), (3, 1), (5, 1), (19, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_19

private theorem prime_29 : Nat.Prime 29 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_7309 : Nat.Prime 7309 := by
  refine primeFromData 7309 6 [(2, 2), (3, 2), (7, 1), (29, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_29

set_option maxRecDepth 10000 in
private theorem prime_221024161 : Nat.Prime 221024161 := by
  refine primeFromData 221024161 11 [(2, 5), (3, 3), (5, 1), (7, 1), (7309, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_7309

set_option maxRecDepth 10000 in
private theorem prime_2017 : Nat.Prime 2017 := by
  refine primeFromData 2017 5 [(2, 5), (3, 2), (7, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_8069 : Nat.Prime 8069 := by
  refine primeFromData 8069 2 [(2, 2), (2017, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_2017

set_option maxRecDepth 10000 in
private theorem prime_64553 : Nat.Prime 64553 := by
  refine primeFromData 64553 3 [(2, 3), (8069, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_8069

set_option maxRecDepth 10000 in
private theorem prime_254597033 : Nat.Prime 254597033 := by
  refine primeFromData 254597033 3 [(2, 3), (17, 1), (29, 1), (64553, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_29
  · exact prime_64553

set_option maxRecDepth 10000 in
private theorem prime_337632573671485879 : Nat.Prime 337632573671485879 := by
  refine primeFromData 337632573671485879 6 [(2, 1), (3, 1), (221024161, 1), (254597033, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_221024161
  · exact prime_254597033

set_option maxRecDepth 10000 in
private theorem prime_7260403595671318333992941 : Nat.Prime 7260403595671318333992941 := by
  refine primeFromData 7260403595671318333992941 2 [(2, 2), (5, 1), (7, 1), (269, 1), (571, 1), (337632573671485879, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_269
  · exact prime_571
  · exact prime_337632573671485879

set_option maxRecDepth 10000 in
private theorem prime_111111111111111111101111111111111 : Nat.Prime 111111111111111111101111111111111 := by
  refine primeFromData 111111111111111111101111111111111 17 [(2, 1), (5, 1), (761, 1), (2011, 1), (7260403595671318333992941, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_761
  · exact prime_2011
  · exact prime_7260403595671318333992941

set_option maxRecDepth 10000 in
private theorem prime_2341 : Nat.Prime 2341 := by
  refine primeFromData 2341 7 [(2, 2), (3, 2), (5, 1), (13, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_3529 : Nat.Prime 3529 := by
  refine primeFromData 3529 17 [(2, 3), (3, 2), (7, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7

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
private theorem prime_39233 : Nat.Prime 39233 := by
  refine primeFromData 39233 3 [(2, 6), (613, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_613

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
private theorem prime_1637 : Nat.Prime 1637 := by
  refine primeFromData 1637 2 [(2, 2), (409, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_409

set_option maxRecDepth 10000 in
private theorem prime_62207 : Nat.Prime 62207 := by
  refine primeFromData 62207 5 [(2, 1), (19, 1), (1637, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_1637

set_option maxRecDepth 10000 in
private theorem prime_127 : Nat.Prime 127 := by
  refine primeFromData 127 3 [(2, 1), (3, 2), (7, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_509 : Nat.Prime 509 := by
  refine primeFromData 509 2 [(2, 2), (127, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_127

set_option maxRecDepth 10000 in
private theorem prime_4073 : Nat.Prime 4073 := by
  refine primeFromData 4073 3 [(2, 3), (509, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_509

set_option maxRecDepth 10000 in
private theorem prime_8147 : Nat.Prime 8147 := by
  refine primeFromData 8147 2 [(2, 1), (4073, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_4073

set_option maxRecDepth 10000 in
private theorem prime_34021873 : Nat.Prime 34021873 := by
  refine primeFromData 34021873 10 [(2, 4), (3, 2), (29, 1), (8147, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29
  · exact prime_8147

private theorem prime_61 : Nat.Prime 61 := by decide +kernel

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
private theorem prime_224969 : Nat.Prime 224969 := by
  refine primeFromData 224969 3 [(2, 3), (61, 1), (461, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_61
  · exact prime_461

set_option maxRecDepth 10000 in
private theorem prime_1799753 : Nat.Prime 1799753 := by
  refine primeFromData 1799753 3 [(2, 3), (224969, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_224969

set_option maxRecDepth 10000 in
private theorem prime_53992591 : Nat.Prime 53992591 := by
  refine primeFromData 53992591 11 [(2, 1), (3, 1), (5, 1), (1799753, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_1799753

set_option maxRecDepth 10000 in
private theorem prime_1111111111111111111111111117111111 : Nat.Prime 1111111111111111111111111117111111 := by
  refine primeFromData 1111111111111111111111111117111111 3 [(2, 1), (3, 1), (5, 1), (2341, 1), (3529, 1), (39233, 1), (62207, 1), (34021873, 1), (53992591, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_2341
  · exact prime_3529
  · exact prime_39233
  · exact prime_62207
  · exact prime_34021873
  · exact prime_53992591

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
private theorem prime_5651 : Nat.Prime 5651 := by
  refine primeFromData 5651 2 [(2, 1), (5, 2), (113, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_113

private theorem prime_41 : Nat.Prime 41 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_821 : Nat.Prime 821 := by
  refine primeFromData 821 2 [(2, 2), (5, 1), (41, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_41

set_option maxRecDepth 10000 in
private theorem prime_34483 : Nat.Prime 34483 := by
  refine primeFromData 34483 2 [(2, 1), (3, 1), (7, 1), (821, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_821

set_option maxRecDepth 10000 in
private theorem prime_449 : Nat.Prime 449 := by
  refine primeFromData 449 3 [(2, 6), (7, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_2251 : Nat.Prime 2251 := by
  refine primeFromData 2251 7 [(2, 1), (3, 2), (5, 3)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_433 : Nat.Prime 433 := by
  refine primeFromData 433 5 [(2, 4), (3, 3)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_3

set_option maxRecDepth 10000 in
private theorem prime_1733 : Nat.Prime 1733 := by
  refine primeFromData 1733 2 [(2, 2), (433, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_433

set_option maxRecDepth 10000 in
private theorem prime_159437 : Nat.Prime 159437 := by
  refine primeFromData 159437 2 [(2, 2), (23, 1), (1733, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_1733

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
private theorem prime_257 : Nat.Prime 257 := by
  refine primeFromData 257 3 [(2, 8)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  · exact prime_2

set_option maxRecDepth 10000 in
private theorem prime_1543 : Nat.Prime 1543 := by
  refine primeFromData 1543 5 [(2, 1), (3, 1), (257, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_257

set_option maxRecDepth 10000 in
private theorem prime_6173 : Nat.Prime 6173 := by
  refine primeFromData 6173 2 [(2, 2), (1543, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_1543

set_option maxRecDepth 10000 in
private theorem prime_1880567413 : Nat.Prime 1880567413 := by
  refine primeFromData 1880567413 5 [(2, 2), (3, 1), (53, 1), (479, 1), (6173, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_53
  · exact prime_479
  · exact prime_6173

set_option maxRecDepth 10000 in
private theorem prime_1212159717917430880877 : Nat.Prime 1212159717917430880877 := by
  refine primeFromData 1212159717917430880877 2 [(2, 2), (449, 1), (2251, 1), (159437, 1), (1880567413, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_449
  · exact prime_2251
  · exact prime_159437
  · exact prime_1880567413

set_option maxRecDepth 10000 in
private theorem prime_83597807105893538130563183 : Nat.Prime 83597807105893538130563183 := by
  refine primeFromData 83597807105893538130563183 5 [(2, 1), (34483, 1), (1212159717917430880877, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_34483
  · exact prime_1212159717917430880877

set_option maxRecDepth 10000 in
private theorem prime_4681477197930038135311538249 : Nat.Prime 4681477197930038135311538249 := by
  refine primeFromData 4681477197930038135311538249 3 [(2, 3), (7, 1), (83597807105893538130563183, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_83597807105893538130563183

set_option maxRecDepth 10000 in
private theorem prime_65540680771020533894361535487 : Nat.Prime 65540680771020533894361535487 := by
  refine primeFromData 65540680771020533894361535487 5 [(2, 1), (7, 1), (4681477197930038135311538249, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_4681477197930038135311538249

set_option maxRecDepth 10000 in
private theorem prime_11111111611111111111111111111111111 : Nat.Prime 11111111611111111111111111111111111 := by
  refine primeFromData 11111111611111111111111111111111111 6 [(2, 1), (3, 1), (5, 1), (5651, 1), (65540680771020533894361535487, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5651
  · exact prime_65540680771020533894361535487

private theorem prime_43 : Nat.Prime 43 := by decide +kernel

private theorem prime_73 : Nat.Prime 73 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_6571 : Nat.Prime 6571 := by
  refine primeFromData 6571 3 [(2, 1), (3, 2), (5, 1), (73, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_73

set_option maxRecDepth 10000 in
private theorem prime_74821 : Nat.Prime 74821 := by
  refine primeFromData 74821 6 [(2, 2), (3, 1), (5, 1), (29, 1), (43, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_29
  · exact prime_43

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
private theorem prime_167 : Nat.Prime 167 := by
  refine primeFromData 167 5 [(2, 1), (83, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_83

private theorem prime_37 : Nat.Prime 37 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_32117 : Nat.Prime 32117 := by
  refine primeFromData 32117 2 [(2, 2), (7, 1), (31, 1), (37, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_31
  · exact prime_37

set_option maxRecDepth 10000 in
private theorem prime_487 : Nat.Prime 487 := by
  refine primeFromData 487 3 [(2, 1), (3, 5)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_3

set_option maxRecDepth 10000 in
private theorem prime_3719 : Nat.Prime 3719 := by
  refine primeFromData 3719 7 [(2, 1), (11, 1), (13, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_79690733 : Nat.Prime 79690733 := by
  refine primeFromData 79690733 2 [(2, 2), (11, 1), (487, 1), (3719, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_487
  · exact prime_3719

set_option maxRecDepth 10000 in
private theorem prime_286655854437233 : Nat.Prime 286655854437233 := by
  refine primeFromData 286655854437233 3 [(2, 4), (7, 1), (32117, 1), (79690733, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_32117
  · exact prime_79690733

set_option maxRecDepth 10000 in
private theorem prime_29198568113748700563697 : Nat.Prime 29198568113748700563697 := by
  refine primeFromData 29198568113748700563697 5 [(2, 4), (3, 1), (97, 1), (131, 1), (167, 1), (286655854437233, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_97
  · exact prime_131
  · exact prime_167
  · exact prime_286655854437233

set_option maxRecDepth 10000 in
private theorem prime_525574226047476610146547 : Nat.Prime 525574226047476610146547 := by
  refine primeFromData 525574226047476610146547 2 [(2, 1), (3, 2), (29198568113748700563697, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29198568113748700563697

set_option maxRecDepth 10000 in
private theorem prime_111111111111311111111111111111111111 : Nat.Prime 111111111111311111111111111111111111 := by
  refine primeFromData 111111111111311111111111111111111111 13 [(2, 1), (5, 1), (43, 1), (6571, 1), (74821, 1), (525574226047476610146547, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_43
  · exact prime_6571
  · exact prime_74821
  · exact prime_525574226047476610146547

private theorem prime_47 : Nat.Prime 47 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_1693 : Nat.Prime 1693 := by
  refine primeFromData 1693 2 [(2, 2), (3, 2), (47, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_47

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
private theorem prime_11519 : Nat.Prime 11519 := by
  refine primeFromData 11519 7 [(2, 1), (13, 1), (443, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_443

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
private theorem prime_14879 : Nat.Prime 14879 := by
  refine primeFromData 14879 7 [(2, 1), (43, 1), (173, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_43
  · exact prime_173

set_option maxRecDepth 10000 in
private theorem prime_29759 : Nat.Prime 29759 := by
  refine primeFromData 29759 7 [(2, 1), (14879, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_14879

set_option maxRecDepth 10000 in
private theorem prime_2916383 : Nat.Prime 2916383 := by
  refine primeFromData 2916383 5 [(2, 1), (7, 2), (29759, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_29759

private theorem prime_59 : Nat.Prime 59 := by decide +kernel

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
private theorem prime_476603 : Nat.Prime 476603 := by
  refine primeFromData 476603 2 [(2, 1), (7, 1), (59, 1), (577, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_59
  · exact prime_577

set_option maxRecDepth 10000 in
private theorem prime_22501 : Nat.Prime 22501 := by
  refine primeFromData 22501 2 [(2, 2), (3, 2), (5, 4)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_135007 : Nat.Prime 135007 := by
  refine primeFromData 135007 3 [(2, 1), (3, 1), (22501, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_22501

set_option maxRecDepth 10000 in
private theorem prime_11699436607 : Nat.Prime 11699436607 := by
  refine primeFromData 11699436607 5 [(2, 1), (3, 1), (11, 1), (13, 1), (101, 1), (135007, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_13
  · exact prime_101
  · exact prime_135007

set_option maxRecDepth 10000 in
private theorem prime_279089280562731763093 : Nat.Prime 279089280562731763093 := by
  refine primeFromData 279089280562731763093 6 [(2, 2), (3, 1), (43, 1), (97, 1), (476603, 1), (11699436607, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_43
  · exact prime_97
  · exact prime_476603
  · exact prime_11699436607

set_option maxRecDepth 10000 in
private theorem prime_1111111111111111111111111118111111111 : Nat.Prime 1111111111111111111111111118111111111 := by
  refine primeFromData 1111111111111111111111111118111111111 13 [(2, 1), (5, 1), (7, 1), (1693, 1), (11519, 1), (2916383, 1), (279089280562731763093, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_1693
  · exact prime_11519
  · exact prime_2916383
  · exact prime_279089280562731763093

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
private theorem prime_3701 : Nat.Prime 3701 := by
  refine primeFromData 3701 2 [(2, 2), (5, 2), (37, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_37

set_option maxRecDepth 10000 in
private theorem prime_709 : Nat.Prime 709 := by
  refine primeFromData 709 2 [(2, 2), (3, 1), (59, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_59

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
private theorem prime_1789 : Nat.Prime 1789 := by
  refine primeFromData 1789 6 [(2, 2), (3, 1), (149, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_149

set_option maxRecDepth 10000 in
private theorem prime_50093 : Nat.Prime 50093 := by
  refine primeFromData 50093 2 [(2, 2), (7, 1), (1789, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_1789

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
private theorem prime_184517 : Nat.Prime 184517 := by
  refine primeFromData 184517 2 [(2, 2), (163, 1), (283, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_163
  · exact prime_283

set_option maxRecDepth 10000 in
private theorem prime_81464993569 : Nat.Prime 81464993569 := by
  refine primeFromData 81464993569 13 [(2, 5), (3, 3), (7, 1), (73, 1), (184517, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_73
  · exact prime_184517

set_option maxRecDepth 10000 in
private theorem prime_889620051181717907 : Nat.Prime 889620051181717907 := by
  refine primeFromData 889620051181717907 2 [(2, 1), (109, 1), (50093, 1), (81464993569, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_109
  · exact prime_50093
  · exact prime_81464993569

set_option maxRecDepth 10000 in
private theorem prime_145070341746202739094491 : Nat.Prime 145070341746202739094491 := by
  refine primeFromData 145070341746202739094491 6 [(2, 1), (5, 1), (23, 1), (709, 1), (889620051181717907, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_23
  · exact prime_709
  · exact prime_889620051181717907

set_option maxRecDepth 10000 in
private theorem prime_111122223333444455556666777778889 : Nat.Prime 111122223333444455556666777778889 := by
  refine primeFromData 111122223333444455556666777778889 3 [(2, 3), (41, 1), (631, 1), (3701, 1), (145070341746202739094491, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_41
  · exact prime_631
  · exact prime_3701
  · exact prime_145070341746202739094491

set_option maxRecDepth 10000 in
private theorem prime_11111111111111111111111111110111111111 : Nat.Prime 11111111111111111111111111110111111111 := by
  refine primeFromData 11111111111111111111111111110111111111 3 [(2, 1), (3, 2), (5, 1), (11, 1), (101, 1), (111122223333444455556666777778889, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_101
  · exact prime_111122223333444455556666777778889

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

private theorem prime_71 : Nat.Prime 71 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_10651 : Nat.Prime 10651 := by
  refine primeFromData 10651 7 [(2, 1), (3, 1), (5, 2), (71, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_71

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
private theorem prime_11273 : Nat.Prime 11273 := by
  refine primeFromData 11273 3 [(2, 3), (1409, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_1409

set_option maxRecDepth 10000 in
private theorem prime_241 : Nat.Prime 241 := by
  refine primeFromData 241 7 [(2, 4), (3, 1), (5, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_281971 : Nat.Prime 281971 := by
  refine primeFromData 281971 2 [(2, 1), (3, 2), (5, 1), (13, 1), (241, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_241

set_option maxRecDepth 10000 in
private theorem prime_953 : Nat.Prime 953 := by
  refine primeFromData 953 3 [(2, 3), (7, 1), (17, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_17144471 : Nat.Prime 17144471 := by
  refine primeFromData 17144471 7 [(2, 1), (5, 1), (7, 1), (257, 1), (953, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_257
  · exact prime_953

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
private theorem prime_227 : Nat.Prime 227 := by
  refine primeFromData 227 2 [(2, 1), (113, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_113

set_option maxRecDepth 10000 in
private theorem prime_2543 : Nat.Prime 2543 := by
  refine primeFromData 2543 5 [(2, 1), (31, 1), (41, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_31
  · exact prime_41

set_option maxRecDepth 10000 in
private theorem prime_5087 : Nat.Prime 5087 := by
  refine primeFromData 5087 5 [(2, 1), (2543, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_2543

set_option maxRecDepth 10000 in
private theorem prime_963060667 : Nat.Prime 963060667 := by
  refine primeFromData 963060667 3 [(2, 1), (3, 1), (139, 1), (227, 1), (5087, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_139
  · exact prime_227
  · exact prime_5087

set_option maxRecDepth 10000 in
private theorem prime_161794192057 : Nat.Prime 161794192057 := by
  refine primeFromData 161794192057 5 [(2, 3), (3, 1), (7, 1), (963060667, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_963060667

set_option maxRecDepth 10000 in
private theorem prime_98551220380364940364945063 : Nat.Prime 98551220380364940364945063 := by
  refine primeFromData 98551220380364940364945063 3 [(2, 1), (3, 2), (7, 1), (281971, 1), (17144471, 1), (161794192057, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_281971
  · exact prime_17144471
  · exact prime_161794192057

set_option maxRecDepth 10000 in
private theorem prime_111111111111111111111111111111111115111 : Nat.Prime 111111111111111111111111111111111115111 := by
  refine primeFromData 111111111111111111111111111111111115111 3 [(2, 1), (3, 1), (5, 1), (313, 1), (10651, 1), (11273, 1), (98551220380364940364945063, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_313
  · exact prime_10651
  · exact prime_11273
  · exact prime_98551220380364940364945063

set_option maxRecDepth 10000 in
private theorem prime_271 : Nat.Prime 271 := by
  refine primeFromData 271 6 [(2, 1), (3, 3), (5, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_1013 : Nat.Prime 1013 := by
  refine primeFromData 1013 3 [(2, 2), (11, 1), (23, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_23

set_option maxRecDepth 10000 in
private theorem prime_2819 : Nat.Prime 2819 := by
  refine primeFromData 2819 2 [(2, 1), (1409, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_1409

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
private theorem prime_476783 : Nat.Prime 476783 := by
  refine primeFromData 476783 5 [(2, 1), (17, 1), (37, 1), (379, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_37
  · exact prime_379

set_option maxRecDepth 10000 in
private theorem prime_700871011 : Nat.Prime 700871011 := by
  refine primeFromData 700871011 2 [(2, 1), (3, 1), (5, 1), (7, 2), (476783, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_476783

set_option maxRecDepth 10000 in
private theorem prime_601 : Nat.Prime 601 := by
  refine primeFromData 601 7 [(2, 3), (3, 1), (5, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_7213 : Nat.Prime 7213 := by
  refine primeFromData 7213 5 [(2, 2), (3, 1), (601, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_601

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
private theorem prime_710273 : Nat.Prime 710273 := by
  refine primeFromData 710273 3 [(2, 7), (31, 1), (179, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_31
  · exact prime_179

set_option maxRecDepth 10000 in
private theorem prime_105435438486421 : Nat.Prime 105435438486421 := by
  refine primeFromData 105435438486421 2 [(2, 2), (3, 1), (5, 1), (7, 3), (7213, 1), (710273, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_7213
  · exact prime_710273

set_option maxRecDepth 10000 in
private theorem prime_1111211111111111111111111111111111111111 : Nat.Prime 1111211111111111111111111111111111111111 := by
  refine primeFromData 1111211111111111111111111111111111111111 19 [(2, 1), (5, 1), (41, 1), (83, 1), (271, 1), (571, 1), (1013, 1), (2819, 1), (700871011, 1), (105435438486421, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_41
  · exact prime_83
  · exact prime_271
  · exact prime_571
  · exact prime_1013
  · exact prime_2819
  · exact prime_700871011
  · exact prime_105435438486421

set_option maxRecDepth 10000 in
private theorem prime_311 : Nat.Prime 311 := by
  refine primeFromData 311 17 [(2, 1), (5, 1), (31, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_31

set_option maxRecDepth 10000 in
private theorem prime_787 : Nat.Prime 787 := by
  refine primeFromData 787 2 [(2, 1), (3, 1), (131, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_131

set_option maxRecDepth 10000 in
private theorem prime_3359 : Nat.Prime 3359 := by
  refine primeFromData 3359 11 [(2, 1), (23, 1), (73, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_73

set_option maxRecDepth 10000 in
private theorem prime_6719 : Nat.Prime 6719 := by
  refine primeFromData 6719 11 [(2, 1), (3359, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_3359

set_option maxRecDepth 10000 in
private theorem prime_80629 : Nat.Prime 80629 := by
  refine primeFromData 80629 2 [(2, 2), (3, 1), (6719, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_6719

set_option maxRecDepth 10000 in
private theorem prime_1361 : Nat.Prime 1361 := by
  refine primeFromData 1361 3 [(2, 4), (5, 1), (17, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_149711 : Nat.Prime 149711 := by
  refine primeFromData 149711 7 [(2, 1), (5, 1), (11, 1), (1361, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_1361

set_option maxRecDepth 10000 in
private theorem prime_478801 : Nat.Prime 478801 := by
  refine primeFromData 478801 29 [(2, 4), (3, 2), (5, 2), (7, 1), (19, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_19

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
private theorem prime_1759 : Nat.Prime 1759 := by
  refine primeFromData 1759 6 [(2, 1), (3, 1), (293, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_293

set_option maxRecDepth 10000 in
private theorem prime_181 : Nat.Prime 181 := by
  refine primeFromData 181 2 [(2, 2), (3, 2), (5, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_2897 : Nat.Prime 2897 := by
  refine primeFromData 2897 3 [(2, 4), (181, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_181

set_option maxRecDepth 10000 in
private theorem prime_10191647 : Nat.Prime 10191647 := by
  refine primeFromData 10191647 5 [(2, 1), (1759, 1), (2897, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_1759
  · exact prime_2897

set_option maxRecDepth 10000 in
private theorem prime_733 : Nat.Prime 733 := by
  refine primeFromData 733 6 [(2, 2), (3, 1), (61, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_61

set_option maxRecDepth 10000 in
private theorem prime_191 : Nat.Prime 191 := by
  refine primeFromData 191 19 [(2, 1), (5, 1), (19, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_19

set_option maxRecDepth 10000 in
private theorem prime_4967 : Nat.Prime 4967 := by
  refine primeFromData 4967 5 [(2, 1), (13, 1), (191, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_191

set_option maxRecDepth 10000 in
private theorem prime_356799479 : Nat.Prime 356799479 := by
  refine primeFromData 356799479 7 [(2, 1), (7, 2), (733, 1), (4967, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_733
  · exact prime_4967

set_option maxRecDepth 10000 in
private theorem prime_41786392085941336711513 : Nat.Prime 41786392085941336711513 := by
  refine primeFromData 41786392085941336711513 5 [(2, 3), (3, 1), (478801, 1), (10191647, 1), (356799479, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_478801
  · exact prime_10191647
  · exact prime_356799479

set_option maxRecDepth 10000 in
private theorem prime_11111111111111111111111111111111111611111 : Nat.Prime 11111111111111111111111111111111111611111 := by
  refine primeFromData 11111111111111111111111111111111111611111 19 [(2, 1), (3, 2), (5, 1), (311, 1), (787, 1), (80629, 1), (149711, 1), (41786392085941336711513, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_311
  · exact prime_787
  · exact prime_80629
  · exact prime_149711
  · exact prime_41786392085941336711513

set_option maxRecDepth 10000 in
private theorem prime_2801 : Nat.Prime 2801 := by
  refine primeFromData 2801 3 [(2, 4), (5, 2), (7, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_67391 : Nat.Prime 67391 := by
  refine primeFromData 67391 7 [(2, 1), (5, 1), (23, 1), (293, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_23
  · exact prime_293

set_option maxRecDepth 10000 in
private theorem prime_80803 : Nat.Prime 80803 := by
  refine primeFromData 80803 2 [(2, 1), (3, 2), (67, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_67

set_option maxRecDepth 10000 in
private theorem prime_641 : Nat.Prime 641 := by
  refine primeFromData 641 3 [(2, 7), (5, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_1283 : Nat.Prime 1283 := by
  refine primeFromData 1283 2 [(2, 1), (641, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_641

set_option maxRecDepth 10000 in
private theorem prime_41057 : Nat.Prime 41057 := by
  refine primeFromData 41057 3 [(2, 5), (1283, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_1283

set_option maxRecDepth 10000 in
private theorem prime_739027 : Nat.Prime 739027 := by
  refine primeFromData 739027 2 [(2, 1), (3, 2), (41057, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_41057

set_option maxRecDepth 10000 in
private theorem prime_157 : Nat.Prime 157 := by
  refine primeFromData 157 5 [(2, 2), (3, 1), (13, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_15607 : Nat.Prime 15607 := by
  refine primeFromData 15607 3 [(2, 1), (3, 3), (17, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_5351453017 : Nat.Prime 5351453017 := by
  refine primeFromData 5351453017 5 [(2, 3), (3, 1), (7, 1), (13, 1), (157, 1), (15607, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_13
  · exact prime_157
  · exact prime_15607

set_option maxRecDepth 10000 in
private theorem prime_3646388543828491199 : Nat.Prime 3646388543828491199 := by
  refine primeFromData 3646388543828491199 7 [(2, 1), (461, 1), (739027, 1), (5351453017, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_461
  · exact prime_739027
  · exact prime_5351453017

set_option maxRecDepth 10000 in
private theorem prime_721984931678041257403 : Nat.Prime 721984931678041257403 := by
  refine primeFromData 721984931678041257403 3 [(2, 1), (3, 2), (11, 1), (3646388543828491199, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_3646388543828491199

set_option maxRecDepth 10000 in
private theorem prime_5250469359094269094974114811 : Nat.Prime 5250469359094269094974114811 := by
  refine primeFromData 5250469359094269094974114811 2 [(2, 1), (3, 2), (5, 1), (80803, 1), (721984931678041257403, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_80803
  · exact prime_721984931678041257403

set_option maxRecDepth 10000 in
private theorem prime_111111111111112111111111111111111111111111 : Nat.Prime 111111111111112111111111111111111111111111 := by
  refine primeFromData 111111111111112111111111111111111111111111 15 [(2, 1), (3, 1), (5, 1), (37, 1), (101, 1), (2801, 1), (67391, 1), (5250469359094269094974114811, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_37
  · exact prime_101
  · exact prime_2801
  · exact prime_67391
  · exact prime_5250469359094269094974114811

set_option maxRecDepth 10000 in
private theorem prime_1621 : Nat.Prime 1621 := by
  refine primeFromData 1621 2 [(2, 2), (3, 4), (5, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_29179 : Nat.Prime 29179 := by
  refine primeFromData 29179 13 [(2, 1), (3, 2), (1621, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1621

set_option maxRecDepth 10000 in
private theorem prime_366733 : Nat.Prime 366733 := by
  refine primeFromData 366733 2 [(2, 2), (3, 2), (61, 1), (167, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_61
  · exact prime_167

set_option maxRecDepth 10000 in
private theorem prime_1871805233 : Nat.Prime 1871805233 := by
  refine primeFromData 1871805233 3 [(2, 4), (11, 1), (29, 1), (366733, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_29
  · exact prime_366733

set_option maxRecDepth 10000 in
private theorem prime_3743610467 : Nat.Prime 3743610467 := by
  refine primeFromData 3743610467 2 [(2, 1), (1871805233, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_1871805233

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
private theorem prime_22481 : Nat.Prime 22481 := by
  refine primeFromData 22481 3 [(2, 4), (5, 1), (281, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_281

set_option maxRecDepth 10000 in
private theorem prime_134887 : Nat.Prime 134887 := by
  refine primeFromData 134887 3 [(2, 1), (3, 1), (22481, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_22481

set_option maxRecDepth 10000 in
private theorem prime_9442091 : Nat.Prime 9442091 := by
  refine primeFromData 9442091 2 [(2, 1), (5, 1), (7, 1), (134887, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_134887

set_option maxRecDepth 10000 in
private theorem prime_3607 : Nat.Prime 3607 := by
  refine primeFromData 3607 5 [(2, 1), (3, 1), (601, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_601

set_option maxRecDepth 10000 in
private theorem prime_216421 : Nat.Prime 216421 := by
  refine primeFromData 216421 2 [(2, 2), (3, 1), (5, 1), (3607, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_3607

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

set_option maxRecDepth 10000 in
private theorem prime_20443 : Nat.Prime 20443 := by
  refine primeFromData 20443 2 [(2, 1), (3, 1), (3407, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3407

set_option maxRecDepth 10000 in
private theorem prime_599 : Nat.Prime 599 := by
  refine primeFromData 599 7 [(2, 1), (13, 1), (23, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_23

set_option maxRecDepth 10000 in
private theorem prime_61099 : Nat.Prime 61099 := by
  refine primeFromData 61099 2 [(2, 1), (3, 1), (17, 1), (599, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_599

set_option maxRecDepth 10000 in
private theorem prime_112414217131 : Nat.Prime 112414217131 := by
  refine primeFromData 112414217131 2 [(2, 1), (3, 2), (5, 1), (20443, 1), (61099, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_20443
  · exact prime_61099

set_option maxRecDepth 10000 in
private theorem prime_291945567428497813 : Nat.Prime 291945567428497813 := by
  refine primeFromData 291945567428497813 2 [(2, 2), (3, 1), (216421, 1), (112414217131, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_216421
  · exact prime_112414217131

set_option maxRecDepth 10000 in
private theorem prime_1111111111111111111111111111111111141111111 : Nat.Prime 1111111111111111111111111111111111141111111 := by
  refine primeFromData 1111111111111111111111111111111111141111111 6 [(2, 1), (3, 2), (5, 1), (41, 1), (29179, 1), (3743610467, 1), (9442091, 1), (291945567428497813, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_41
  · exact prime_29179
  · exact prime_3743610467
  · exact prime_9442091
  · exact prime_291945567428497813

set_option maxRecDepth 10000 in
private theorem prime_353 : Nat.Prime 353 := by
  refine primeFromData 353 3 [(2, 5), (11, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_11

set_option maxRecDepth 10000 in
private theorem prime_68483 : Nat.Prime 68483 := by
  refine primeFromData 68483 2 [(2, 1), (97, 1), (353, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_97
  · exact prime_353

set_option maxRecDepth 10000 in
private theorem prime_4271 : Nat.Prime 4271 := by
  refine primeFromData 4271 7 [(2, 1), (5, 1), (7, 1), (61, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_61

set_option maxRecDepth 10000 in
private theorem prime_1193 : Nat.Prime 1193 := by
  refine primeFromData 1193 3 [(2, 3), (149, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_149

set_option maxRecDepth 10000 in
private theorem prime_1123 : Nat.Prime 1123 := by
  refine primeFromData 1123 2 [(2, 1), (3, 1), (11, 1), (17, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_13477 : Nat.Prime 13477 := by
  refine primeFromData 13477 2 [(2, 2), (3, 1), (1123, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1123

set_option maxRecDepth 10000 in
private theorem prime_32029 : Nat.Prime 32029 := by
  refine primeFromData 32029 2 [(2, 2), (3, 1), (17, 1), (157, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_157

set_option maxRecDepth 10000 in
private theorem prime_5954016262721179 : Nat.Prime 5954016262721179 := by
  refine primeFromData 5954016262721179 2 [(2, 1), (3, 1), (41, 1), (47, 1), (1193, 1), (13477, 1), (32029, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_41
  · exact prime_47
  · exact prime_1193
  · exact prime_13477
  · exact prime_32029

set_option maxRecDepth 10000 in
private theorem prime_73801083127149205417865549 : Nat.Prime 73801083127149205417865549 := by
  refine primeFromData 73801083127149205417865549 3 [(2, 2), (7, 2), (13, 1), (17, 1), (67, 1), (4271, 1), (5954016262721179, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_13
  · exact prime_17
  · exact prime_67
  · exact prime_4271
  · exact prime_5954016262721179

set_option maxRecDepth 10000 in
private theorem prime_2991157899143357295586090700971 : Nat.Prime 2991157899143357295586090700971 := by
  refine primeFromData 2991157899143357295586090700971 10 [(2, 1), (3, 1), (5, 1), (7, 1), (193, 1), (73801083127149205417865549, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_193
  · exact prime_73801083127149205417865549

set_option maxRecDepth 10000 in
private theorem prime_16224626711901802069288890835844094317 : Nat.Prime 16224626711901802069288890835844094317 := by
  refine primeFromData 16224626711901802069288890835844094317 2 [(2, 2), (19, 1), (149, 1), (479, 1), (2991157899143357295586090700971, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_149
  · exact prime_479
  · exact prime_2991157899143357295586090700971

set_option maxRecDepth 10000 in
private theorem prime_11111111111111711111111111111111111111111111 : Nat.Prime 11111111111111711111111111111111111111111111 := by
  refine primeFromData 11111111111111711111111111111111111111111111 11 [(2, 1), (5, 1), (68483, 1), (16224626711901802069288890835844094317, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_68483
  · exact prime_16224626711901802069288890835844094317

set_option maxRecDepth 10000 in
private theorem prime_617 : Nat.Prime 617 := by
  refine primeFromData 617 3 [(2, 3), (7, 1), (11, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_11

set_option maxRecDepth 10000 in
private theorem prime_41957 : Nat.Prime 41957 := by
  refine primeFromData 41957 2 [(2, 2), (17, 1), (617, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_617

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
private theorem prime_76603 : Nat.Prime 76603 := by
  refine primeFromData 76603 2 [(2, 1), (3, 1), (17, 1), (751, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_751

set_option maxRecDepth 10000 in
private theorem prime_491 : Nat.Prime 491 := by
  refine primeFromData 491 2 [(2, 1), (5, 1), (7, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_983 : Nat.Prime 983 := by
  refine primeFromData 983 5 [(2, 1), (491, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_491

set_option maxRecDepth 10000 in
private theorem prime_182839 : Nat.Prime 182839 := by
  refine primeFromData 182839 21 [(2, 1), (3, 1), (31, 1), (983, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_31
  · exact prime_983

set_option maxRecDepth 10000 in
private theorem prime_306643 : Nat.Prime 306643 := by
  refine primeFromData 306643 2 [(2, 1), (3, 1), (7, 3), (149, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_149

set_option maxRecDepth 10000 in
private theorem prime_9001 : Nat.Prime 9001 := by
  refine primeFromData 9001 7 [(2, 3), (3, 2), (5, 3)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_9133 : Nat.Prime 9133 := by
  refine primeFromData 9133 6 [(2, 2), (3, 1), (761, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_761

set_option maxRecDepth 10000 in
private theorem prime_102673 : Nat.Prime 102673 := by
  refine primeFromData 102673 5 [(2, 4), (3, 2), (23, 1), (31, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_31

set_option maxRecDepth 10000 in
private theorem prime_15395198935360417 : Nat.Prime 15395198935360417 := by
  refine primeFromData 15395198935360417 5 [(2, 5), (3, 1), (19, 1), (9001, 1), (9133, 1), (102673, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_9001
  · exact prime_9133
  · exact prime_102673

set_option maxRecDepth 10000 in
private theorem prime_3978199468353423240641285754067708954927 : Nat.Prime 3978199468353423240641285754067708954927 := by
  refine primeFromData 3978199468353423240641285754067708954927 11 [(2, 1), (3, 1), (239, 1), (41957, 1), (76603, 1), (182839, 1), (306643, 1), (15395198935360417, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_239
  · exact prime_41957
  · exact prime_76603
  · exact prime_182839
  · exact prime_306643
  · exact prime_15395198935360417

set_option maxRecDepth 10000 in
private theorem prime_111111111151111111111111111111111111111111111 : Nat.Prime 111111111151111111111111111111111111111111111 := by
  refine primeFromData 111111111151111111111111111111111111111111111 3 [(2, 1), (3, 1), (5, 1), (7, 2), (19, 1), (3978199468353423240641285754067708954927, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_19
  · exact prime_3978199468353423240641285754067708954927

set_option maxRecDepth 10000 in
private theorem prime_941 : Nat.Prime 941 := by
  refine primeFromData 941 2 [(2, 2), (5, 1), (47, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_47

set_option maxRecDepth 10000 in
private theorem prime_6883 : Nat.Prime 6883 := by
  refine primeFromData 6883 2 [(2, 1), (3, 1), (31, 1), (37, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_31
  · exact prime_37

set_option maxRecDepth 10000 in
private theorem prime_1087 : Nat.Prime 1087 := by
  refine primeFromData 1087 3 [(2, 1), (3, 1), (181, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_181

set_option maxRecDepth 10000 in
private theorem prime_4349 : Nat.Prime 4349 := by
  refine primeFromData 4349 2 [(2, 2), (1087, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_1087

set_option maxRecDepth 10000 in
private theorem prime_8699 : Nat.Prime 8699 := by
  refine primeFromData 8699 2 [(2, 1), (4349, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_4349

set_option maxRecDepth 10000 in
private theorem prime_173981 : Nat.Prime 173981 := by
  refine primeFromData 173981 2 [(2, 2), (5, 1), (8699, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_8699

set_option maxRecDepth 10000 in
private theorem prime_6842672731 : Nat.Prime 6842672731 := by
  refine primeFromData 6842672731 2 [(2, 1), (3, 2), (5, 1), (19, 1), (23, 1), (173981, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_19
  · exact prime_23
  · exact prime_173981

set_option maxRecDepth 10000 in
private theorem prime_41056036387 : Nat.Prime 41056036387 := by
  refine primeFromData 41056036387 3 [(2, 1), (3, 1), (6842672731, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_6842672731

set_option maxRecDepth 10000 in
private theorem prime_3612931202057 : Nat.Prime 3612931202057 := by
  refine primeFromData 3612931202057 3 [(2, 3), (11, 1), (41056036387, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_41056036387

set_option maxRecDepth 10000 in
private theorem prime_1021 : Nat.Prime 1021 := by
  refine primeFromData 1021 10 [(2, 2), (3, 1), (5, 1), (17, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_104831 : Nat.Prime 104831 := by
  refine primeFromData 104831 22 [(2, 1), (5, 1), (11, 1), (953, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_953

set_option maxRecDepth 10000 in
private theorem prime_1257973 : Nat.Prime 1257973 := by
  refine primeFromData 1257973 2 [(2, 2), (3, 1), (104831, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_104831

set_option maxRecDepth 10000 in
private theorem prime_23542876636891 : Nat.Prime 23542876636891 := by
  refine primeFromData 23542876636891 3 [(2, 1), (3, 1), (5, 1), (13, 1), (47, 1), (1021, 1), (1257973, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_47
  · exact prime_1021
  · exact prime_1257973

set_option maxRecDepth 10000 in
private theorem prime_74938838561723695400763288181889 : Nat.Prime 74938838561723695400763288181889 := by
  refine primeFromData 74938838561723695400763288181889 3 [(2, 7), (6883, 1), (3612931202057, 1), (23542876636891, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_6883
  · exact prime_3612931202057
  · exact prime_23542876636891

set_option maxRecDepth 10000 in
private theorem prime_136239707771276418922932467074132384669 : Nat.Prime 136239707771276418922932467074132384669 := by
  refine primeFromData 136239707771276418922932467074132384669 11 [(2, 2), (3, 1), (7, 1), (23, 1), (941, 1), (74938838561723695400763288181889, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_23
  · exact prime_941
  · exact prime_74938838561723695400763288181889

set_option maxRecDepth 10000 in
private theorem prime_755857898715041572184429327327286470143613 : Nat.Prime 755857898715041572184429327327286470143613 := by
  refine primeFromData 755857898715041572184429327327286470143613 2 [(2, 2), (19, 1), (73, 1), (136239707771276418922932467074132384669, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_73
  · exact prime_136239707771276418922932467074132384669

set_option maxRecDepth 10000 in
private theorem prime_1111111111111111111111111111171111111111111111 : Nat.Prime 1111111111111111111111111111171111111111111111 := by
  refine primeFromData 1111111111111111111111111111171111111111111111 3 [(2, 1), (3, 1), (5, 1), (7, 2), (755857898715041572184429327327286470143613, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_755857898715041572184429327327286470143613

set_option maxRecDepth 10000 in
private theorem prime_1231 : Nat.Prime 1231 := by
  refine primeFromData 1231 3 [(2, 1), (3, 1), (5, 1), (41, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_41

set_option maxRecDepth 10000 in
private theorem prime_2237 : Nat.Prime 2237 := by
  refine primeFromData 2237 2 [(2, 2), (13, 1), (43, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_43

private theorem prime_79 : Nat.Prime 79 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_76597 : Nat.Prime 76597 := by
  refine primeFromData 76597 7 [(2, 2), (3, 1), (13, 1), (491, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_491

set_option maxRecDepth 10000 in
private theorem prime_315481 : Nat.Prime 315481 := by
  refine primeFromData 315481 7 [(2, 3), (3, 1), (5, 1), (11, 1), (239, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_239

set_option maxRecDepth 10000 in
private theorem prime_1892887 : Nat.Prime 1892887 := by
  refine primeFromData 1892887 3 [(2, 1), (3, 1), (315481, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_315481

set_option maxRecDepth 10000 in
private theorem prime_104551 : Nat.Prime 104551 := by
  refine primeFromData 104551 3 [(2, 1), (3, 1), (5, 2), (17, 1), (41, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_17
  · exact prime_41

set_option maxRecDepth 10000 in
private theorem prime_7482505969 : Nat.Prime 7482505969 := by
  refine primeFromData 7482505969 19 [(2, 4), (3, 2), (7, 1), (71, 1), (104551, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_71
  · exact prime_104551

set_option maxRecDepth 10000 in
private theorem prime_42492289044992678375219298289 : Nat.Prime 42492289044992678375219298289 := by
  refine primeFromData 42492289044992678375219298289 7 [(2, 4), (3, 2), (11, 1), (79, 1), (313, 1), (76597, 1), (1892887, 1), (7482505969, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_79
  · exact prime_313
  · exact prime_76597
  · exact prime_1892887
  · exact prime_7482505969

set_option maxRecDepth 10000 in
private theorem prime_28979741128685006651899561433099 : Nat.Prime 28979741128685006651899561433099 := by
  refine primeFromData 28979741128685006651899561433099 2 [(2, 1), (11, 1), (31, 1), (42492289044992678375219298289, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_31
  · exact prime_42492289044992678375219298289

set_option maxRecDepth 10000 in
private theorem prime_23734755741286564667985563608445278189 : Nat.Prime 23734755741286564667985563608445278189 := by
  refine primeFromData 23734755741286564667985563608445278189 6 [(2, 2), (3, 1), (131, 1), (521, 1), (28979741128685006651899561433099, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_131
  · exact prime_521
  · exact prime_28979741128685006651899561433099

set_option maxRecDepth 10000 in
private theorem prime_11111117111111111111111111111111111111111111111 : Nat.Prime 11111117111111111111111111111111111111111111111 := by
  refine primeFromData 11111117111111111111111111111111111111111111111 23 [(2, 1), (5, 1), (17, 1), (1231, 1), (2237, 1), (23734755741286564667985563608445278189, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_17
  · exact prime_1231
  · exact prime_2237
  · exact prime_23734755741286564667985563608445278189

set_option maxRecDepth 10000 in
private theorem prime_1039 : Nat.Prime 1039 := by
  refine primeFromData 1039 3 [(2, 1), (3, 1), (173, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_173

set_option maxRecDepth 10000 in
private theorem prime_853 : Nat.Prime 853 := by
  refine primeFromData 853 2 [(2, 2), (3, 1), (71, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_71

set_option maxRecDepth 10000 in
private theorem prime_3413 : Nat.Prime 3413 := by
  refine primeFromData 3413 2 [(2, 2), (853, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_853

set_option maxRecDepth 10000 in
private theorem prime_10513 : Nat.Prime 10513 := by
  refine primeFromData 10513 7 [(2, 4), (3, 2), (73, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_73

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
private theorem prime_1867 : Nat.Prime 1867 := by
  refine primeFromData 1867 2 [(2, 1), (3, 1), (311, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_311

set_option maxRecDepth 10000 in
private theorem prime_299048593 : Nat.Prime 299048593 := by
  refine primeFromData 299048593 5 [(2, 4), (3, 1), (47, 1), (71, 1), (1867, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_47
  · exact prime_71
  · exact prime_1867

set_option maxRecDepth 10000 in
private theorem prime_137 : Nat.Prime 137 := by
  refine primeFromData 137 3 [(2, 3), (17, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_823 : Nat.Prime 823 := by
  refine primeFromData 823 3 [(2, 1), (3, 1), (137, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_137

set_option maxRecDepth 10000 in
private theorem prime_814771 : Nat.Prime 814771 := by
  refine primeFromData 814771 2 [(2, 1), (3, 2), (5, 1), (11, 1), (823, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_823

set_option maxRecDepth 10000 in
private theorem prime_401 : Nat.Prime 401 := by
  refine primeFromData 401 3 [(2, 4), (5, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_103634441 : Nat.Prime 103634441 := by
  refine primeFromData 103634441 3 [(2, 3), (5, 1), (7, 1), (13, 1), (71, 1), (401, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_71
  · exact prime_401

set_option maxRecDepth 10000 in
private theorem prime_17617854971 : Nat.Prime 17617854971 := by
  refine primeFromData 17617854971 2 [(2, 1), (5, 1), (17, 1), (103634441, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_17
  · exact prime_103634441

set_option maxRecDepth 10000 in
private theorem prime_290190921991049374457 : Nat.Prime 290190921991049374457 := by
  refine primeFromData 290190921991049374457 3 [(2, 3), (7, 1), (19, 2), (814771, 1), (17617854971, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_19
  · exact prime_814771
  · exact prime_17617854971

set_option maxRecDepth 10000 in
private theorem prime_298043043991389292552583282544814421 : Nat.Prime 298043043991389292552583282544814421 := by
  refine primeFromData 298043043991389292552583282544814421 2 [(2, 2), (5, 1), (11, 1), (67, 1), (233, 1), (299048593, 1), (290190921991049374457, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_67
  · exact prime_233
  · exact prime_299048593
  · exact prime_290190921991049374457

set_option maxRecDepth 10000 in
private theorem prime_111111111111111111111111111111111113111111111111 : Nat.Prime 111111111111111111111111111111111113111111111111 := by
  refine primeFromData 111111111111111111111111111111111113111111111111 7 [(2, 1), (5, 1), (1039, 1), (3413, 1), (10513, 1), (298043043991389292552583282544814421, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_1039
  · exact prime_3413
  · exact prime_10513
  · exact prime_298043043991389292552583282544814421

set_option maxRecDepth 10000 in
private theorem prime_4801 : Nat.Prime 4801 := by
  refine primeFromData 4801 7 [(2, 6), (3, 1), (5, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_199 : Nat.Prime 199 := by
  refine primeFromData 199 3 [(2, 1), (3, 2), (11, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11

set_option maxRecDepth 10000 in
private theorem prime_797 : Nat.Prime 797 := by
  refine primeFromData 797 2 [(2, 2), (199, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_199

set_option maxRecDepth 10000 in
private theorem prime_4783 : Nat.Prime 4783 := by
  refine primeFromData 4783 6 [(2, 1), (3, 1), (797, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_797

set_option maxRecDepth 10000 in
private theorem prime_57397 : Nat.Prime 57397 := by
  refine primeFromData 57397 2 [(2, 2), (3, 1), (4783, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_4783

set_option maxRecDepth 10000 in
private theorem prime_1657 : Nat.Prime 1657 := by
  refine primeFromData 1657 11 [(2, 3), (3, 2), (23, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23

set_option maxRecDepth 10000 in
private theorem prime_79537 : Nat.Prime 79537 := by
  refine primeFromData 79537 7 [(2, 4), (3, 1), (1657, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1657

set_option maxRecDepth 10000 in
private theorem prime_1613 : Nat.Prime 1613 := by
  refine primeFromData 1613 3 [(2, 2), (13, 1), (31, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_31

set_option maxRecDepth 10000 in
private theorem prime_80651 : Nat.Prime 80651 := by
  refine primeFromData 80651 2 [(2, 1), (5, 2), (1613, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_1613

set_option maxRecDepth 10000 in
private theorem prime_161303 : Nat.Prime 161303 := by
  refine primeFromData 161303 5 [(2, 1), (80651, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_80651

set_option maxRecDepth 10000 in
private theorem prime_967819 : Nat.Prime 967819 := by
  refine primeFromData 967819 2 [(2, 1), (3, 1), (161303, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_161303

set_option maxRecDepth 10000 in
private theorem prime_687904843 : Nat.Prime 687904843 := by
  refine primeFromData 687904843 3 [(2, 1), (3, 1), (19, 1), (73, 1), (131, 1), (631, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_73
  · exact prime_131
  · exact prime_631

set_option maxRecDepth 10000 in
private theorem prime_383 : Nat.Prime 383 := by
  refine primeFromData 383 5 [(2, 1), (191, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_191

set_option maxRecDepth 10000 in
private theorem prime_4091 : Nat.Prime 4091 := by
  refine primeFromData 4091 2 [(2, 1), (5, 1), (409, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_409

set_option maxRecDepth 10000 in
private theorem prime_1444638467 : Nat.Prime 1444638467 := by
  refine primeFromData 1444638467 2 [(2, 1), (383, 1), (461, 1), (4091, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_383
  · exact prime_461
  · exact prime_4091

set_option maxRecDepth 10000 in
private theorem prime_5962642787000374087 : Nat.Prime 5962642787000374087 := by
  refine primeFromData 5962642787000374087 5 [(2, 1), (3, 1), (687904843, 1), (1444638467, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_687904843
  · exact prime_1444638467

set_option maxRecDepth 10000 in
private theorem prime_10306575537336840276632167859 : Nat.Prime 10306575537336840276632167859 := by
  refine primeFromData 10306575537336840276632167859 2 [(2, 1), (19, 1), (47, 1), (967819, 1), (5962642787000374087, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_47
  · exact prime_967819
  · exact prime_5962642787000374087

set_option maxRecDepth 10000 in
private theorem prime_3306397807335112063293692121019761094745473 : Nat.Prime 3306397807335112063293692121019761094745473 := by
  refine primeFromData 3306397807335112063293692121019761094745473 15 [(2, 7), (3, 2), (61, 1), (57397, 1), (79537, 1), (10306575537336840276632167859, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_61
  · exact prime_57397
  · exact prime_79537
  · exact prime_10306575537336840276632167859

set_option maxRecDepth 10000 in
private theorem prime_1111181111111111111111111111111111111111111111111 : Nat.Prime 1111181111111111111111111111111111111111111111111 := by
  refine primeFromData 1111181111111111111111111111111111111111111111111 17 [(2, 1), (5, 1), (7, 1), (4801, 1), (3306397807335112063293692121019761094745473, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_4801
  · exact prime_3306397807335112063293692121019761094745473

set_option maxRecDepth 10000 in
private theorem prime_8059 : Nat.Prime 8059 := by
  refine primeFromData 8059 3 [(2, 1), (3, 1), (17, 1), (79, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_79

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
private theorem prime_29207 : Nat.Prime 29207 := by
  refine primeFromData 29207 5 [(2, 1), (17, 1), (859, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_859

set_option maxRecDepth 10000 in
private theorem prime_51059 : Nat.Prime 51059 := by
  refine primeFromData 51059 2 [(2, 1), (7, 2), (521, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_521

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
private theorem prime_9803 : Nat.Prime 9803 := by
  refine primeFromData 9803 2 [(2, 1), (13, 2), (29, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_29

set_option maxRecDepth 10000 in
private theorem prime_254879 : Nat.Prime 254879 := by
  refine primeFromData 254879 7 [(2, 1), (13, 1), (9803, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_9803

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
private theorem prime_1187701 : Nat.Prime 1187701 := by
  refine primeFromData 1187701 2 [(2, 2), (3, 1), (5, 2), (37, 1), (107, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_37
  · exact prime_107

set_option maxRecDepth 10000 in
private theorem prime_22961 : Nat.Prime 22961 := by
  refine primeFromData 22961 6 [(2, 4), (5, 1), (7, 1), (41, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_41

set_option maxRecDepth 10000 in
private theorem prime_3857449 : Nat.Prime 3857449 := by
  refine primeFromData 3857449 11 [(2, 3), (3, 1), (7, 1), (22961, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_22961

set_option maxRecDepth 10000 in
private theorem prime_362600207 : Nat.Prime 362600207 := by
  refine primeFromData 362600207 5 [(2, 1), (47, 1), (3857449, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_47
  · exact prime_3857449

set_option maxRecDepth 10000 in
private theorem prime_2922557668421 : Nat.Prime 2922557668421 := by
  refine primeFromData 2922557668421 3 [(2, 2), (5, 1), (13, 1), (31, 1), (362600207, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_31
  · exact prime_362600207

set_option maxRecDepth 10000 in
private theorem prime_1017050068610509 : Nat.Prime 1017050068610509 := by
  refine primeFromData 1017050068610509 13 [(2, 2), (3, 1), (29, 1), (2922557668421, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29
  · exact prime_2922557668421

set_option maxRecDepth 10000 in
private theorem prime_134250609056587189 : Nat.Prime 134250609056587189 := by
  refine primeFromData 134250609056587189 2 [(2, 2), (3, 1), (11, 1), (1017050068610509, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_1017050068610509

set_option maxRecDepth 10000 in
private theorem prime_18613280378051042017273871094599 : Nat.Prime 18613280378051042017273871094599 := by
  refine primeFromData 18613280378051042017273871094599 7 [(2, 1), (229, 1), (254879, 1), (1187701, 1), (134250609056587189, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_229
  · exact prime_254879
  · exact prime_1187701
  · exact prime_134250609056587189

set_option maxRecDepth 10000 in
private theorem prime_11111111111111111111111111111111117111111111111111 : Nat.Prime 11111111111111111111111111111111117111111111111111 := by
  refine primeFromData 11111111111111111111111111111111117111111111111111 29 [(2, 1), (5, 1), (4967, 1), (8059, 1), (29207, 1), (51059, 1), (18613280378051042017273871094599, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_4967
  · exact prime_8059
  · exact prime_29207
  · exact prime_51059
  · exact prime_18613280378051042017273871094599

set_option maxRecDepth 10000 in
private theorem prime_6947 : Nat.Prime 6947 := by
  refine primeFromData 6947 2 [(2, 1), (23, 1), (151, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_151

set_option maxRecDepth 10000 in
private theorem prime_9391 : Nat.Prime 9391 := by
  refine primeFromData 9391 3 [(2, 1), (3, 1), (5, 1), (313, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_313

set_option maxRecDepth 10000 in
private theorem prime_35099 : Nat.Prime 35099 := by
  refine primeFromData 35099 2 [(2, 1), (7, 1), (23, 1), (109, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_23
  · exact prime_109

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
private theorem prime_1229 : Nat.Prime 1229 := by
  refine primeFromData 1229 2 [(2, 2), (307, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_307

set_option maxRecDepth 10000 in
private theorem prime_4220387 : Nat.Prime 4220387 := by
  refine primeFromData 4220387 2 [(2, 1), (17, 1), (101, 1), (1229, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_101
  · exact prime_1229

set_option maxRecDepth 10000 in
private theorem prime_2551 : Nat.Prime 2551 := by
  refine primeFromData 2551 6 [(2, 1), (3, 1), (5, 2), (17, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_2213 : Nat.Prime 2213 := by
  refine primeFromData 2213 2 [(2, 2), (7, 1), (79, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_79

set_option maxRecDepth 10000 in
private theorem prime_495713 : Nat.Prime 495713 := by
  refine primeFromData 495713 3 [(2, 5), (7, 1), (2213, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_2213

set_option maxRecDepth 10000 in
private theorem prime_991427 : Nat.Prime 991427 := by
  refine primeFromData 991427 2 [(2, 1), (495713, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_495713

set_option maxRecDepth 10000 in
private theorem prime_5948563 : Nat.Prime 5948563 := by
  refine primeFromData 5948563 3 [(2, 1), (3, 1), (991427, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_991427

set_option maxRecDepth 10000 in
private theorem prime_439 : Nat.Prime 439 := by
  refine primeFromData 439 15 [(2, 1), (3, 1), (73, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_73

set_option maxRecDepth 10000 in
private theorem prime_2946341 : Nat.Prime 2946341 := by
  refine primeFromData 2946341 2 [(2, 2), (5, 1), (179, 1), (823, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_179
  · exact prime_823

set_option maxRecDepth 10000 in
private theorem prime_5892683 : Nat.Prime 5892683 := by
  refine primeFromData 5892683 2 [(2, 1), (2946341, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_2946341

set_option maxRecDepth 10000 in
private theorem prime_20695102697 : Nat.Prime 20695102697 := by
  refine primeFromData 20695102697 3 [(2, 3), (439, 1), (5892683, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_439
  · exact prime_5892683

set_option maxRecDepth 10000 in
private theorem prime_64843746829219528101747281 : Nat.Prime 64843746829219528101747281 := by
  refine primeFromData 64843746829219528101747281 3 [(2, 4), (5, 1), (29, 1), (89, 1), (2551, 1), (5948563, 1), (20695102697, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_29
  · exact prime_89
  · exact prime_2551
  · exact prime_5948563
  · exact prime_20695102697

set_option maxRecDepth 10000 in
private theorem prime_111111111111111111111111111111111116111111111111111 : Nat.Prime 111111111111111111111111111111111116111111111111111 := by
  refine primeFromData 111111111111111111111111111111111116111111111111111 7 [(2, 1), (5, 1), (7, 1), (17, 1), (149, 1), (6947, 1), (9391, 1), (35099, 1), (4220387, 1), (64843746829219528101747281, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_17
  · exact prime_149
  · exact prime_6947
  · exact prime_9391
  · exact prime_35099
  · exact prime_4220387
  · exact prime_64843746829219528101747281

set_option maxRecDepth 10000 in
private theorem prime_4153 : Nat.Prime 4153 := by
  refine primeFromData 4153 5 [(2, 3), (3, 1), (173, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_173

set_option maxRecDepth 10000 in
private theorem prime_1201 : Nat.Prime 1201 := by
  refine primeFromData 1201 11 [(2, 4), (3, 1), (5, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_1259 : Nat.Prime 1259 := by
  refine primeFromData 1259 2 [(2, 1), (17, 1), (37, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_37

set_option maxRecDepth 10000 in
private theorem prime_174487 : Nat.Prime 174487 := by
  refine primeFromData 174487 3 [(2, 1), (3, 1), (13, 1), (2237, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_2237

set_option maxRecDepth 10000 in
private theorem prime_857 : Nat.Prime 857 := by
  refine primeFromData 857 3 [(2, 3), (107, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_107

set_option maxRecDepth 10000 in
private theorem prime_171401 : Nat.Prime 171401 := by
  refine primeFromData 171401 3 [(2, 3), (5, 2), (857, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_857

set_option maxRecDepth 10000 in
private theorem prime_342803 : Nat.Prime 342803 := by
  refine primeFromData 342803 2 [(2, 1), (171401, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_171401

set_option maxRecDepth 10000 in
private theorem prime_4830094271 : Nat.Prime 4830094271 := by
  refine primeFromData 4830094271 7 [(2, 1), (5, 1), (1409, 1), (342803, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_1409
  · exact prime_342803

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
private theorem prime_2777 : Nat.Prime 2777 := by
  refine primeFromData 2777 3 [(2, 3), (347, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_347

set_option maxRecDepth 10000 in
private theorem prime_12703 : Nat.Prime 12703 := by
  refine primeFromData 12703 3 [(2, 1), (3, 1), (29, 1), (73, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29
  · exact prime_73

set_option maxRecDepth 10000 in
private theorem prime_92353172759 : Nat.Prime 92353172759 := by
  refine primeFromData 92353172759 7 [(2, 1), (7, 1), (11, 1), (17, 1), (2777, 1), (12703, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_11
  · exact prime_17
  · exact prime_2777
  · exact prime_12703

set_option maxRecDepth 10000 in
private theorem prime_191171067611131 : Nat.Prime 191171067611131 := by
  refine primeFromData 191171067611131 2 [(2, 1), (3, 2), (5, 1), (23, 1), (92353172759, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_23
  · exact prime_92353172759

set_option maxRecDepth 10000 in
private theorem prime_376822833353493354917745227821432703021813897 : Nat.Prime 376822833353493354917745227821432703021813897 := by
  refine primeFromData 376822833353493354917745227821432703021813897 3 [(2, 3), (13, 1), (29, 1), (37, 1), (83, 1), (167, 1), (1201, 1), (1259, 1), (174487, 1), (4830094271, 1), (191171067611131, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_29
  · exact prime_37
  · exact prime_83
  · exact prime_167
  · exact prime_1201
  · exact prime_1259
  · exact prime_174487
  · exact prime_4830094271
  · exact prime_191171067611131

set_option maxRecDepth 10000 in
private theorem prime_1111111111111111111111111111111111111111211111111111 : Nat.Prime 1111111111111111111111111111111111111111211111111111 := by
  refine primeFromData 1111111111111111111111111111111111111111211111111111 29 [(2, 1), (5, 1), (71, 1), (4153, 1), (376822833353493354917745227821432703021813897, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_71
  · exact prime_4153
  · exact prime_376822833353493354917745227821432703021813897

set_option maxRecDepth 10000 in
private theorem prime_1009 : Nat.Prime 1009 := by
  refine primeFromData 1009 11 [(2, 4), (3, 2), (7, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_40361 : Nat.Prime 40361 := by
  refine primeFromData 40361 3 [(2, 3), (5, 1), (1009, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_1009

set_option maxRecDepth 10000 in
private theorem prime_25265987 : Nat.Prime 25265987 := by
  refine primeFromData 25265987 2 [(2, 1), (313, 1), (40361, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_313
  · exact prime_40361

set_option maxRecDepth 10000 in
private theorem prime_22711545182327 : Nat.Prime 22711545182327 := by
  refine primeFromData 22711545182327 5 [(2, 1), (7, 1), (11, 1), (13, 1), (449, 1), (25265987, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_11
  · exact prime_13
  · exact prime_449
  · exact prime_25265987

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
private theorem prime_31817 : Nat.Prime 31817 := by
  refine primeFromData 31817 3 [(2, 3), (41, 1), (97, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_41
  · exact prime_97

set_option maxRecDepth 10000 in
private theorem prime_13681 : Nat.Prime 13681 := by
  refine primeFromData 13681 22 [(2, 4), (3, 2), (5, 1), (19, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_19

set_option maxRecDepth 10000 in
private theorem prime_587 : Nat.Prime 587 := by
  refine primeFromData 587 2 [(2, 1), (293, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_293

set_option maxRecDepth 10000 in
private theorem prime_7177 : Nat.Prime 7177 := by
  refine primeFromData 7177 10 [(2, 3), (3, 1), (13, 1), (23, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_23

set_option maxRecDepth 10000 in
private theorem prime_8425799 : Nat.Prime 8425799 := by
  refine primeFromData 8425799 7 [(2, 1), (587, 1), (7177, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_587
  · exact prime_7177

set_option maxRecDepth 10000 in
private theorem prime_220633203611767 : Nat.Prime 220633203611767 := by
  refine primeFromData 220633203611767 3 [(2, 1), (3, 1), (11, 1), (29, 1), (13681, 1), (8425799, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_29
  · exact prime_13681
  · exact prime_8425799

set_option maxRecDepth 10000 in
private theorem prime_882532814447069 : Nat.Prime 882532814447069 := by
  refine primeFromData 882532814447069 2 [(2, 2), (220633203611767, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_220633203611767

set_option maxRecDepth 10000 in
private theorem prime_135424676613741458247175463 : Nat.Prime 135424676613741458247175463 := by
  refine primeFromData 135424676613741458247175463 7 [(2, 1), (53, 1), (173, 1), (263, 1), (31817, 1), (882532814447069, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_53
  · exact prime_173
  · exact prime_263
  · exact prime_31817
  · exact prime_882532814447069

set_option maxRecDepth 10000 in
private theorem prime_80884553476822531201216509507979261200488542703 : Nat.Prime 80884553476822531201216509507979261200488542703 := by
  refine primeFromData 80884553476822531201216509507979261200488542703 5 [(2, 1), (67, 1), (229, 1), (857, 1), (22711545182327, 1), (135424676613741458247175463, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_67
  · exact prime_229
  · exact prime_857
  · exact prime_22711545182327
  · exact prime_135424676613741458247175463

set_option maxRecDepth 10000 in
private theorem prime_11111111111111111111111111911111111111111111111111111 : Nat.Prime 11111111111111111111111111911111111111111111111111111 := by
  refine primeFromData 11111111111111111111111111911111111111111111111111111 3 [(2, 1), (3, 1), (5, 1), (19, 1), (241, 1), (80884553476822531201216509507979261200488542703, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_19
  · exact prime_241
  · exact prime_80884553476822531201216509507979261200488542703

set_option maxRecDepth 10000 in
private theorem prime_2593 : Nat.Prime 2593 := by
  refine primeFromData 2593 7 [(2, 5), (3, 4)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_3

set_option maxRecDepth 10000 in
private theorem prime_46663 : Nat.Prime 46663 := by
  refine primeFromData 46663 5 [(2, 1), (3, 1), (7, 1), (11, 1), (101, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_11
  · exact prime_101

set_option maxRecDepth 10000 in
private theorem prime_47933 : Nat.Prime 47933 := by
  refine primeFromData 47933 2 [(2, 2), (23, 1), (521, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_521

set_option maxRecDepth 10000 in
private theorem prime_743 : Nat.Prime 743 := by
  refine primeFromData 743 5 [(2, 1), (7, 1), (53, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_53

set_option maxRecDepth 10000 in
private theorem prime_1487 : Nat.Prime 1487 := by
  refine primeFromData 1487 5 [(2, 1), (743, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_743

set_option maxRecDepth 10000 in
private theorem prime_2399 : Nat.Prime 2399 := by
  refine primeFromData 2399 11 [(2, 1), (11, 1), (109, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_109

set_option maxRecDepth 10000 in
private theorem prime_234361 : Nat.Prime 234361 := by
  refine primeFromData 234361 11 [(2, 3), (3, 3), (5, 1), (7, 1), (31, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_31

set_option maxRecDepth 10000 in
private theorem prime_2343611 : Nat.Prime 2343611 := by
  refine primeFromData 2343611 2 [(2, 1), (5, 1), (234361, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_234361

set_option maxRecDepth 10000 in
private theorem prime_661 : Nat.Prime 661 := by
  refine primeFromData 661 2 [(2, 2), (3, 1), (5, 1), (11, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11

set_option maxRecDepth 10000 in
private theorem prime_1301 : Nat.Prime 1301 := by
  refine primeFromData 1301 2 [(2, 2), (5, 2), (13, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_423100813 : Nat.Prime 423100813 := by
  refine primeFromData 423100813 6 [(2, 2), (3, 1), (41, 1), (661, 1), (1301, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_41
  · exact prime_661
  · exact prime_1301

set_option maxRecDepth 10000 in
private theorem prime_640032817072433735104453189549 : Nat.Prime 640032817072433735104453189549 := by
  refine primeFromData 640032817072433735104453189549 6 [(2, 2), (3, 5), (7, 2), (29, 1), (131, 1), (1487, 1), (2399, 1), (2343611, 1), (423100813, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_29
  · exact prime_131
  · exact prime_1487
  · exact prime_2399
  · exact prime_2343611
  · exact prime_423100813

set_option maxRecDepth 10000 in
private theorem prime_12223455567779000122234445666788901112333455567779 : Nat.Prime 12223455567779000122234445666788901112333455567779 := by
  refine primeFromData 12223455567779000122234445666788901112333455567779 2 [(2, 1), (3, 1), (7, 1), (13, 1), (37, 1), (163, 1), (2593, 1), (46663, 1), (47933, 1), (640032817072433735104453189549, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_13
  · exact prime_37
  · exact prime_163
  · exact prime_2593
  · exact prime_46663
  · exact prime_47933
  · exact prime_640032817072433735104453189549

set_option maxRecDepth 10000 in
private theorem prime_111111211111111111111111111111111111111111111111111111 : Nat.Prime 111111211111111111111111111111111111111111111111111111 := by
  refine primeFromData 111111211111111111111111111111111111111111111111111111 6 [(2, 1), (3, 2), (5, 1), (101, 1), (12223455567779000122234445666788901112333455567779, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_101
  · exact prime_12223455567779000122234445666788901112333455567779

set_option maxRecDepth 10000 in
private theorem prime_2557 : Nat.Prime 2557 := by
  refine primeFromData 2557 2 [(2, 2), (3, 2), (71, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_71

set_option maxRecDepth 10000 in
private theorem prime_21649 : Nat.Prime 21649 := by
  refine primeFromData 21649 14 [(2, 4), (3, 1), (11, 1), (41, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_41

set_option maxRecDepth 10000 in
private theorem prime_569 : Nat.Prime 569 := by
  refine primeFromData 569 3 [(2, 3), (71, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_71

set_option maxRecDepth 10000 in
private theorem prime_513239 : Nat.Prime 513239 := by
  refine primeFromData 513239 11 [(2, 1), (11, 1), (41, 1), (569, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_41
  · exact prime_569

set_option maxRecDepth 10000 in
private theorem prime_2549 : Nat.Prime 2549 := by
  refine primeFromData 2549 2 [(2, 2), (7, 2), (13, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_632153 : Nat.Prime 632153 := by
  refine primeFromData 632153 3 [(2, 3), (31, 1), (2549, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_31
  · exact prime_2549

set_option maxRecDepth 10000 in
private theorem prime_2069 : Nat.Prime 2069 := by
  refine primeFromData 2069 2 [(2, 2), (11, 1), (47, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_47

set_option maxRecDepth 10000 in
private theorem prime_2470387 : Nat.Prime 2470387 := by
  refine primeFromData 2470387 2 [(2, 1), (3, 1), (199, 1), (2069, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_199
  · exact prime_2069

set_option maxRecDepth 10000 in
private theorem prime_59289289 : Nat.Prime 59289289 := by
  refine primeFromData 59289289 13 [(2, 3), (3, 1), (2470387, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2470387

set_option maxRecDepth 10000 in
private theorem prime_27210408786091543 : Nat.Prime 27210408786091543 := by
  refine primeFromData 27210408786091543 3 [(2, 1), (3, 1), (11, 2), (632153, 1), (59289289, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_632153
  · exact prime_59289289

set_option maxRecDepth 10000 in
private theorem prime_1103 : Nat.Prime 1103 := by
  refine primeFromData 1103 5 [(2, 1), (19, 1), (29, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_29

set_option maxRecDepth 10000 in
private theorem prime_1549 : Nat.Prime 1549 := by
  refine primeFromData 1549 2 [(2, 2), (3, 2), (43, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_43

set_option maxRecDepth 10000 in
private theorem prime_6197 : Nat.Prime 6197 := by
  refine primeFromData 6197 2 [(2, 2), (1549, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_1549

set_option maxRecDepth 10000 in
private theorem prime_25471 : Nat.Prime 25471 := by
  refine primeFromData 25471 6 [(2, 1), (3, 2), (5, 1), (283, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_283

set_option maxRecDepth 10000 in
private theorem prime_1782971 : Nat.Prime 1782971 := by
  refine primeFromData 1782971 2 [(2, 1), (5, 1), (7, 1), (25471, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_25471

set_option maxRecDepth 10000 in
private theorem prime_143725624946166471752051 : Nat.Prime 143725624946166471752051 := by
  refine primeFromData 143725624946166471752051 6 [(2, 1), (5, 2), (13, 2), (17, 1), (53, 1), (1103, 1), (1549, 1), (6197, 1), (1782971, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_17
  · exact prime_53
  · exact prime_1103
  · exact prime_1549
  · exact prime_6197
  · exact prime_1782971

set_option maxRecDepth 10000 in
private theorem prime_1111111111211111111111111111111111111111111111111111111 : Nat.Prime 1111111111211111111111111111111111111111111111111111111 := by
  refine primeFromData 1111111111211111111111111111111111111111111111111111111 31 [(2, 1), (5, 1), (2557, 1), (21649, 1), (513239, 1), (27210408786091543, 1), (143725624946166471752051, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_2557
  · exact prime_21649
  · exact prime_513239
  · exact prime_27210408786091543
  · exact prime_143725624946166471752051

set_option maxRecDepth 10000 in
private theorem prime_3821 : Nat.Prime 3821 := by
  refine primeFromData 3821 3 [(2, 2), (5, 1), (191, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_191

set_option maxRecDepth 10000 in
private theorem prime_3911 : Nat.Prime 3911 := by
  refine primeFromData 3911 13 [(2, 1), (5, 1), (17, 1), (23, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_17
  · exact prime_23

set_option maxRecDepth 10000 in
private theorem prime_52511 : Nat.Prime 52511 := by
  refine primeFromData 52511 7 [(2, 1), (5, 1), (59, 1), (89, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_59
  · exact prime_89

set_option maxRecDepth 10000 in
private theorem prime_315067 : Nat.Prime 315067 := by
  refine primeFromData 315067 2 [(2, 1), (3, 1), (52511, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_52511

set_option maxRecDepth 10000 in
private theorem prime_1890403 : Nat.Prime 1890403 := by
  refine primeFromData 1890403 2 [(2, 1), (3, 1), (315067, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_315067

set_option maxRecDepth 10000 in
private theorem prime_100096838851 : Nat.Prime 100096838851 := by
  refine primeFromData 100096838851 3 [(2, 1), (3, 1), (5, 2), (353, 1), (1890403, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_353
  · exact prime_1890403

set_option maxRecDepth 10000 in
private theorem prime_1669287913 : Nat.Prime 1669287913 := by
  refine primeFromData 1669287913 5 [(2, 3), (3, 1), (109, 1), (167, 1), (3821, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_109
  · exact prime_167
  · exact prime_3821

set_option maxRecDepth 10000 in
private theorem prime_211 : Nat.Prime 211 := by
  refine primeFromData 211 2 [(2, 1), (3, 1), (5, 1), (7, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_63691 : Nat.Prime 63691 := by
  refine primeFromData 63691 15 [(2, 1), (3, 1), (5, 1), (11, 1), (193, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_193

set_option maxRecDepth 10000 in
private theorem prime_2096452957 : Nat.Prime 2096452957 := by
  refine primeFromData 2096452957 2 [(2, 2), (3, 1), (13, 1), (211, 1), (63691, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_211
  · exact prime_63691

set_option maxRecDepth 10000 in
private theorem prime_20964529571 : Nat.Prime 20964529571 := by
  refine primeFromData 20964529571 2 [(2, 1), (5, 1), (2096452957, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_2096452957

set_option maxRecDepth 10000 in
private theorem prime_970263334407010349 : Nat.Prime 970263334407010349 := by
  refine primeFromData 970263334407010349 2 [(2, 2), (19, 1), (61, 1), (67, 1), (149, 1), (20964529571, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_61
  · exact prime_67
  · exact prime_149
  · exact prime_20964529571

set_option maxRecDepth 10000 in
private theorem prime_22675083991737791572722562919 : Nat.Prime 22675083991737791572722562919 := by
  refine primeFromData 22675083991737791572722562919 14 [(2, 1), (7, 1), (1669287913, 1), (970263334407010349, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_1669287913
  · exact prime_970263334407010349

set_option maxRecDepth 10000 in
private theorem prime_610529460793812845613095515013957313978084190303 : Nat.Prime 610529460793812845613095515013957313978084190303 := by
  refine primeFromData 610529460793812845613095515013957313978084190303 3 [(2, 1), (3, 2), (3821, 1), (3911, 1), (100096838851, 1), (22675083991737791572722562919, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3821
  · exact prime_3911
  · exact prime_100096838851
  · exact prime_22675083991737791572722562919

set_option maxRecDepth 10000 in
private theorem prime_64716122844144161634988124591479475281676924172119 : Nat.Prime 64716122844144161634988124591479475281676924172119 := by
  refine primeFromData 64716122844144161634988124591479475281676924172119 7 [(2, 1), (53, 1), (610529460793812845613095515013957313978084190303, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_53
  · exact prime_610529460793812845613095515013957313978084190303

set_option maxRecDepth 10000 in
private theorem prime_11111111131111111111111111111111111111111111111111111111 : Nat.Prime 11111111131111111111111111111111111111111111111111111111 := by
  refine primeFromData 11111111131111111111111111111111111111111111111111111111 3 [(2, 1), (3, 1), (5, 1), (59, 1), (97, 1), (64716122844144161634988124591479475281676924172119, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_59
  · exact prime_97
  · exact prime_64716122844144161634988124591479475281676924172119

set_option maxRecDepth 10000 in
private theorem prime_13001 : Nat.Prime 13001 := by
  refine primeFromData 13001 3 [(2, 3), (5, 3), (13, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_18353 : Nat.Prime 18353 := by
  refine primeFromData 18353 3 [(2, 4), (31, 1), (37, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_31
  · exact prime_37

set_option maxRecDepth 10000 in
private theorem prime_1667 : Nat.Prime 1667 := by
  refine primeFromData 1667 2 [(2, 1), (7, 2), (17, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_17

set_option maxRecDepth 10000 in
private theorem prime_37561 : Nat.Prime 37561 := by
  refine primeFromData 37561 11 [(2, 3), (3, 1), (5, 1), (313, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_313

set_option maxRecDepth 10000 in
private theorem prime_676099 : Nat.Prime 676099 := by
  refine primeFromData 676099 2 [(2, 1), (3, 2), (37561, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_37561

set_option maxRecDepth 10000 in
private theorem prime_31237 : Nat.Prime 31237 := by
  refine primeFromData 31237 6 [(2, 2), (3, 1), (19, 1), (137, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_137

set_option maxRecDepth 10000 in
private theorem prime_874637 : Nat.Prime 874637 := by
  refine primeFromData 874637 2 [(2, 2), (7, 1), (31237, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_31237

set_option maxRecDepth 10000 in
private theorem prime_6997097 : Nat.Prime 6997097 := by
  refine primeFromData 6997097 3 [(2, 3), (874637, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_874637

set_option maxRecDepth 10000 in
private theorem prime_2659 : Nat.Prime 2659 := by
  refine primeFromData 2659 2 [(2, 1), (3, 1), (443, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_443

set_option maxRecDepth 10000 in
private theorem prime_892020049 : Nat.Prime 892020049 := by
  refine primeFromData 892020049 13 [(2, 4), (3, 1), (29, 1), (241, 1), (2659, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29
  · exact prime_241
  · exact prime_2659

set_option maxRecDepth 10000 in
private theorem prime_5431 : Nat.Prime 5431 := by
  refine primeFromData 5431 3 [(2, 1), (3, 1), (5, 1), (181, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_181

set_option maxRecDepth 10000 in
private theorem prime_54311 : Nat.Prime 54311 := by
  refine primeFromData 54311 11 [(2, 1), (5, 1), (5431, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_5431

set_option maxRecDepth 10000 in
private theorem prime_1511 : Nat.Prime 1511 := by
  refine primeFromData 1511 11 [(2, 1), (5, 1), (151, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_151

set_option maxRecDepth 10000 in
private theorem prime_63463 : Nat.Prime 63463 := by
  refine primeFromData 63463 5 [(2, 1), (3, 1), (7, 1), (1511, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_1511

set_option maxRecDepth 10000 in
private theorem prime_8568593136599 : Nat.Prime 8568593136599 := by
  refine primeFromData 8568593136599 13 [(2, 1), (11, 1), (113, 1), (54311, 1), (63463, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_113
  · exact prime_54311
  · exact prime_63463

set_option maxRecDepth 10000 in
private theorem prime_611468549565608293868081 : Nat.Prime 611468549565608293868081 := by
  refine primeFromData 611468549565608293868081 6 [(2, 4), (5, 1), (892020049, 1), (8568593136599, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_892020049
  · exact prime_8568593136599

set_option maxRecDepth 10000 in
private theorem prime_502627147742930017559562583 : Nat.Prime 502627147742930017559562583 := by
  refine primeFromData 502627147742930017559562583 5 [(2, 1), (3, 1), (137, 1), (611468549565608293868081, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_137
  · exact prime_611468549565608293868081

set_option maxRecDepth 10000 in
private theorem prime_15522169191926385033506087455054400762901204629 : Nat.Prime 15522169191926385033506087455054400762901204629 := by
  refine primeFromData 15522169191926385033506087455054400762901204629 3 [(2, 2), (11, 1), (89, 1), (1667, 1), (676099, 1), (6997097, 1), (502627147742930017559562583, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_89
  · exact prime_1667
  · exact prime_676099
  · exact prime_6997097
  · exact prime_502627147742930017559562583

set_option maxRecDepth 10000 in
private theorem prime_111111111111111111111111115111111111111111111111111111111 : Nat.Prime 111111111111111111111111115111111111111111111111111111111 := by
  refine primeFromData 111111111111111111111111115111111111111111111111111111111 6 [(2, 1), (3, 1), (5, 1), (13001, 1), (18353, 1), (15522169191926385033506087455054400762901204629, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13001
  · exact prime_18353
  · exact prime_15522169191926385033506087455054400762901204629

set_option maxRecDepth 10000 in
private theorem prime_3329 : Nat.Prime 3329 := by
  refine primeFromData 3329 3 [(2, 8), (13, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_13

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
private theorem prime_761993 : Nat.Prime 761993 := by
  refine primeFromData 761993 3 [(2, 3), (7, 1), (11, 1), (1237, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_11
  · exact prime_1237

set_option maxRecDepth 10000 in
private theorem prime_13212958621 : Nat.Prime 13212958621 := by
  refine primeFromData 13212958621 2 [(2, 2), (3, 1), (5, 1), (17, 2), (761993, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_17
  · exact prime_761993

set_option maxRecDepth 10000 in
private theorem prime_36919 : Nat.Prime 36919 := by
  refine primeFromData 36919 3 [(2, 1), (3, 2), (7, 1), (293, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_293

set_option maxRecDepth 10000 in
private theorem prime_9229751 : Nat.Prime 9229751 := by
  refine primeFromData 9229751 11 [(2, 1), (5, 3), (36919, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_36919

set_option maxRecDepth 10000 in
private theorem prime_30753530333 : Nat.Prime 30753530333 := by
  refine primeFromData 30753530333 2 [(2, 2), (7, 2), (17, 1), (9229751, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_17
  · exact prime_9229751

set_option maxRecDepth 10000 in
private theorem prime_277 : Nat.Prime 277 := by
  refine primeFromData 277 5 [(2, 2), (3, 1), (23, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23

set_option maxRecDepth 10000 in
private theorem prime_5737 : Nat.Prime 5737 := by
  refine primeFromData 5737 5 [(2, 3), (3, 1), (239, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_239

set_option maxRecDepth 10000 in
private theorem prime_400522919 : Nat.Prime 400522919 := by
  refine primeFromData 400522919 11 [(2, 1), (67, 1), (521, 1), (5737, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_67
  · exact prime_521
  · exact prime_5737

set_option maxRecDepth 10000 in
private theorem prime_33643925197 : Nat.Prime 33643925197 := by
  refine primeFromData 33643925197 5 [(2, 2), (3, 1), (7, 1), (400522919, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_400522919

set_option maxRecDepth 10000 in
private theorem prime_45289 : Nat.Prime 45289 := by
  refine primeFromData 45289 14 [(2, 3), (3, 2), (17, 1), (37, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_37

set_option maxRecDepth 10000 in
private theorem prime_181157 : Nat.Prime 181157 := by
  refine primeFromData 181157 2 [(2, 2), (45289, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_45289

set_option maxRecDepth 10000 in
private theorem prime_69109 : Nat.Prime 69109 := by
  refine primeFromData 69109 2 [(2, 2), (3, 1), (13, 1), (443, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_443

set_option maxRecDepth 10000 in
private theorem prime_1658617 : Nat.Prime 1658617 := by
  refine primeFromData 1658617 10 [(2, 3), (3, 1), (69109, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_69109

set_option maxRecDepth 10000 in
private theorem prime_1293688256239136919036164983 : Nat.Prime 1293688256239136919036164983 := by
  refine primeFromData 1293688256239136919036164983 5 [(2, 1), (3, 1), (7, 1), (11, 1), (277, 1), (33643925197, 1), (181157, 1), (1658617, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_11
  · exact prime_277
  · exact prime_33643925197
  · exact prime_181157
  · exact prime_1658617

set_option maxRecDepth 10000 in
private theorem prime_3034247554851610123463532895794836317515800844127669 : Nat.Prime 3034247554851610123463532895794836317515800844127669 := by
  refine primeFromData 3034247554851610123463532895794836317515800844127669 2 [(2, 2), (3, 1), (13, 1), (37, 1), (13212958621, 1), (30753530333, 1), (1293688256239136919036164983, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_37
  · exact prime_13212958621
  · exact prime_30753530333
  · exact prime_1293688256239136919036164983

set_option maxRecDepth 10000 in
private theorem prime_1111111112111111111111111111111111111111111111111111111111 : Nat.Prime 1111111112111111111111111111111111111111111111111111111111 := by
  refine primeFromData 1111111112111111111111111111111111111111111111111111111111 13 [(2, 1), (5, 1), (11, 1), (3329, 1), (3034247554851610123463532895794836317515800844127669, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_3329
  · exact prime_3034247554851610123463532895794836317515800844127669

set_option maxRecDepth 10000 in
private theorem prime_1381 : Nat.Prime 1381 := by
  refine primeFromData 1381 2 [(2, 2), (3, 1), (5, 1), (23, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_23

set_option maxRecDepth 10000 in
private theorem prime_7639 : Nat.Prime 7639 := by
  refine primeFromData 7639 7 [(2, 1), (3, 1), (19, 1), (67, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_67

set_option maxRecDepth 10000 in
private theorem prime_30557 : Nat.Prime 30557 := by
  refine primeFromData 30557 2 [(2, 2), (7639, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_7639

set_option maxRecDepth 10000 in
private theorem prime_1697 : Nat.Prime 1697 := by
  refine primeFromData 1697 3 [(2, 5), (53, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_53

set_option maxRecDepth 10000 in
private theorem prime_5559373 : Nat.Prime 5559373 := by
  refine primeFromData 5559373 2 [(2, 2), (3, 2), (7, 1), (13, 1), (1697, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_13
  · exact prime_1697

set_option maxRecDepth 10000 in
private theorem prime_2753 : Nat.Prime 2753 := by
  refine primeFromData 2753 3 [(2, 6), (43, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_43

set_option maxRecDepth 10000 in
private theorem prime_3347 : Nat.Prime 3347 := by
  refine primeFromData 3347 2 [(2, 1), (7, 1), (239, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_239

set_option maxRecDepth 10000 in
private theorem prime_682789 : Nat.Prime 682789 := by
  refine primeFromData 682789 10 [(2, 2), (3, 1), (17, 1), (3347, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_3347

set_option maxRecDepth 10000 in
private theorem prime_166600517 : Nat.Prime 166600517 := by
  refine primeFromData 166600517 2 [(2, 2), (61, 1), (682789, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_61
  · exact prime_682789

set_option maxRecDepth 10000 in
private theorem prime_773 : Nat.Prime 773 := by
  refine primeFromData 773 2 [(2, 2), (193, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_193

set_option maxRecDepth 10000 in
private theorem prime_397 : Nat.Prime 397 := by
  refine primeFromData 397 5 [(2, 2), (3, 2), (11, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11

set_option maxRecDepth 10000 in
private theorem prime_25409 : Nat.Prime 25409 := by
  refine primeFromData 25409 3 [(2, 6), (397, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_397

set_option maxRecDepth 10000 in
private theorem prime_6911249 : Nat.Prime 6911249 := by
  refine primeFromData 6911249 3 [(2, 4), (17, 1), (25409, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_25409

set_option maxRecDepth 10000 in
private theorem prime_352598101483 : Nat.Prime 352598101483 := by
  refine primeFromData 352598101483 5 [(2, 1), (3, 1), (11, 1), (773, 1), (6911249, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_773
  · exact prime_6911249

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
private theorem prime_28151 : Nat.Prime 28151 := by
  refine primeFromData 28151 7 [(2, 1), (5, 2), (563, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_563

set_option maxRecDepth 10000 in
private theorem prime_2610300348961 : Nat.Prime 2610300348961 := by
  refine primeFromData 2610300348961 11 [(2, 5), (3, 1), (5, 1), (23, 1), (37, 1), (227, 1), (28151, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_23
  · exact prime_37
  · exact prime_227
  · exact prime_28151

set_option maxRecDepth 10000 in
private theorem prime_26103003489611 : Nat.Prime 26103003489611 := by
  refine primeFromData 26103003489611 2 [(2, 1), (5, 1), (2610300348961, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_2610300348961

set_option maxRecDepth 10000 in
private theorem prime_7418318795593415786439649079 : Nat.Prime 7418318795593415786439649079 := by
  refine primeFromData 7418318795593415786439649079 23 [(2, 1), (13, 1), (31, 1), (352598101483, 1), (26103003489611, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_31
  · exact prime_352598101483
  · exact prime_26103003489611

set_option maxRecDepth 10000 in
private theorem prime_1578723339562174599063654888116523707257457 : Nat.Prime 1578723339562174599063654888116523707257457 := by
  refine primeFromData 1578723339562174599063654888116523707257457 3 [(2, 4), (29, 1), (2753, 1), (166600517, 1), (7418318795593415786439649079, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_29
  · exact prime_2753
  · exact prime_166600517
  · exact prime_7418318795593415786439649079

set_option maxRecDepth 10000 in
private theorem prime_11111111111111911111111111111111111111111111111111111111111 : Nat.Prime 11111111111111911111111111111111111111111111111111111111111 := by
  refine primeFromData 11111111111111911111111111111111111111111111111111111111111 11 [(2, 1), (3, 1), (5, 1), (1381, 1), (30557, 1), (5559373, 1), (1578723339562174599063654888116523707257457, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_1381
  · exact prime_30557
  · exact prime_5559373
  · exact prime_1578723339562174599063654888116523707257457

set_option maxRecDepth 10000 in
private theorem prime_6163 : Nat.Prime 6163 := by
  refine primeFromData 6163 3 [(2, 1), (3, 1), (13, 1), (79, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_79

set_option maxRecDepth 10000 in
private theorem prime_61631 : Nat.Prime 61631 := by
  refine primeFromData 61631 11 [(2, 1), (5, 1), (6163, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_6163

set_option maxRecDepth 10000 in
private theorem prime_1607 : Nat.Prime 1607 := by
  refine primeFromData 1607 5 [(2, 1), (11, 1), (73, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_73

set_option maxRecDepth 10000 in
private theorem prime_2609 : Nat.Prime 2609 := by
  refine primeFromData 2609 3 [(2, 4), (163, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_163

set_option maxRecDepth 10000 in
private theorem prime_23827 : Nat.Prime 23827 := by
  refine primeFromData 23827 2 [(2, 1), (3, 1), (11, 1), (19, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_19

set_option maxRecDepth 10000 in
private theorem prime_1051 : Nat.Prime 1051 := by
  refine primeFromData 1051 7 [(2, 1), (3, 1), (5, 2), (7, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_1567 : Nat.Prime 1567 := by
  refine primeFromData 1567 3 [(2, 1), (3, 3), (29, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29

set_option maxRecDepth 10000 in
private theorem prime_9881503 : Nat.Prime 9881503 := by
  refine primeFromData 9881503 3 [(2, 1), (3, 1), (1051, 1), (1567, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1051
  · exact prime_1567

set_option maxRecDepth 10000 in
private theorem prime_154923844363499 : Nat.Prime 154923844363499 := by
  refine primeFromData 154923844363499 2 [(2, 1), (7, 1), (47, 1), (23827, 1), (9881503, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_47
  · exact prime_23827
  · exact prime_9881503

set_option maxRecDepth 10000 in
private theorem prime_422803 : Nat.Prime 422803 := by
  refine primeFromData 422803 2 [(2, 1), (3, 2), (83, 1), (283, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_83
  · exact prime_283

set_option maxRecDepth 10000 in
private theorem prime_2536819 : Nat.Prime 2536819 := by
  refine primeFromData 2536819 2 [(2, 1), (3, 1), (422803, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_422803

set_option maxRecDepth 10000 in
private theorem prime_161071 : Nat.Prime 161071 := by
  refine primeFromData 161071 11 [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (59, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_59

set_option maxRecDepth 10000 in
private theorem prime_367 : Nat.Prime 367 := by
  refine primeFromData 367 6 [(2, 1), (3, 1), (61, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_61

set_option maxRecDepth 10000 in
private theorem prime_101293 : Nat.Prime 101293 := by
  refine primeFromData 101293 2 [(2, 2), (3, 1), (23, 1), (367, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_367

set_option maxRecDepth 10000 in
private theorem prime_739 : Nat.Prime 739 := by
  refine primeFromData 739 3 [(2, 1), (3, 2), (41, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_41

set_option maxRecDepth 10000 in
private theorem prime_242393 : Nat.Prime 242393 := by
  refine primeFromData 242393 3 [(2, 3), (41, 1), (739, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_41
  · exact prime_739

set_option maxRecDepth 10000 in
private theorem prime_484787 : Nat.Prime 484787 := by
  refine primeFromData 484787 2 [(2, 1), (242393, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_242393

set_option maxRecDepth 10000 in
private theorem prime_2908723 : Nat.Prime 2908723 := by
  refine primeFromData 2908723 2 [(2, 1), (3, 1), (484787, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_484787

set_option maxRecDepth 10000 in
private theorem prime_177109064426131355509 : Nat.Prime 177109064426131355509 := by
  refine primeFromData 177109064426131355509 2 [(2, 2), (3, 1), (311, 1), (161071, 1), (101293, 1), (2908723, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_311
  · exact prime_161071
  · exact prime_101293
  · exact prime_2908723

set_option maxRecDepth 10000 in
private theorem prime_98844600735855506213216891621 : Nat.Prime 98844600735855506213216891621 := by
  refine primeFromData 98844600735855506213216891621 3 [(2, 2), (5, 1), (11, 1), (2536819, 1), (177109064426131355509, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_2536819
  · exact prime_177109064426131355509

set_option maxRecDepth 10000 in
private theorem prime_197689201471711012426433783243 : Nat.Prime 197689201471711012426433783243 := by
  refine primeFromData 197689201471711012426433783243 2 [(2, 1), (98844600735855506213216891621, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_98844600735855506213216891621

set_option maxRecDepth 10000 in
private theorem prime_1540892759056778246255403314364789380068487444104693 : Nat.Prime 1540892759056778246255403314364789380068487444104693 := by
  refine primeFromData 1540892759056778246255403314364789380068487444104693 5 [(2, 2), (3, 1), (1607, 1), (2609, 1), (154923844363499, 1), (197689201471711012426433783243, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1607
  · exact prime_2609
  · exact prime_154923844363499
  · exact prime_197689201471711012426433783243

set_option maxRecDepth 10000 in
private theorem prime_111111111111111111111111111151111111111111111111111111111111 : Nat.Prime 111111111111111111111111111151111111111111111111111111111111 := by
  refine primeFromData 111111111111111111111111111151111111111111111111111111111111 6 [(2, 1), (3, 2), (5, 1), (13, 1), (61631, 1), (1540892759056778246255403314364789380068487444104693, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_61631
  · exact prime_1540892759056778246255403314364789380068487444104693

set_option maxRecDepth 10000 in
private theorem prime_541 : Nat.Prime 541 := by
  refine primeFromData 541 2 [(2, 2), (3, 3), (5, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_2719 : Nat.Prime 2719 := by
  refine primeFromData 2719 3 [(2, 1), (3, 2), (151, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_151

set_option maxRecDepth 10000 in
private theorem prime_6053 : Nat.Prime 6053 := by
  refine primeFromData 6053 2 [(2, 2), (17, 1), (89, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_89

set_option maxRecDepth 10000 in
private theorem prime_12107 : Nat.Prime 12107 := by
  refine primeFromData 12107 2 [(2, 1), (6053, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_6053

set_option maxRecDepth 10000 in
private theorem prime_377738401 : Nat.Prime 377738401 := by
  refine primeFromData 377738401 11 [(2, 5), (3, 1), (5, 2), (13, 1), (12107, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_12107

set_option maxRecDepth 10000 in
private theorem prime_829 : Nat.Prime 829 := by
  refine primeFromData 829 2 [(2, 2), (3, 2), (23, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23

set_option maxRecDepth 10000 in
private theorem prime_2621 : Nat.Prime 2621 := by
  refine primeFromData 2621 2 [(2, 2), (5, 1), (131, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_131

set_option maxRecDepth 10000 in
private theorem prime_15727 : Nat.Prime 15727 := by
  refine primeFromData 15727 3 [(2, 1), (3, 1), (2621, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2621

set_option maxRecDepth 10000 in
private theorem prime_63559486885981 : Nat.Prime 63559486885981 := by
  refine primeFromData 63559486885981 14 [(2, 2), (3, 1), (5, 1), (31, 1), (829, 1), (2621, 1), (15727, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_31
  · exact prime_829
  · exact prime_2621
  · exact prime_15727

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
private theorem prime_47711 : Nat.Prime 47711 := by
  refine primeFromData 47711 11 [(2, 1), (5, 1), (13, 1), (367, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_367

set_option maxRecDepth 10000 in
private theorem prime_1627 : Nat.Prime 1627 := by
  refine primeFromData 1627 3 [(2, 1), (3, 1), (271, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_271

set_option maxRecDepth 10000 in
private theorem prime_113891 : Nat.Prime 113891 := by
  refine primeFromData 113891 2 [(2, 1), (5, 1), (7, 1), (1627, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_1627

set_option maxRecDepth 10000 in
private theorem prime_1366693 : Nat.Prime 1366693 := by
  refine primeFromData 1366693 6 [(2, 2), (3, 1), (113891, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_113891

set_option maxRecDepth 10000 in
private theorem prime_1450318296018967 : Nat.Prime 1450318296018967 := by
  refine primeFromData 1450318296018967 3 [(2, 1), (3, 1), (11, 1), (337, 1), (47711, 1), (1366693, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_337
  · exact prime_47711
  · exact prime_1366693

set_option maxRecDepth 10000 in
private theorem prime_104393910947445244661 : Nat.Prime 104393910947445244661 := by
  refine primeFromData 104393910947445244661 11 [(2, 2), (5, 1), (59, 1), (61, 1), (1450318296018967, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_59
  · exact prime_61
  · exact prime_1450318296018967

set_option maxRecDepth 10000 in
private theorem prime_772514941011094810491401 : Nat.Prime 772514941011094810491401 := by
  refine primeFromData 772514941011094810491401 3 [(2, 3), (5, 2), (37, 1), (104393910947445244661, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_37
  · exact prime_104393910947445244661

set_option maxRecDepth 10000 in
private theorem prime_174786140493406267442542424657 : Nat.Prime 174786140493406267442542424657 := by
  refine primeFromData 174786140493406267442542424657 3 [(2, 4), (79, 1), (179, 1), (772514941011094810491401, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_79
  · exact prime_179
  · exact prime_772514941011094810491401

set_option maxRecDepth 10000 in
private theorem prime_25178494755558738117292658180053581347685478199917903 : Nat.Prime 25178494755558738117292658180053581347685478199917903 := by
  refine primeFromData 25178494755558738117292658180053581347685478199917903 3 [(2, 1), (3, 1), (377738401, 1), (63559486885981, 1), (174786140493406267442542424657, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_377738401
  · exact prime_63559486885981
  · exact prime_174786140493406267442542424657

set_option maxRecDepth 10000 in
private theorem prime_1111111111111111111111111111111111111117111111111111111111111 : Nat.Prime 1111111111111111111111111111111111111117111111111111111111111 := by
  refine primeFromData 1111111111111111111111111111111111111117111111111111111111111 14 [(2, 1), (3, 1), (5, 1), (541, 1), (2719, 1), (25178494755558738117292658180053581347685478199917903, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_541
  · exact prime_2719
  · exact prime_25178494755558738117292658180053581347685478199917903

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
private theorem prime_9091 : Nat.Prime 9091 := by
  refine primeFromData 9091 3 [(2, 1), (3, 2), (5, 1), (101, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_101

set_option maxRecDepth 10000 in
private theorem prime_27961 : Nat.Prime 27961 := by
  refine primeFromData 27961 13 [(2, 3), (3, 1), (5, 1), (233, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_233

set_option maxRecDepth 10000 in
private theorem prime_55897 : Nat.Prime 55897 := by
  refine primeFromData 55897 5 [(2, 3), (3, 1), (17, 1), (137, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_137

set_option maxRecDepth 10000 in
private theorem prime_939157 : Nat.Prime 939157 := by
  refine primeFromData 939157 5 [(2, 2), (3, 1), (61, 1), (1283, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_61
  · exact prime_1283

set_option maxRecDepth 10000 in
private theorem prime_3756629 : Nat.Prime 3756629 := by
  refine primeFromData 3756629 2 [(2, 2), (939157, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_939157

set_option maxRecDepth 10000 in
private theorem prime_1499 : Nat.Prime 1499 := by
  refine primeFromData 1499 2 [(2, 1), (7, 1), (107, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_107

set_option maxRecDepth 10000 in
private theorem prime_830447 : Nat.Prime 830447 := by
  refine primeFromData 830447 5 [(2, 1), (277, 1), (1499, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_277
  · exact prime_1499

set_option maxRecDepth 10000 in
private theorem prime_49877 : Nat.Prime 49877 := by
  refine primeFromData 49877 2 [(2, 2), (37, 1), (337, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_37
  · exact prime_337

set_option maxRecDepth 10000 in
private theorem prime_178459907 : Nat.Prime 178459907 := by
  refine primeFromData 178459907 2 [(2, 1), (1789, 1), (49877, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_1789
  · exact prime_49877

set_option maxRecDepth 10000 in
private theorem prime_1427679257 : Nat.Prime 1427679257 := by
  refine primeFromData 1427679257 3 [(2, 3), (178459907, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_178459907

set_option maxRecDepth 10000 in
private theorem prime_223 : Nat.Prime 223 := by
  refine primeFromData 223 3 [(2, 1), (3, 1), (37, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_37

set_option maxRecDepth 10000 in
private theorem prime_2677 : Nat.Prime 2677 := by
  refine primeFromData 2677 2 [(2, 2), (3, 1), (223, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_223

set_option maxRecDepth 10000 in
private theorem prime_499033 : Nat.Prime 499033 := by
  refine primeFromData 499033 7 [(2, 3), (3, 2), (29, 1), (239, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29
  · exact prime_239

set_option maxRecDepth 10000 in
private theorem prime_77482857779 : Nat.Prime 77482857779 := by
  refine primeFromData 77482857779 2 [(2, 1), (29, 1), (2677, 1), (499033, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_29
  · exact prime_2677
  · exact prime_499033

set_option maxRecDepth 10000 in
private theorem prime_619862862233 : Nat.Prime 619862862233 := by
  refine primeFromData 619862862233 3 [(2, 3), (77482857779, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_77482857779

set_option maxRecDepth 10000 in
private theorem prime_191152515728455804990297 : Nat.Prime 191152515728455804990297 := by
  refine primeFromData 191152515728455804990297 5 [(2, 3), (3, 3), (1427679257, 1), (619862862233, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1427679257
  · exact prime_619862862233

set_option maxRecDepth 10000 in
private theorem prime_11111111111111111111011111111111111111111111111111111111111111 : Nat.Prime 11111111111111111111011111111111111111111111111111111111111111 := by
  refine primeFromData 11111111111111111111011111111111111111111111111111111111111111 13 [(2, 1), (3, 1), (5, 1), (11, 1), (41, 1), (101, 1), (271, 1), (3541, 1), (9091, 1), (27961, 1), (55897, 1), (3756629, 1), (830447, 1), (191152515728455804990297, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_41
  · exact prime_101
  · exact prime_271
  · exact prime_3541
  · exact prime_9091
  · exact prime_27961
  · exact prime_55897
  · exact prime_3756629
  · exact prime_830447
  · exact prime_191152515728455804990297

set_option maxRecDepth 10000 in
private theorem prime_4649 : Nat.Prime 4649 := by
  refine primeFromData 4649 3 [(2, 3), (7, 1), (83, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_83

set_option maxRecDepth 10000 in
private theorem prime_317 : Nat.Prime 317 := by
  refine primeFromData 317 2 [(2, 2), (79, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_79

set_option maxRecDepth 10000 in
private theorem prime_8243 : Nat.Prime 8243 := by
  refine primeFromData 8243 2 [(2, 1), (13, 1), (317, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_317

set_option maxRecDepth 10000 in
private theorem prime_16487 : Nat.Prime 16487 := by
  refine primeFromData 16487 5 [(2, 1), (8243, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_8243

set_option maxRecDepth 10000 in
private theorem prime_230819 : Nat.Prime 230819 := by
  refine primeFromData 230819 2 [(2, 1), (7, 1), (16487, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_16487

set_option maxRecDepth 10000 in
private theorem prime_197 : Nat.Prime 197 := by
  refine primeFromData 197 2 [(2, 2), (7, 2)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_7457 : Nat.Prime 7457 := by
  refine primeFromData 7457 3 [(2, 5), (233, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_233

set_option maxRecDepth 10000 in
private theorem prime_103583 : Nat.Prime 103583 := by
  refine primeFromData 103583 5 [(2, 1), (67, 1), (773, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_67
  · exact prime_773

set_option maxRecDepth 10000 in
private theorem prime_50979616447 : Nat.Prime 50979616447 := by
  refine primeFromData 50979616447 11 [(2, 1), (3, 1), (11, 1), (7457, 1), (103583, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_7457
  · exact prime_103583

set_option maxRecDepth 10000 in
private theorem prime_38163340872224201 : Nat.Prime 38163340872224201 := by
  refine primeFromData 38163340872224201 3 [(2, 3), (5, 2), (19, 1), (197, 1), (50979616447, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_19
  · exact prime_197
  · exact prime_50979616447

set_option maxRecDepth 10000 in
private theorem prime_7159 : Nat.Prime 7159 := by
  refine primeFromData 7159 3 [(2, 1), (3, 1), (1193, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1193

set_option maxRecDepth 10000 in
private theorem prime_85909 : Nat.Prime 85909 := by
  refine primeFromData 85909 2 [(2, 2), (3, 1), (7159, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7159

set_option maxRecDepth 10000 in
private theorem prime_81281 : Nat.Prime 81281 := by
  refine primeFromData 81281 3 [(2, 7), (5, 1), (127, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_127

set_option maxRecDepth 10000 in
private theorem prime_10729093 : Nat.Prime 10729093 := by
  refine primeFromData 10729093 2 [(2, 2), (3, 1), (11, 1), (81281, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_81281

set_option maxRecDepth 10000 in
private theorem prime_171665489 : Nat.Prime 171665489 := by
  refine primeFromData 171665489 3 [(2, 4), (10729093, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_10729093

set_option maxRecDepth 10000 in
private theorem prime_26894567796776941 : Nat.Prime 26894567796776941 := by
  refine primeFromData 26894567796776941 2 [(2, 2), (3, 1), (5, 1), (13, 1), (353, 1), (569, 1), (171665489, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_353
  · exact prime_569
  · exact prime_171665489

set_option maxRecDepth 10000 in
private theorem prime_316130717270707363570467521269 : Nat.Prime 316130717270707363570467521269 := by
  refine primeFromData 316130717270707363570467521269 2 [(2, 2), (3, 2), (37, 1), (139, 1), (739, 1), (85909, 1), (26894567796776941, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_37
  · exact prime_139
  · exact prime_739
  · exact prime_85909
  · exact prime_26894567796776941

set_option maxRecDepth 10000 in
private theorem prime_111111111111111111111111111111111111111111111111211111111111111 : Nat.Prime 111111111111111111111111111111111111111111111111211111111111111 := by
  refine primeFromData 111111111111111111111111111111111111111111111111211111111111111 7 [(2, 1), (3, 3), (5, 1), (7, 1), (19, 1), (239, 1), (4649, 1), (230819, 1), (38163340872224201, 1), (316130717270707363570467521269, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_19
  · exact prime_239
  · exact prime_4649
  · exact prime_230819
  · exact prime_38163340872224201
  · exact prime_316130717270707363570467521269

set_option maxRecDepth 10000 in
private theorem prime_701 : Nat.Prime 701 := by
  refine primeFromData 701 2 [(2, 2), (5, 2), (7, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_12619 : Nat.Prime 12619 := by
  refine primeFromData 12619 2 [(2, 1), (3, 2), (701, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_701

set_option maxRecDepth 10000 in
private theorem prime_34883 : Nat.Prime 34883 := by
  refine primeFromData 34883 2 [(2, 1), (107, 1), (163, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_107
  · exact prime_163

set_option maxRecDepth 10000 in
private theorem prime_10301 : Nat.Prime 10301 := by
  refine primeFromData 10301 2 [(2, 2), (5, 2), (103, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_103

set_option maxRecDepth 10000 in
private theorem prime_1622827 : Nat.Prime 1622827 := by
  refine primeFromData 1622827 2 [(2, 1), (3, 2), (89, 1), (1013, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_89
  · exact prime_1013

set_option maxRecDepth 10000 in
private theorem prime_11827 : Nat.Prime 11827 := by
  refine primeFromData 11827 2 [(2, 1), (3, 4), (73, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_73

set_option maxRecDepth 10000 in
private theorem prime_243683509 : Nat.Prime 243683509 := by
  refine primeFromData 243683509 2 [(2, 2), (3, 1), (17, 1), (101, 1), (11827, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_101
  · exact prime_11827

set_option maxRecDepth 10000 in
private theorem prime_974734037 : Nat.Prime 974734037 := by
  refine primeFromData 974734037 2 [(2, 2), (243683509, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_243683509

set_option maxRecDepth 10000 in
private theorem prime_322692241464770197 : Nat.Prime 322692241464770197 := by
  refine primeFromData 322692241464770197 2 [(2, 2), (3, 1), (17, 1), (1622827, 1), (974734037, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_1622827
  · exact prime_974734037

set_option maxRecDepth 10000 in
private theorem prime_170381503493398664017 : Nat.Prime 170381503493398664017 := by
  refine primeFromData 170381503493398664017 5 [(2, 4), (3, 1), (11, 1), (322692241464770197, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_322692241464770197

set_option maxRecDepth 10000 in
private theorem prime_1093 : Nat.Prime 1093 := by
  refine primeFromData 1093 5 [(2, 2), (3, 1), (7, 1), (13, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_1895263 : Nat.Prime 1895263 := by
  refine primeFromData 1895263 5 [(2, 1), (3, 1), (17, 2), (1093, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_1093

set_option maxRecDepth 10000 in
private theorem prime_11371579 : Nat.Prime 11371579 := by
  refine primeFromData 11371579 2 [(2, 1), (3, 1), (1895263, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1895263

set_option maxRecDepth 10000 in
private theorem prime_827 : Nat.Prime 827 := by
  refine primeFromData 827 2 [(2, 1), (7, 1), (59, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_59

set_option maxRecDepth 10000 in
private theorem prime_2969 : Nat.Prime 2969 := by
  refine primeFromData 2969 3 [(2, 3), (7, 1), (53, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_53

set_option maxRecDepth 10000 in
private theorem prime_112946699 : Nat.Prime 112946699 := by
  refine primeFromData 112946699 2 [(2, 1), (23, 1), (827, 1), (2969, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_827
  · exact prime_2969

set_option maxRecDepth 10000 in
private theorem prime_2833 : Nat.Prime 2833 := by
  refine primeFromData 2833 5 [(2, 4), (3, 1), (59, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_59

set_option maxRecDepth 10000 in
private theorem prime_25666981 : Nat.Prime 25666981 := by
  refine primeFromData 25666981 2 [(2, 2), (3, 1), (5, 1), (151, 1), (2833, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_151
  · exact prime_2833

set_option maxRecDepth 10000 in
private theorem prime_1186783788942399456730837 : Nat.Prime 1186783788942399456730837 := by
  refine primeFromData 1186783788942399456730837 2 [(2, 2), (3, 2), (11371579, 1), (112946699, 1), (25666981, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11371579
  · exact prime_112946699
  · exact prime_25666981

set_option maxRecDepth 10000 in
private theorem prime_36059581512075160041858641581732533272604699764882849 : Nat.Prime 36059581512075160041858641581732533272604699764882849 := by
  refine primeFromData 36059581512075160041858641581732533272604699764882849 3 [(2, 5), (541, 1), (10301, 1), (170381503493398664017, 1), (1186783788942399456730837, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_541
  · exact prime_10301
  · exact prime_170381503493398664017
  · exact prime_1186783788942399456730837

set_option maxRecDepth 10000 in
private theorem prime_1111111111111111111111111111111111111111111111111121111111111111 : Nat.Prime 1111111111111111111111111111111111111111111111111121111111111111 := by
  refine primeFromData 1111111111111111111111111111111111111111111111111121111111111111 7 [(2, 1), (5, 1), (7, 1), (12619, 1), (34883, 1), (36059581512075160041858641581732533272604699764882849, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_12619
  · exact prime_34883
  · exact prime_36059581512075160041858641581732533272604699764882849

set_option maxRecDepth 10000 in
private theorem prime_423133 : Nat.Prime 423133 := by
  refine primeFromData 423133 2 [(2, 2), (3, 1), (37, 1), (953, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_37
  · exact prime_953

set_option maxRecDepth 10000 in
private theorem prime_1811 : Nat.Prime 1811 := by
  refine primeFromData 1811 6 [(2, 1), (5, 1), (181, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_181

set_option maxRecDepth 10000 in
private theorem prime_10867 : Nat.Prime 10867 := by
  refine primeFromData 10867 2 [(2, 1), (3, 1), (1811, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1811

set_option maxRecDepth 10000 in
private theorem prime_4172929 : Nat.Prime 4172929 := by
  refine primeFromData 4172929 13 [(2, 7), (3, 1), (10867, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_10867

set_option maxRecDepth 10000 in
private theorem prime_467368049 : Nat.Prime 467368049 := by
  refine primeFromData 467368049 3 [(2, 4), (7, 1), (4172929, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_4172929

set_option maxRecDepth 10000 in
private theorem prime_2083 : Nat.Prime 2083 := by
  refine primeFromData 2083 2 [(2, 1), (3, 1), (347, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_347

set_option maxRecDepth 10000 in
private theorem prime_33329 : Nat.Prime 33329 := by
  refine primeFromData 33329 3 [(2, 4), (2083, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_2083

set_option maxRecDepth 10000 in
private theorem prime_272257 : Nat.Prime 272257 := by
  refine primeFromData 272257 5 [(2, 7), (3, 1), (709, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_709

set_option maxRecDepth 10000 in
private theorem prime_81197 : Nat.Prime 81197 := by
  refine primeFromData 81197 2 [(2, 2), (53, 1), (383, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_53
  · exact prime_383

set_option maxRecDepth 10000 in
private theorem prime_649577 : Nat.Prime 649577 := by
  refine primeFromData 649577 3 [(2, 3), (81197, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_81197

set_option maxRecDepth 10000 in
private theorem prime_295123 : Nat.Prime 295123 := by
  refine primeFromData 295123 2 [(2, 1), (3, 1), (101, 1), (487, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_101
  · exact prime_487

set_option maxRecDepth 10000 in
private theorem prime_683 : Nat.Prime 683 := by
  refine primeFromData 683 5 [(2, 1), (11, 1), (31, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_31

set_option maxRecDepth 10000 in
private theorem prime_1367 : Nat.Prime 1367 := by
  refine primeFromData 1367 5 [(2, 1), (683, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_683

set_option maxRecDepth 10000 in
private theorem prime_4002577 : Nat.Prime 4002577 := by
  refine primeFromData 4002577 5 [(2, 4), (3, 1), (61, 1), (1367, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_61
  · exact prime_1367

set_option maxRecDepth 10000 in
private theorem prime_4177 : Nat.Prime 4177 := by
  refine primeFromData 4177 5 [(2, 4), (3, 2), (29, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29

set_option maxRecDepth 10000 in
private theorem prime_94834609 : Nat.Prime 94834609 := by
  refine primeFromData 94834609 17 [(2, 4), (3, 1), (11, 1), (43, 1), (4177, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_43
  · exact prime_4177

set_option maxRecDepth 10000 in
private theorem prime_10837848813329644937 : Nat.Prime 10837848813329644937 := by
  refine primeFromData 10837848813329644937 3 [(2, 3), (43, 1), (83, 1), (4002577, 1), (94834609, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_43
  · exact prime_83
  · exact prime_4002577
  · exact prime_94834609

set_option maxRecDepth 10000 in
private theorem prime_6396996910672569605484503 : Nat.Prime 6396996910672569605484503 := by
  refine primeFromData 6396996910672569605484503 5 [(2, 1), (295123, 1), (10837848813329644937, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_295123
  · exact prime_10837848813329644937

set_option maxRecDepth 10000 in
private theorem prime_4525283855361410638832053239292705469 : Nat.Prime 4525283855361410638832053239292705469 := by
  refine primeFromData 4525283855361410638832053239292705469 2 [(2, 2), (272257, 1), (649577, 1), (6396996910672569605484503, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_272257
  · exact prime_649577
  · exact prime_6396996910672569605484503

set_option maxRecDepth 10000 in
private theorem prime_11764208477996555504167413188166153284951479 : Nat.Prime 11764208477996555504167413188166153284951479 := by
  refine primeFromData 11764208477996555504167413188166153284951479 6 [(2, 1), (3, 1), (13, 1), (33329, 1), (4525283855361410638832053239292705469, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_33329
  · exact prime_4525283855361410638832053239292705469

set_option maxRecDepth 10000 in
private theorem prime_6574621959237343852728468113083497698882314266929651580539119 : Nat.Prime 6574621959237343852728468113083497698882314266929651580539119 := by
  refine primeFromData 6574621959237343852728468113083497698882314266929651580539119 3 [(2, 1), (3, 2), (157, 1), (423133, 1), (467368049, 1), (11764208477996555504167413188166153284951479, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_157
  · exact prime_423133
  · exact prime_467368049
  · exact prime_11764208477996555504167413188166153284951479

set_option maxRecDepth 10000 in
private theorem prime_11111111111111111111111111111111111111111111111111111171111111111 : Nat.Prime 11111111111111111111111111111111111111111111111111111171111111111 := by
  refine primeFromData 11111111111111111111111111111111111111111111111111111171111111111 19 [(2, 1), (5, 1), (13, 2), (6574621959237343852728468113083497698882314266929651580539119, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_6574621959237343852728468113083497698882314266929651580539119

set_option maxRecDepth 10000 in
private theorem prime_389 : Nat.Prime 389 := by
  refine primeFromData 389 2 [(2, 2), (97, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_97

set_option maxRecDepth 10000 in
private theorem prime_9337 : Nat.Prime 9337 := by
  refine primeFromData 9337 5 [(2, 3), (3, 1), (389, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_389

set_option maxRecDepth 10000 in
private theorem prime_69857 : Nat.Prime 69857 := by
  refine primeFromData 69857 3 [(2, 5), (37, 1), (59, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_37
  · exact prime_59

set_option maxRecDepth 10000 in
private theorem prime_3851 : Nat.Prime 3851 := by
  refine primeFromData 3851 2 [(2, 1), (5, 2), (7, 1), (11, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_11

set_option maxRecDepth 10000 in
private theorem prime_7703 : Nat.Prime 7703 := by
  refine primeFromData 7703 5 [(2, 1), (3851, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_3851

set_option maxRecDepth 10000 in
private theorem prime_154061 : Nat.Prime 154061 := by
  refine primeFromData 154061 3 [(2, 2), (5, 1), (7703, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7703

set_option maxRecDepth 10000 in
private theorem prime_79803289879 : Nat.Prime 79803289879 := by
  refine primeFromData 79803289879 6 [(2, 1), (3, 1), (13, 1), (29, 1), (229, 1), (154061, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_29
  · exact prime_229
  · exact prime_154061

set_option maxRecDepth 10000 in
private theorem prime_435649553 : Nat.Prime 435649553 := by
  refine primeFromData 435649553 3 [(2, 4), (13, 2), (367, 1), (439, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_367
  · exact prime_439

set_option maxRecDepth 10000 in
private theorem prime_538462847509 : Nat.Prime 538462847509 := by
  refine primeFromData 538462847509 2 [(2, 2), (3, 1), (103, 1), (435649553, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_103
  · exact prime_435649553

set_option maxRecDepth 10000 in
private theorem prime_25013 : Nat.Prime 25013 := by
  refine primeFromData 25013 2 [(2, 2), (13, 2), (37, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_37

set_option maxRecDepth 10000 in
private theorem prime_877169 : Nat.Prime 877169 := by
  refine primeFromData 877169 3 [(2, 4), (73, 1), (751, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_73
  · exact prime_751

set_option maxRecDepth 10000 in
private theorem prime_28057982507118359 : Nat.Prime 28057982507118359 := by
  refine primeFromData 28057982507118359 11 [(2, 1), (19, 1), (73, 1), (461, 1), (25013, 1), (877169, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_73
  · exact prime_461
  · exact prime_25013
  · exact prime_877169

set_option maxRecDepth 10000 in
private theorem prime_39666956235447181464424690300239588415662101 : Nat.Prime 39666956235447181464424690300239588415662101 := by
  refine primeFromData 39666956235447181464424690300239588415662101 10 [(2, 2), (5, 2), (7, 1), (47, 1), (79803289879, 1), (538462847509, 1), (28057982507118359, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_47
  · exact prime_79803289879
  · exact prime_538462847509
  · exact prime_28057982507118359

set_option maxRecDepth 10000 in
private theorem prime_111111111111111111111111111111111111111111111111211111111111111111 : Nat.Prime 111111111111111111111111111111111111111111111111211111111111111111 := by
  refine primeFromData 111111111111111111111111111111111111111111111111211111111111111111 6 [(2, 1), (3, 1), (5, 1), (353, 1), (449, 1), (641, 1), (1409, 1), (9337, 1), (69857, 1), (39666956235447181464424690300239588415662101, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_353
  · exact prime_449
  · exact prime_641
  · exact prime_1409
  · exact prime_9337
  · exact prime_69857
  · exact prime_39666956235447181464424690300239588415662101

set_option maxRecDepth 10000 in
private theorem prime_14489 : Nat.Prime 14489 := by
  refine primeFromData 14489 3 [(2, 3), (1811, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_1811

set_option maxRecDepth 10000 in
private theorem prime_3823 : Nat.Prime 3823 := by
  refine primeFromData 3823 3 [(2, 1), (3, 1), (7, 2), (13, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_38231 : Nat.Prime 38231 := by
  refine primeFromData 38231 13 [(2, 1), (5, 1), (3823, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_3823

set_option maxRecDepth 10000 in
private theorem prime_3847 : Nat.Prime 3847 := by
  refine primeFromData 3847 5 [(2, 1), (3, 1), (641, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_641

set_option maxRecDepth 10000 in
private theorem prime_81619 : Nat.Prime 81619 := by
  refine primeFromData 81619 3 [(2, 1), (3, 1), (61, 1), (223, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_61
  · exact prime_223

set_option maxRecDepth 10000 in
private theorem prime_1873 : Nat.Prime 1873 := by
  refine primeFromData 1873 10 [(2, 4), (3, 2), (13, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13

set_option maxRecDepth 10000 in
private theorem prime_804472231 : Nat.Prime 804472231 := by
  refine primeFromData 804472231 3 [(2, 1), (3, 1), (5, 1), (103, 1), (139, 1), (1873, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_103
  · exact prime_139
  · exact prime_1873

set_option maxRecDepth 10000 in
private theorem prime_67488295383480945863941 : Nat.Prime 67488295383480945863941 := by
  refine primeFromData 67488295383480945863941 2 [(2, 2), (3, 1), (5, 1), (61, 1), (73, 1), (3847, 1), (81619, 1), (804472231, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_61
  · exact prime_73
  · exact prime_3847
  · exact prime_81619
  · exact prime_804472231

set_option maxRecDepth 10000 in
private theorem prime_11821 : Nat.Prime 11821 := by
  refine primeFromData 11821 2 [(2, 2), (3, 1), (5, 1), (197, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_197

set_option maxRecDepth 10000 in
private theorem prime_4637 : Nat.Prime 4637 := by
  refine primeFromData 4637 2 [(2, 2), (19, 1), (61, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_61

set_option maxRecDepth 10000 in
private theorem prime_37097 : Nat.Prime 37097 := by
  refine primeFromData 37097 3 [(2, 3), (4637, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_4637

set_option maxRecDepth 10000 in
private theorem prime_1291 : Nat.Prime 1291 := by
  refine primeFromData 1291 2 [(2, 1), (3, 1), (5, 1), (43, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_43

set_option maxRecDepth 10000 in
private theorem prime_46477 : Nat.Prime 46477 := by
  refine primeFromData 46477 2 [(2, 2), (3, 2), (1291, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1291

set_option maxRecDepth 10000 in
private theorem prime_13793258153 : Nat.Prime 13793258153 := by
  refine primeFromData 13793258153 3 [(2, 3), (37097, 1), (46477, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_37097
  · exact prime_46477

set_option maxRecDepth 10000 in
private theorem prime_14621 : Nat.Prime 14621 := by
  refine primeFromData 14621 2 [(2, 2), (5, 1), (17, 1), (43, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_17
  · exact prime_43

set_option maxRecDepth 10000 in
private theorem prime_23539811 : Nat.Prime 23539811 := by
  refine primeFromData 23539811 2 [(2, 1), (5, 1), (7, 1), (23, 1), (14621, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_23
  · exact prime_14621

set_option maxRecDepth 10000 in
private theorem prime_64452002519 : Nat.Prime 64452002519 := by
  refine primeFromData 64452002519 7 [(2, 1), (37, 2), (23539811, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_37
  · exact prime_23539811

set_option maxRecDepth 10000 in
private theorem prime_9928444276036837 : Nat.Prime 9928444276036837 := by
  refine primeFromData 9928444276036837 2 [(2, 2), (3, 2), (11, 1), (389, 1), (64452002519, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_389
  · exact prime_64452002519

set_option maxRecDepth 10000 in
private theorem prime_19426006535847638805855822516973 : Nat.Prime 19426006535847638805855822516973 := by
  refine primeFromData 19426006535847638805855822516973 2 [(2, 2), (3, 1), (11821, 1), (13793258153, 1), (9928444276036837, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11821
  · exact prime_13793258153
  · exact prime_9928444276036837

set_option maxRecDepth 10000 in
private theorem prime_1111111111111111111111111111111117111111111111111111111111111111111 : Nat.Prime 1111111111111111111111111111111117111111111111111111111111111111111 := by
  refine primeFromData 1111111111111111111111111111111117111111111111111111111111111111111 3 [(2, 1), (3, 2), (5, 1), (17, 1), (14489, 1), (38231, 1), (67488295383480945863941, 1), (19426006535847638805855822516973, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_17
  · exact prime_14489
  · exact prime_38231
  · exact prime_67488295383480945863941
  · exact prime_19426006535847638805855822516973

set_option maxRecDepth 10000 in
private theorem prime_2741 : Nat.Prime 2741 := by
  refine primeFromData 2741 2 [(2, 2), (5, 1), (137, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_137

set_option maxRecDepth 10000 in
private theorem prime_5483 : Nat.Prime 5483 := by
  refine primeFromData 5483 2 [(2, 1), (2741, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_2741

set_option maxRecDepth 10000 in
private theorem prime_4691 : Nat.Prime 4691 := by
  refine primeFromData 4691 2 [(2, 1), (5, 1), (7, 1), (67, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_67

set_option maxRecDepth 10000 in
private theorem prime_52501 : Nat.Prime 52501 := by
  refine primeFromData 52501 10 [(2, 2), (3, 1), (5, 4), (7, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7

set_option maxRecDepth 10000 in
private theorem prime_117230322917 : Nat.Prime 117230322917 := by
  refine primeFromData 117230322917 2 [(2, 2), (7, 1), (17, 1), (4691, 1), (52501, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_17
  · exact prime_4691
  · exact prime_52501

set_option maxRecDepth 10000 in
private theorem prime_2789 : Nat.Prime 2789 := by
  refine primeFromData 2789 2 [(2, 2), (17, 1), (41, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_41

set_option maxRecDepth 10000 in
private theorem prime_10337 : Nat.Prime 10337 := by
  refine primeFromData 10337 3 [(2, 5), (17, 1), (19, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_19

set_option maxRecDepth 10000 in
private theorem prime_57680461 : Nat.Prime 57680461 := by
  refine primeFromData 57680461 2 [(2, 2), (3, 2), (5, 1), (31, 1), (10337, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_31
  · exact prime_10337

set_option maxRecDepth 10000 in
private theorem prime_321741611459 : Nat.Prime 321741611459 := by
  refine primeFromData 321741611459 2 [(2, 1), (2789, 1), (57680461, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2789
  · exact prime_57680461

set_option maxRecDepth 10000 in
private theorem prime_62417872623047 : Nat.Prime 62417872623047 := by
  refine primeFromData 62417872623047 5 [(2, 1), (97, 1), (321741611459, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_97
  · exact prime_321741611459

set_option maxRecDepth 10000 in
private theorem prime_769 : Nat.Prime 769 := by
  refine primeFromData 769 11 [(2, 8), (3, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_3

set_option maxRecDepth 10000 in
private theorem prime_25609 : Nat.Prime 25609 := by
  refine primeFromData 25609 7 [(2, 3), (3, 1), (11, 1), (97, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_97

set_option maxRecDepth 10000 in
private theorem prime_5503 : Nat.Prime 5503 := by
  refine primeFromData 5503 3 [(2, 1), (3, 1), (7, 1), (131, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_131

set_option maxRecDepth 10000 in
private theorem prime_436960213 : Nat.Prime 436960213 := by
  refine primeFromData 436960213 2 [(2, 2), (3, 1), (13, 1), (509, 1), (5503, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_509
  · exact prime_5503

set_option maxRecDepth 10000 in
private theorem prime_18127 : Nat.Prime 18127 := by
  refine primeFromData 18127 3 [(2, 1), (3, 2), (19, 1), (53, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_53

set_option maxRecDepth 10000 in
private theorem prime_331 : Nat.Prime 331 := by
  refine primeFromData 331 3 [(2, 1), (3, 1), (5, 1), (11, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11

set_option maxRecDepth 10000 in
private theorem prime_4269901 : Nat.Prime 4269901 := by
  refine primeFromData 4269901 6 [(2, 2), (3, 1), (5, 2), (43, 1), (331, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_43
  · exact prime_331

set_option maxRecDepth 10000 in
private theorem prime_13932089176861 : Nat.Prime 13932089176861 := by
  refine primeFromData 13932089176861 2 [(2, 2), (3, 2), (5, 1), (18127, 1), (4269901, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_18127
  · exact prime_4269901

set_option maxRecDepth 10000 in
private theorem prime_26375444102041081179156997753661 : Nat.Prime 26375444102041081179156997753661 := by
  refine primeFromData 26375444102041081179156997753661 2 [(2, 2), (5, 1), (11, 1), (769, 1), (25609, 1), (436960213, 1), (13932089176861, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_769
  · exact prime_25609
  · exact prime_436960213
  · exact prime_13932089176861

set_option maxRecDepth 10000 in
private theorem prime_11111111111111111111111111111111111111116111111111111111111111111111 : Nat.Prime 11111111111111111111111111111111111111116111111111111111111111111111 := by
  refine primeFromData 11111111111111111111111111111111111111116111111111111111111111111111 6 [(2, 1), (3, 5), (5, 1), (29, 1), (149, 1), (5483, 1), (117230322917, 1), (62417872623047, 1), (26375444102041081179156997753661, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_29
  · exact prime_149
  · exact prime_5483
  · exact prime_117230322917
  · exact prime_62417872623047
  · exact prime_26375444102041081179156997753661

set_option maxRecDepth 10000 in
private theorem prime_8761 : Nat.Prime 8761 := by
  refine primeFromData 8761 23 [(2, 3), (3, 1), (5, 1), (73, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_73

set_option maxRecDepth 10000 in
private theorem prime_4663 : Nat.Prime 4663 := by
  refine primeFromData 4663 3 [(2, 1), (3, 2), (7, 1), (37, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_37

set_option maxRecDepth 10000 in
private theorem prime_811 : Nat.Prime 811 := by
  refine primeFromData 811 3 [(2, 1), (3, 4), (5, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_9733 : Nat.Prime 9733 := by
  refine primeFromData 9733 2 [(2, 2), (3, 1), (811, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_811

set_option maxRecDepth 10000 in
private theorem prime_6421 : Nat.Prime 6421 := by
  refine primeFromData 6421 6 [(2, 2), (3, 1), (5, 1), (107, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_107

set_option maxRecDepth 10000 in
private theorem prime_143188301 : Nat.Prime 143188301 := by
  refine primeFromData 143188301 2 [(2, 2), (5, 2), (223, 1), (6421, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_223
  · exact prime_6421

set_option maxRecDepth 10000 in
private theorem prime_26375285044201 : Nat.Prime 26375285044201 := by
  refine primeFromData 26375285044201 37 [(2, 3), (3, 1), (5, 2), (307, 1), (143188301, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_307
  · exact prime_143188301

set_option maxRecDepth 10000 in
private theorem prime_9020347485116743 : Nat.Prime 9020347485116743 := by
  refine primeFromData 9020347485116743 3 [(2, 1), (3, 2), (19, 1), (26375285044201, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_26375285044201

set_option maxRecDepth 10000 in
private theorem prime_5610656135742614147 : Nat.Prime 5610656135742614147 := by
  refine primeFromData 5610656135742614147 2 [(2, 1), (311, 1), (9020347485116743, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_311
  · exact prime_9020347485116743

set_option maxRecDepth 10000 in
private theorem prime_4068569 : Nat.Prime 4068569 := by
  refine primeFromData 4068569 3 [(2, 3), (7, 2), (97, 1), (107, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_97
  · exact prime_107

set_option maxRecDepth 10000 in
private theorem prime_14866551127 : Nat.Prime 14866551127 := by
  refine primeFromData 14866551127 5 [(2, 1), (3, 2), (7, 1), (29, 1), (4068569, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_29
  · exact prime_4068569

set_option maxRecDepth 10000 in
private theorem prime_59466204509 : Nat.Prime 59466204509 := by
  refine primeFromData 59466204509 2 [(2, 2), (14866551127, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_14866551127

set_option maxRecDepth 10000 in
private theorem prime_1999 : Nat.Prime 1999 := by
  refine primeFromData 1999 3 [(2, 1), (3, 3), (37, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_37

set_option maxRecDepth 10000 in
private theorem prime_21871 : Nat.Prime 21871 := by
  refine primeFromData 21871 6 [(2, 1), (3, 7), (5, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5

set_option maxRecDepth 10000 in
private theorem prime_42406121 : Nat.Prime 42406121 := by
  refine primeFromData 42406121 3 [(2, 3), (5, 1), (29, 1), (139, 1), (263, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_29
  · exact prime_139
  · exact prime_263

set_option maxRecDepth 10000 in
private theorem prime_1854928544783 : Nat.Prime 1854928544783 := by
  refine primeFromData 1854928544783 5 [(2, 1), (21871, 1), (42406121, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_21871
  · exact prime_42406121

set_option maxRecDepth 10000 in
private theorem prime_22259142537397 : Nat.Prime 22259142537397 := by
  refine primeFromData 22259142537397 2 [(2, 2), (3, 1), (1854928544783, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1854928544783

set_option maxRecDepth 10000 in
private theorem prime_273294591275920055627 : Nat.Prime 273294591275920055627 := by
  refine primeFromData 273294591275920055627 2 [(2, 1), (37, 1), (83, 1), (1999, 1), (22259142537397, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_37
  · exact prime_83
  · exact prime_1999
  · exact prime_22259142537397

set_option maxRecDepth 10000 in
private theorem prime_33218662962499625438201869326060293 : Nat.Prime 33218662962499625438201869326060293 := by
  refine primeFromData 33218662962499625438201869326060293 5 [(2, 2), (7, 1), (73, 1), (59466204509, 1), (273294591275920055627, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_73
  · exact prime_59466204509
  · exact prime_273294591275920055627

set_option maxRecDepth 10000 in
private theorem prime_1268817613412979238798209235373942599145201587845121688290276351 : Nat.Prime 1268817613412979238798209235373942599145201587845121688290276351 := by
  refine primeFromData 1268817613412979238798209235373942599145201587845121688290276351 12 [(2, 1), (3, 1), (5, 2), (4663, 1), (9733, 1), (5610656135742614147, 1), (33218662962499625438201869326060293, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_4663
  · exact prime_9733
  · exact prime_5610656135742614147
  · exact prime_33218662962499625438201869326060293

set_option maxRecDepth 10000 in
private theorem prime_111161111111111111111111111111111111111111111111111111111111111111111 : Nat.Prime 111161111111111111111111111111111111111111111111111111111111111111111 := by
  refine primeFromData 111161111111111111111111111111111111111111111111111111111111111111111 29 [(2, 1), (5, 1), (8761, 1), (1268817613412979238798209235373942599145201587845121688290276351, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_8761
  · exact prime_1268817613412979238798209235373942599145201587845121688290276351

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
private theorem prime_930101 : Nat.Prime 930101 := by
  refine primeFromData 930101 2 [(2, 2), (5, 2), (71, 1), (131, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_71
  · exact prime_131

set_option maxRecDepth 10000 in
private theorem prime_53881 : Nat.Prime 53881 := by
  refine primeFromData 53881 31 [(2, 3), (3, 1), (5, 1), (449, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_449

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
private theorem prime_2441 : Nat.Prime 2441 := by
  refine primeFromData 2441 6 [(2, 3), (5, 1), (61, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_61

set_option maxRecDepth 10000 in
private theorem prime_8704607 : Nat.Prime 8704607 := by
  refine primeFromData 8704607 5 [(2, 1), (1783, 1), (2441, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_1783
  · exact prime_2441

set_option maxRecDepth 10000 in
private theorem prime_10515165257 : Nat.Prime 10515165257 := by
  refine primeFromData 10515165257 3 [(2, 3), (151, 1), (8704607, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_151
  · exact prime_8704607

set_option maxRecDepth 10000 in
private theorem prime_105381577173509563 : Nat.Prime 105381577173509563 := by
  refine primeFromData 105381577173509563 12 [(2, 1), (3, 1), (31, 1), (53881, 1), (10515165257, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_31
  · exact prime_53881
  · exact prime_10515165257

set_option maxRecDepth 10000 in
private theorem prime_8081 : Nat.Prime 8081 := by
  refine primeFromData 8081 3 [(2, 4), (5, 1), (101, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_101

set_option maxRecDepth 10000 in
private theorem prime_96973 : Nat.Prime 96973 := by
  refine primeFromData 96973 2 [(2, 2), (3, 1), (8081, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_8081

set_option maxRecDepth 10000 in
private theorem prime_557369 : Nat.Prime 557369 := by
  refine primeFromData 557369 3 [(2, 3), (7, 1), (37, 1), (269, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_37
  · exact prime_269

set_option maxRecDepth 10000 in
private theorem prime_1579 : Nat.Prime 1579 := by
  refine primeFromData 1579 3 [(2, 1), (3, 1), (263, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_263

set_option maxRecDepth 10000 in
private theorem prime_37897 : Nat.Prime 37897 := by
  refine primeFromData 37897 5 [(2, 3), (3, 1), (1579, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1579

set_option maxRecDepth 10000 in
private theorem prime_28574339 : Nat.Prime 28574339 := by
  refine primeFromData 28574339 2 [(2, 1), (13, 1), (29, 1), (37897, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_29
  · exact prime_37897

set_option maxRecDepth 10000 in
private theorem prime_810967 : Nat.Prime 810967 := by
  refine primeFromData 810967 5 [(2, 1), (3, 1), (13, 1), (37, 1), (281, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_37
  · exact prime_281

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
private theorem prime_419317 : Nat.Prime 419317 := by
  refine primeFromData 419317 2 [(2, 2), (3, 1), (83, 1), (421, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_83
  · exact prime_421

set_option maxRecDepth 10000 in
private theorem prime_815122057177 : Nat.Prime 815122057177 := by
  refine primeFromData 815122057177 23 [(2, 3), (3, 2), (7, 2), (19, 1), (29, 1), (419317, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_19
  · exact prime_29
  · exact prime_419317

set_option maxRecDepth 10000 in
private theorem prime_6610370893426601591 : Nat.Prime 6610370893426601591 := by
  refine primeFromData 6610370893426601591 11 [(2, 1), (5, 1), (810967, 1), (815122057177, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_810967
  · exact prime_815122057177

set_option maxRecDepth 10000 in
private theorem prime_20418585714773423976964213015604139827 : Nat.Prime 20418585714773423976964213015604139827 := by
  refine primeFromData 20418585714773423976964213015604139827 2 [(2, 1), (96973, 1), (557369, 1), (28574339, 1), (6610370893426601591, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_96973
  · exact prime_557369
  · exact prime_28574339
  · exact prime_6610370893426601591

set_option maxRecDepth 10000 in
private theorem prime_1111111111111111111111111111111111111111111171111111111111111111111111 : Nat.Prime 1111111111111111111111111111111111111111111171111111111111111111111111 := by
  refine primeFromData 1111111111111111111111111111111111111111111171111111111111111111111111 3 [(2, 1), (3, 1), (5, 1), (13, 1), (67, 1), (21247, 1), (930101, 1), (105381577173509563, 1), (20418585714773423976964213015604139827, 1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_67
  · exact prime_21247
  · exact prime_930101
  · exact prime_105381577173509563
  · exact prime_20418585714773423976964213015604139827

private theorem boundedWitness (n : ℕ) (hn : 30 < n) (hcap : n ≤ 70) :
    ∃ p : ℕ, IsCandidate n p ∧ p < 12 * 10 ^ (n - 2) := by
  interval_cases n
  · exact ⟨1111111111111811111111111111111, ⟨prime_1111111111111811111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨11111111111111111011111111111111, ⟨prime_11111111111111111011111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨111111111111111111101111111111111, ⟨prime_111111111111111111101111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨1111111111111111111111111117111111, ⟨prime_1111111111111111111111111117111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨11111111611111111111111111111111111, ⟨prime_11111111611111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨111111111111311111111111111111111111, ⟨prime_111111111111311111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨1111111111111111111111111118111111111, ⟨prime_1111111111111111111111111118111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨11111111111111111111111111110111111111, ⟨prime_11111111111111111111111111110111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨111111111111111111111111111111111115111, ⟨prime_111111111111111111111111111111111115111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨1111211111111111111111111111111111111111, ⟨prime_1111211111111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨11111111111111111111111111111111111611111, ⟨prime_11111111111111111111111111111111111611111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨111111111111112111111111111111111111111111, ⟨prime_111111111111112111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨1111111111111111111111111111111111141111111, ⟨prime_1111111111111111111111111111111111141111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨11111111111111711111111111111111111111111111, ⟨prime_11111111111111711111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨111111111151111111111111111111111111111111111, ⟨prime_111111111151111111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨1111111111111111111111111111171111111111111111, ⟨prime_1111111111111111111111111111171111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨11111117111111111111111111111111111111111111111, ⟨prime_11111117111111111111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨111111111111111111111111111111111113111111111111, ⟨prime_111111111111111111111111111111111113111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨1111181111111111111111111111111111111111111111111, ⟨prime_1111181111111111111111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨11111111111111111111111111111111117111111111111111, ⟨prime_11111111111111111111111111111111117111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨111111111111111111111111111111111116111111111111111, ⟨prime_111111111111111111111111111111111116111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨1111111111111111111111111111111111111111211111111111, ⟨prime_1111111111111111111111111111111111111111211111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨11111111111111111111111111911111111111111111111111111, ⟨prime_11111111111111111111111111911111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨111111211111111111111111111111111111111111111111111111, ⟨prime_111111211111111111111111111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨1111111111211111111111111111111111111111111111111111111, ⟨prime_1111111111211111111111111111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨11111111131111111111111111111111111111111111111111111111, ⟨prime_11111111131111111111111111111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨111111111111111111111111115111111111111111111111111111111, ⟨prime_111111111111111111111111115111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨1111111112111111111111111111111111111111111111111111111111, ⟨prime_1111111112111111111111111111111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨11111111111111911111111111111111111111111111111111111111111, ⟨prime_11111111111111911111111111111111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨111111111111111111111111111151111111111111111111111111111111, ⟨prime_111111111111111111111111111151111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨1111111111111111111111111111111111111117111111111111111111111, ⟨prime_1111111111111111111111111111111111111117111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨11111111111111111111011111111111111111111111111111111111111111, ⟨prime_11111111111111111111011111111111111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨111111111111111111111111111111111111111111111111211111111111111, ⟨prime_111111111111111111111111111111111111111111111111211111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨1111111111111111111111111111111111111111111111111121111111111111, ⟨prime_1111111111111111111111111111111111111111111111111121111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨11111111111111111111111111111111111111111111111111111171111111111, ⟨prime_11111111111111111111111111111111111111111111111111111171111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨111111111111111111111111111111111111111111111111211111111111111111, ⟨prime_111111111111111111111111111111111111111111111111211111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨1111111111111111111111111111111117111111111111111111111111111111111, ⟨prime_1111111111111111111111111111111117111111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨11111111111111111111111111111111111111116111111111111111111111111111, ⟨prime_11111111111111111111111111111111111111116111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨111161111111111111111111111111111111111111111111111111111111111111111, ⟨prime_111161111111111111111111111111111111111111111111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨1111111111111111111111111111111111111111111171111111111111111111111111, ⟨prime_1111111111111111111111111111111111111111111171111111111111111111111111, by decide +kernel, 1, by decide +kernel⟩, by decide +kernel⟩

theorem computed : OMA.R_oeis_a241100_R1_H1_R1_H2_R1.H1 := by
  intro n hn hcap
  obtain ⟨w, hw, hsmall⟩ := boundedWitness n hn hcap
  exact least_of_witness (by omega) hw hsmall

end A241100Finite

theorem OMA.solution : OMA.R_oeis_a241100_R1_H1_R1_H2_R1.H1 := A241100Finite.computed
