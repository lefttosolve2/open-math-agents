import OMAStatements.S_oeis_a000225
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Factorization.Basic

-- Reduction of Chai Wah Wu's conjecture into the cofactor-three tail,
-- the remaining prime odd cofactors, and the composite odd cofactors.
-- Uses the binary Lucas trace certificate described in desk note 1104011 by @viftode4.


namespace MersenneFinite

private lemma cast_mod_of_zero {K : Type*} [Ring K] {N x : ℕ} (hN : (N : K) = 0) :
    ((x % N : ℕ) : K) = x := by
  have h := congrArg (fun n : ℕ => (n : K)) (Nat.mod_add_div x N)
  simpa [hN] using h

theorem tracePair_correct {K : Type*} [CommRing K] {N P : ℕ}
    (hN : 2 ≤ N) (hP : P ≤ N) (hn : (N : K) = 0) {z w : K}
    (hzw : z * w = 1) (hsum : z + w = P) {pair : ℕ → ℕ → ℕ × ℕ}
    (hBase : ∀ index, pair 0 index = (2 % N, P % N))
    (hStep : ∀ fuel index,
      let (a, b) := pair fuel (index / 2)
      let middle := (a * b + N - P) % N
      pair (fuel + 1) index =
        if index % 2 = 0 then ((a * a + N - 2) % N, middle)
        else (middle, (b * b + N - 2) % N))
    {fuel index : ℕ} (hindex : index < 2 ^ fuel) :
    ((pair fuel index).1 : K) = z ^ index + w ^ index ∧
    ((pair fuel index).2 : K) = z ^ (index + 1) + w ^ (index + 1) := by
  induction fuel generalizing index with
  | zero =>
    have hi : index = 0 := by simpa using hindex
    subst index
    simp [hBase, cast_mod_of_zero hn, hsum, one_add_one_eq_two]
  | succ fuel ih =>
    have hHalf : index / 2 < 2 ^ fuel := by rw [pow_succ] at hindex; omega
    let k := index / 2
    let a := (pair fuel k).1
    let b := (pair fuel k).2
    obtain ⟨ha, hb⟩ := ih (index := k) hHalf
    change (a : K) = _ at ha
    change (b : K) = _ at hb
    have hMiddle : (((a * b + N - P) % N : ℕ) : K) = z ^ (2 * k + 1) + w ^ (2 * k + 1) := by
      rw [cast_mod_of_zero hn, Nat.cast_sub (by omega : P ≤ a * b + N),
        Nat.cast_add, Nat.cast_mul, hn, add_zero, ha, hb, ← hsum]
      have hProd : z ^ k * w ^ k = 1 := by rw [← mul_pow, hzw, one_pow]
      rw [mul_comm 2 k]
      simp only [pow_succ _ k, pow_add _ (k * 2) 1, pow_mul _ k 2, pow_one]
      linear_combination (z + w) * hProd
    have hDouble (i : ℕ) (c : ℕ) (hc : (c : K) = z ^ i + w ^ i) :
        (((c * c + N - 2) % N : ℕ) : K) = z ^ (2 * i) + w ^ (2 * i) := by
      rw [cast_mod_of_zero hn, Nat.cast_sub (by omega : 2 ≤ c * c + N),
        Nat.cast_add, Nat.cast_mul, hn, add_zero, Nat.cast_two, hc,
        mul_comm 2 i, pow_mul, pow_mul]
      have hProd : z ^ i * w ^ i = 1 := by rw [← mul_pow, hzw, one_pow]
      linear_combination 2 * hProd
    change ((pair (fuel + 1) index).1 : K) = _ ∧
      ((pair (fuel + 1) index).2 : K) = _
    rw [hStep fuel index]
    by_cases hParity : index % 2 = 0
    · have hEq : 2 * k = index := by dsimp [k]; omega
      have hd := hDouble k a ha
      rw [hEq] at hMiddle hd
      constructor
      · simpa [hParity, a, b, k] using hd
      · simpa [hParity, a, b, k] using hMiddle
    · have hEq : 2 * k + 1 = index := by dsimp [k]; omega
      have hEq' : 2 * (k + 1) = index + 1 := by omega
      have hd := hDouble (k + 1) b hb
      rw [hEq] at hMiddle
      rw [hEq'] at hd
      constructor
      · simpa [hParity, a, b, k] using hMiddle
      · simpa [hParity, a, b, k] using hd

private theorem prime_divisor_restriction {N P s u : ℕ}
    (hLength : N + 1 = 4 * (2 ^ s * u))
    (hTrace : ∀ (K : Type) [CommRing K], (N : K) = 0 → ∀ z w : K,
      z * w = 1 → z + w = P → z ^ (2 ^ s * u) + w ^ (2 ^ s * u) = 0)
    {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) :
    2 ^ (s + 2) ∣ p - 1 ∨ 2 ^ (s + 2) ∣ p + 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let f : Polynomial (ZMod p) :=
    Polynomial.X ^ 2 - Polynomial.C (P : ZMod p) * Polynomial.X + 1
  let K := f.SplittingField
  let _ : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have hn : (N : K) = 0 := (CharP.cast_eq_zero_iff K p N).mpr hpN
  have ht : (2 : K) ≠ 0 := by
    intro ht
    have hp2 : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using ht)
    have he : p = 2 := ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp hp2).resolve_left hp.ne_one
    rw [he] at hpN
    have hTwo : 2 ∣ 4 * (2 ^ s * u) := ⟨2 * (2 ^ s * u), by omega⟩
    rw [← hLength] at hTwo
    omega
  let g := f.map (algebraMap (ZMod p) K)
  have hForm : g = Polynomial.X ^ 2 - Polynomial.C (P : K) * Polynomial.X + 1 := by
    simp [g, f, Polynomial.C_eq_natCast]
  have hCoeff : g.coeff 2 = 1 := by
    simp [hForm, Polynomial.coeff_X_pow, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_one]
  have hDeg : g.degree ≠ 0 := by
    intro h
    have hc : g.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_degree_lt (by rw [h]; decide)
    exact one_ne_zero (hCoeff.symm.trans hc)
  obtain ⟨z, hz⟩ := (Polynomial.SplittingField.splits f).exists_eval_eq_zero hDeg
  have hzEq : z ^ 2 - (P : K) * z + 1 = 0 := by
    change g.eval z = 0 at hz
    rw [hForm] at hz
    simpa using hz
  let w := (P : K) - z
  have hzw : z * w = 1 := by
    dsimp [w]
    linear_combination -hzEq
  have hsum : z + w = P := by dsimp [w]; ring
  let e := 2 ^ s * u
  have h0 : z ^ e + w ^ e = 0 := hTrace K hn z w hzw hsum
  have hProd : z ^ e * w ^ e = 1 := by rw [← mul_pow, hzw, one_pow]
  have hNeg : (z ^ u) ^ (2 ^ (s + 1)) = -1 := by
    rw [pow_succ, pow_mul, ← pow_mul z u (2 ^ s), mul_comm u (2 ^ s)]
    change (z ^ e) ^ 2 = -1
    have hw : w ^ e = -z ^ e := eq_neg_of_add_eq_zero_right h0
    rw [hw] at hProd
    linear_combination -hProd
  have hNegOne : (-1 : K) ≠ 1 := by
    intro h
    apply ht
    calc
      (2 : K) = 1 + 1 := by norm_num
      _ = -1 + 1 := congrArg (· + 1) h.symm
      _ = 0 := neg_add_cancel _
  have hOrder : orderOf (z ^ u) = 2 ^ (s + 2) := by
    apply orderOf_eq_prime_pow (n := s + 1)
    · rwa [hNeg]
    · rw [pow_succ, pow_mul, hNeg, neg_one_sq]
  have hdOrder : 2 ^ (s + 2) ∣ orderOf z := hOrder ▸ orderOf_pow_dvd (x := z) u
  have hFrob := congrArg (frobenius K p) hzEq
  simp only [map_sub, map_mul, map_pow, map_add, map_one, map_zero] at hFrob
  have hParameter : frobenius K p (P : K) = (P : K) := map_natCast _ _
  rw [hParameter] at hFrob
  change (z ^ p) ^ 2 - (P : K) * z ^ p + 1 = 0 at hFrob
  have hFactor : (z ^ p - z) * (z ^ p - w) = 0 := by
    linear_combination hFrob - (z ^ p) * hsum + hzw
  rcases mul_eq_zero.mp hFactor with hFixed | hInverted
  · left
    apply hdOrder.trans
    apply orderOf_dvd_of_pow_eq_one
    have hFix := sub_eq_zero.mp hFixed
    have hz0 : z ≠ 0 := by intro he; simp [he] at hzw
    apply mul_left_cancel₀ hz0
    calc
      z * z ^ (p - 1) = z ^ ((p - 1) + 1) := (pow_succ' z (p - 1)).symm
      _ = z * 1 := by rw [Nat.sub_add_cancel hp.one_le, hFix, mul_one]
  · right
    apply hdOrder.trans
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ, sub_eq_zero.mp hInverted, mul_comm, hzw]

private theorem prime_of_zero_trace {N P s u : ℕ} (hN : 2 ≤ N)
    (hLength : N + 1 = 4 * (2 ^ s * u))
    (hBound : N < (2 ^ (s + 2) - 1) ^ 2)
    (hTrace : ∀ (K : Type) [CommRing K], (N : K) = 0 → ∀ z w : K,
      z * w = 1 → z + w = P → z ^ (2 ^ s * u) + w ^ (2 ^ s * u) = 0) :
    N.Prime := by
  by_contra hPrime
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hpSq : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hPrime
  have hpBound : 2 ^ (s + 2) - 1 ≤ p := by
    have hpp := hp.two_le
    rcases prime_divisor_restriction hLength hTrace hp hpN with h | h
    · have := Nat.le_of_dvd (by omega : 0 < p - 1) h
      omega
    · have := Nat.le_of_dvd (by omega : 0 < p + 1) h
      omega
  have hSq := Nat.pow_le_pow_left hpBound 2
  omega

private theorem prime_of_trace {N P s u : ℕ} (hN : 2 ≤ N) (hP : P ≤ N)
    (hLength : N + 1 = 4 * (2 ^ s * u))
    (hBound : N < (2 ^ (s + 2) - 1) ^ 2) :
    let index := 2 ^ s * u
    let pair : ℕ → ℕ → ℕ × ℕ :=
      Nat.rec (fun _ => (2 % N, P % N)) (fun _ previous index =>
        let (a, b) := previous (index / 2)
        let middle := (a * b + N - P) % N
        if index % 2 = 0 then ((a * a + N - 2) % N, middle)
        else (middle, (b * b + N - 2) % N))
    (pair (index.log2 + 1) index).1 = 0 → N.Prime := by
  intro index pair hTrace
  apply prime_of_zero_trace hN hLength hBound
  intro K _ hn z w hzw hsum
  have h := (tracePair_correct hN hP hn hzw hsum (pair := pair)
    (by intro; rfl) (by intros; rfl) (Nat.lt_log2_self (n := index))).1
  rw [hTrace] at h
  simpa using h.symm

set_option maxRecDepth 40000 in
set_option maxHeartbeats 1200000 in
theorem cofactor_three_bounded (s : ℕ) (hs : s ≤ 12) :
    ∃ j k : ℕ, j < k ∧ k < 3 * 2 ^ s ∧
      (2 ^ (3 * 2 ^ s) - 2 ^ j - 2 ^ k - 1).Prime := by
  interval_cases s
  · exact ⟨0, 2, by decide, by decide, by norm_num⟩
  · exact ⟨1, 3, by decide, by decide, by norm_num⟩
  · exact ⟨4, 8, by decide, by decide, by norm_num⟩
  · exact ⟨2, 10, by decide, by decide, by norm_num⟩
  · refine ⟨31, 47, by decide, by decide, ?_⟩
    let N : ℕ := 2 ^ 48 - 2 ^ 31 - 2 ^ 47 - 1
    change N.Prime
    apply prime_of_trace (P := 5) (s := 29) (u := (N + 1) / 2 ^ 31) <;> decide +kernel
  · refine ⟨58, 90, by decide, by decide, ?_⟩
    let N : ℕ := 2 ^ 96 - 2 ^ 58 - 2 ^ 90 - 1
    change N.Prime
    apply prime_of_trace (P := 3) (s := 56) (u := (N + 1) / 2 ^ 58) <;> decide +kernel
  · refine ⟨104, 168, by decide, by decide, ?_⟩
    let N : ℕ := 2 ^ 192 - 2 ^ 104 - 2 ^ 168 - 1
    change N.Prime
    apply prime_of_trace (P := 3) (s := 102) (u := (N + 1) / 2 ^ 104) <;> decide +kernel
  · refine ⟨195, 323, by decide, by decide, ?_⟩
    let N : ℕ := 2 ^ 384 - 2 ^ 195 - 2 ^ 323 - 1
    change N.Prime
    apply prime_of_trace (P := 5) (s := 193) (u := (N + 1) / 2 ^ 195) <;> decide +kernel
  · refine ⟨484, 740, by decide, by decide, ?_⟩
    let N : ℕ := 2 ^ 768 - 2 ^ 484 - 2 ^ 740 - 1
    change N.Prime
    apply prime_of_trace (P := 3) (s := 482) (u := (N + 1) / 2 ^ 484) <;> decide +kernel
  · refine ⟨986, 1498, by decide, by decide, ?_⟩
    let N : ℕ := 2 ^ 1536 - 2 ^ 986 - 2 ^ 1498 - 1
    change N.Prime
    apply prime_of_trace (P := 3) (s := 984) (u := (N + 1) / 2 ^ 986) <;> decide +kernel
  · refine ⟨1938, 2962, by decide, by decide, ?_⟩
    let N : ℕ := 2 ^ 3072 - 2 ^ 1938 - 2 ^ 2962 - 1
    change N.Prime
    apply prime_of_trace (P := 3) (s := 1936) (u := (N + 1) / 2 ^ 1938) <;> decide +kernel
  · refine ⟨3172, 5220, by decide, by decide, ?_⟩
    let N : ℕ := 2 ^ 6144 - 2 ^ 3172 - 2 ^ 5220 - 1
    change N.Prime
    apply prime_of_trace (P := 3) (s := 3170) (u := (N + 1) / 2 ^ 3172) <;> decide +kernel
  · refine ⟨8165, 12261, by decide, by decide, ?_⟩
    let N : ℕ := 2 ^ 12288 - 2 ^ 8165 - 2 ^ 12261 - 1
    change N.Prime
    apply prime_of_trace (P := 5) (s := 8163) (u := (N + 1) / 2 ^ 8165) <;> decide +kernel

end MersenneFinite

namespace MersenneResidues

private theorem mod_two_ne_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  intro h
  have hpdvd : p ∣ 2 :=
    (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  exact hp2 ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp hpdvd |>.resolve_left hp.ne_one)

private theorem pow_ne_neg_one_before {p s j : ℕ} [Fact p.Prime]
    (h2 : (2 : ZMod p) ≠ 0) (hF : (2 : ZMod p) ^ (2 ^ s) = -1)
    (hj : j < 2 ^ s) : (2 : ZMod p) ^ j ≠ -1 := by
  have hneg : (-1 : ZMod p) ≠ 1 := by
    intro h
    apply h2
    calc
      (2 : ZMod p) = 1 + 1 := by norm_num
      _ = -1 + 1 := congrArg (· + 1) h.symm
      _ = 0 := neg_add_cancel _
  intro h
  have hOrder : orderOf (2 : ZMod p) = 2 ^ (s + 1) := by
    apply orderOf_eq_prime_pow
    · rw [hF]
      exact hneg
    · rw [pow_succ, pow_mul, hF, neg_one_sq]
  have divides : orderOf (2 : ZMod p) ∣ j + j := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_add, h, ← sq, neg_one_sq]
  rw [hOrder] at divides
  have jump : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [pow_succ]; omega
  rw [jump] at divides
  by_cases hj0 : j = 0
  · subst j
    exact hneg (by simpa using h.symm)
  · have := Nat.le_of_dvd (by omega : 0 < j + j) divides
    omega

theorem cofactor_three_coprime_four_stride (s j b : ℕ) (hb : b = 1 ∨ b = 2)
    (hj : j + 2 ^ s * b < 3 * 2 ^ s) :
    (2 ^ (4 * 2 ^ s) - 1).Coprime
      (2 ^ (3 * 2 ^ s) - 2 ^ j - 2 ^ (j + 2 ^ s * b) - 1) := by
  let D := 2 ^ s
  change j + D * b < 3 * D at hj
  change (2 ^ (4 * D) - 1).Coprime (2 ^ (3 * D) - 2 ^ j - 2 ^ (j + D * b) - 1)
  apply Nat.coprime_of_dvd
  intro p hp hpM hpN
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hEven : 2 ∣ 2 ^ (4 * D) := by
      have hD : 0 < D := Nat.two_pow_pos s
      simpa using pow_dvd_pow (2 : ℕ) (show 1 ≤ 4 * D by omega)
    have hBad : 2 ∣ 1 := by
      simpa [Nat.sub_sub_self Nat.one_le_two_pow] using Nat.dvd_sub hEven hpM
    norm_num at hBad
  let _ : Fact p.Prime := ⟨hp⟩
  let x : ZMod p := 2 ^ D
  let y : ZMod p := 2 ^ j
  have hTwo := mod_two_ne_zero hp hp2
  have hy : y ≠ 0 := pow_ne_zero _ hTwo
  have hx4 : x ^ 4 = 1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hpM
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_one,
      Nat.cast_two, sub_eq_zero, mul_comm 4 D, pow_mul] at h
    exact h
  have hN : x ^ 3 - 1 = y * (1 + x ^ b) := by
    have hD : 0 < D := Nat.two_pow_pos s
    have hjk : j < j + D * b := by
      rcases hb with rfl | rfl <;> omega
    have hPair : (2 : ℕ) ^ j < 2 ^ (j + D * b) :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hjk
    have hLength : (2 : ℕ) ^ (j + D * b + 1) ≤ 2 ^ (3 * D) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at hLength
    have hNat : 2 ^ (3 * D) - 2 ^ j - 2 ^ (j + D * b) - 1 =
      2 ^ (3 * D) - (2 ^ j + 2 ^ (j + D * b) + 1) := by omega
    rw [hNat] at hpN
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hpN
    rw [Nat.cast_sub (by omega), sub_eq_zero, Nat.cast_add, Nat.cast_add,
      Nat.cast_one, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_two, mul_comm 3 D,
      pow_mul, pow_add, pow_mul] at h
    change x ^ 3 = y + y * x ^ b + 1 at h
    rw [h]
    ring
  have hxSq : (x ^ 2) ^ 2 = 1 ^ 2 := by simpa [← pow_mul] using hx4
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hxSq) with hx2 | hx2
  · have hxSq' : x ^ 2 = 1 ^ 2 := by simpa using hx2
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hxSq') with hx | hx
    · apply (mul_ne_zero hy hTwo)
      simpa [hx, show (1 : ZMod p) + 1 = 2 by norm_num, eq_comm] using hN
    · rcases hb with rfl | rfl
      · simp [hx, show (1 : ZMod p) + -1 = 0 by simp] at hN
        exact hTwo (by linear_combination -hN)
      · have hyNeg : y = -1 := by
          have hMul : (y + 1) * 2 = 0 := by
            rw [hx] at hN
            linear_combination -hN
          exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hMul).resolve_right hTwo)
        have hj' : j < 2 ^ s := by change j < D; omega
        exact pow_ne_neg_one_before hTwo hx hj' hyNeg
  · rcases hb with rfl | rfl
    · have hx3 : x ^ 3 = -x := by rw [pow_succ, hx2]; ring
      have hxAdd : x + 1 ≠ 0 := by
        intro h
        have hxneg : x = -1 := eq_neg_of_add_eq_zero_left h
        rw [hxneg, neg_one_sq] at hx2
        apply hTwo
        linear_combination hx2
      have hMul : (x + 1) * (y + 1) = 0 := by
        rw [hx3, pow_one] at hN
        linear_combination -hN
      have hyNeg : y = -1 :=
        eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hMul).resolve_left hxAdd)
      have hj' : j < 2 ^ (s + 1) := by
        rw [pow_succ]
        change j < D * 2
        omega
      have hF : (2 : ZMod p) ^ (2 ^ (s + 1)) = -1 := by
        rw [pow_succ, pow_mul]
        exact hx2
      exact pow_ne_neg_one_before hTwo hF hj' hyNeg
    · have hx3 : x ^ 3 = -x := by rw [pow_succ, hx2]; ring
      have hxneg : x = -1 := by
        rw [hx3, hx2, add_neg_cancel, mul_zero] at hN
        apply eq_neg_of_add_eq_zero_left
        linear_combination -hN
      rw [hxneg, neg_one_sq] at hx2
      apply hTwo
      linear_combination hx2


end MersenneResidues

namespace MersenneKnown

open OMA.S_oeis_a000225

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/de24f3f17177586c19b5bf4eae4816abbf975f9b/proofs/oeis-a000225.R1.H2.lean (via LTS Wiki)
/-!
# The Fermat divisor for A000225

The divisor argument follows the proof by @ehsanmok. For its size, put
`k-j = 2^t u` with `u` odd. Since `t < n` and `n ≥ 3`,
the exponent gap `2^n - 2^t` is at least four. This bounds the Fermat
divisor directly, without decomposing the outer power into a square.
Shorter proof: @William7743.
-/

private lemma double_pow_le {a b : ℕ} (h : a < b) : 2 * 2^a ≤ 2^b := by
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) h

theorem mersenne_allComposite (n : ℕ) (hn : 3 ≤ n) : AllComposite (2 ^ n - 1) := by
  intro j k hjk hk hprime
  rw [Nat.sub_add_cancel Nat.one_le_two_pow] at hprime
  obtain ⟨t, u, hu, hd⟩ := Nat.exists_eq_two_pow_mul_odd (n := k-j) (by omega)
  have step := Nat.le_mul_of_pos_right (2^t) hu.pos
  have ht : t < n := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have hF := Finset.dvd_prod_of_mem Nat.fermatNumber (Finset.mem_range.mpr ht)
  rw [Nat.prod_fermatNumber] at hF
  simp only [Nat.fermatNumber] at hF
  have hsum := (hu.nat_add_dvd_pow_add_pow (2^(2^t)) 1).mul_left (2^j)
  rw [one_pow, ← pow_mul, ← hd, Nat.mul_add, mul_one, ← pow_add,
    Nat.add_sub_of_le hjk.le] at hsum
  have divisor : 2^(2^t)+1 ∣ 2^(2^n)-2^j-2^k-1 := by
    convert Nat.dvd_sub hF hsum using 1
    omega
  have gap : 2^t+4 ≤ 2^n := by
    have half := double_pow_le ht
    have eight := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    omega
  have room : 16 * 2^(2^t) ≤ 2^(2^n) := by
    simpa [pow_add, Nat.mul_comm, Nat.reducePow] using Nat.pow_le_pow_right (by decide : 0 < 2) gap
  have below := double_pow_le hjk
  have above := double_pow_le (show k < 2^n by omega)
  have positive := Nat.one_le_two_pow (n := 2^t)
  rcases hprime.eq_one_or_self_of_dvd _ divisor with h | h <;> omega

end MersenneKnown

namespace OMA.R_oeis_a000225_R3

open OMA.S_oeis_a000225

private lemma exclude_allComposite_with_stride {m s u : ℕ}
    (hLen : m + 1 = 2 ^ s * u) (hAll : AllComposite m)
    (hWitness : ∃ j b : ℕ, 0 < b ∧ j + 2 ^ s * b < 2 ^ s * u ∧
      (2 ^ (2 ^ s * u) - 2 ^ j - 2 ^ (j + 2 ^ s * b) - 1).Prime) : False := by
  obtain ⟨j, b, hb, hk, hp⟩ := hWitness
  have hGap := Nat.mul_pos (Nat.two_pow_pos s) hb
  exact hAll j (j + 2 ^ s * b) (by omega) (by omega) (hLen.symm ▸ hp)

private lemma not_allComposite_three : ¬ AllComposite 3 := by
  intro h
  exact h 1 3 (by norm_num) le_rfl (by norm_num [Nat.prime_five])

private lemma allComposite_zero : AllComposite 0 := by
  intro j k hjk hk
  omega

private lemma allComposite_one : AllComposite 1 := by
  intro j k hjk hk
  have hk1 : k = 1 := by omega
  have hj0 : j = 0 := by omega
  subst hk1
  subst hj0
  norm_num

/-- The cofactor-three tail has only the two displayed gap choices.
The bounded certificate above covers all preceding lengths in this family. -/
def H1 : Prop := ∀ s : ℕ, 12 < s →
    ∃ j b : ℕ, 0 < j ∧ (b = 1 ∨ b = 2) ∧ j + 2 ^ s * b < 3 * 2 ^ s ∧
      (2 ^ (3 * 2 ^ s) - 2 ^ j - 2 ^ (j + 2 ^ s * b) - 1).Prime

/-- A prime odd cofactor of at least five gives one cyclotomic factor of the
repunit in the cofactor variable. The witnesses here use only stride gaps. -/
def H2 : Prop := ∀ s u : ℕ, u.Prime → 5 ≤ u →
    ∃ j b : ℕ, 0 < j ∧ 0 < b ∧ j + 2 ^ s * b < 2 ^ s * u ∧
      (2 ^ (2 ^ s * u) - 2 ^ j - 2 ^ (j + 2 ^ s * b) - 1).Prime

/-- Composite odd cofactors have additional nontrivial odd divisors.
This case is independent of the prime-cofactor inputs. -/
def H3 : Prop := ∀ s u : ℕ, Odd u → 1 < u → ¬ u.Prime →
    ∃ j b : ℕ, 0 < j ∧ 0 < b ∧ j + 2 ^ s * b < 2 ^ s * u ∧
      (2 ^ (2 ^ s * u) - 2 ^ j - 2 ^ (j + 2 ^ s * b) - 1).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a000225.main := by
  intro hthree hprime hcomposite m
  constructor
  · intro hAll
    refine ⟨?_, fun hm => not_allComposite_three (hm ▸ hAll)⟩
    obtain ⟨s, u, hOdd, hLen⟩ := Nat.exists_eq_two_pow_mul_odd (n := m + 1) (by omega)
    by_cases hOne : u = 1
    · refine ⟨s, ?_⟩
      simp only [hOne, mul_one] at hLen
      omega
    exfalso
    by_cases hIsThree : u = 3
    · subst u
      have hLen' : m + 1 = 3 * 2 ^ s := hLen.trans (Nat.mul_comm _ _)
      by_cases hs : s ≤ 12
      · obtain ⟨j, k, hjk, hk, hp⟩ := MersenneFinite.cofactor_three_bounded s hs
        exact hAll j k hjk (by omega) (hLen'.symm ▸ hp)
      · obtain ⟨j, b, hj, hb, hk, hp⟩ := hthree s (by omega)
        have hbp : 0 < b := by rcases hb with rfl | rfl <;> decide
        have hGap := Nat.mul_pos (Nat.two_pow_pos s) hbp
        exact hAll j (j + 2 ^ s * b) (by omega) (by omega) (hLen'.symm ▸ hp)
    · by_cases hP : u.Prime
      · have hu : 5 ≤ u := by have := Nat.odd_iff.mp hOdd; omega
        obtain ⟨j, b, hj, hb, hk, hp⟩ := hprime s u hP hu
        exact exclude_allComposite_with_stride hLen hAll ⟨j, b, hb, hk, hp⟩
      · have hu : 1 < u := by have := hOdd.pos; omega
        obtain ⟨j, b, hj, hb, hk, hp⟩ := hcomposite s u hOdd hu hP
        exact exclude_allComposite_with_stride hLen hAll ⟨j, b, hb, hk, hp⟩
  · rintro ⟨⟨n, rfl⟩, hn⟩
    rcases Nat.lt_or_ge n 3 with hn' | hn'
    · interval_cases n
      · simpa using allComposite_zero
      · simpa using allComposite_one
      · exact absurd (by norm_num) hn
    · exact MersenneKnown.mersenne_allComposite n hn'

end OMA.R_oeis_a000225_R3
