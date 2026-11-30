-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directed integer enclosures for the exponential

The finite Fourier quadrature for 234446.a1 evaluates the exponential on
`[0,1]` by the positive Taylor series. The proof below certifies the
integer recurrences for lower and upper rounded terms and sums. The
error after including term `k` is at most `2 / (k+1)!`. In particular,
`k = 145` reproduces the elementary exponential enclosure in
`complex_second_234446.py`.
-/

open scoped BigOperators

namespace LeftToSolve.BSD

private def roundUp (num den : ℤ) : ℤ := -((-num) / den)

private theorem floor_div_le {den : ℤ} (hden : 0 < den) (num : ℤ) :
    ((num / den : ℤ) : ℝ) ≤ (num : ℝ) / (den : ℝ) := by
  have hden' : 0 < (den : ℝ) := by exact_mod_cast hden
  exact (le_div_iff₀ hden').mpr (by exact_mod_cast Int.ediv_mul_le num hden.ne')

private theorem le_roundUp {den : ℤ} (hden : 0 < den) (num : ℤ) :
    (num : ℝ) / (den : ℝ) ≤ (roundUp num den : ℝ) := by
  have h := floor_div_le hden (-num)
  unfold roundUp
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

private structure TaylorBounds where
  termLow : ℤ
  termHigh : ℤ
  sumLow : ℤ
  sumHigh : ℤ

private def roundedTaylor (scale lo hi : ℤ) : ℕ → TaylorBounds
  | 0 => ⟨scale, scale, scale, scale⟩
  | k + 1 =>
    let previous := roundedTaylor scale lo hi k
    let denominator := (k + 1 : ℤ) * scale
    let newLow := previous.termLow * lo / denominator
    let newHigh := roundUp (previous.termHigh * hi) denominator
    ⟨newLow, newHigh, previous.sumLow + newLow, previous.sumHigh + newHigh⟩

private noncomputable def taylorTerm (x : ℝ) (k : ℕ) : ℝ := x ^ k / (k.factorial : ℝ)

private theorem taylorTerm_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : 0 ≤ taylorTerm x k := by
  unfold taylorTerm
  positivity

private theorem taylorTerm_succ (x : ℝ) (k : ℕ) :
    taylorTerm x (k + 1) = taylorTerm x k * x / ((k : ℝ) + 1) := by
  unfold taylorTerm
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hfact : (k.factorial : ℝ) ≠ 0 := by positivity
  have hsucc : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private theorem roundedTaylor_sound {scale lo hi : ℤ} (hs : 0 < scale) (hlo0 : 0 ≤ lo)
    {x : ℝ} (hx : 0 ≤ x) (hlo : (lo : ℝ) ≤ (scale : ℝ) * x)
    (hhi : (scale : ℝ) * x ≤ (hi : ℝ)) (k : ℕ) :
    let bounds := roundedTaylor scale lo hi k
    (bounds.termLow : ℝ) ≤ (scale : ℝ) * taylorTerm x k ∧
    (scale : ℝ) * taylorTerm x k ≤ (bounds.termHigh : ℝ) ∧
    (bounds.sumLow : ℝ) ≤ (scale : ℝ) * ∑ j ∈ Finset.range (k + 1), taylorTerm x j ∧
    (scale : ℝ) * (∑ j ∈ Finset.range (k + 1), taylorTerm x j) ≤ (bounds.sumHigh : ℝ) := by
  have hs' : 0 < (scale : ℝ) := by exact_mod_cast hs
  have hlo' : 0 ≤ (lo : ℝ) := by exact_mod_cast hlo0
  induction k with
  | zero => simp [roundedTaylor, taylorTerm]
  | succ k ih =>
    let b := roundedTaylor scale lo hi k
    let d : ℤ := (k + 1 : ℤ) * scale
    obtain ⟨termLo, termHi, sumLo, sumHi⟩ := ih
    change (b.termLow : ℝ) ≤ _ at termLo
    change _ ≤ (b.termHigh : ℝ) at termHi
    have hd : 0 < d := by dsimp [d]; positivity
    have hden : (d : ℝ) = ((k : ℝ) + 1) * scale := by simp [d]
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    have term0 := taylorTerm_nonneg hx k
    have nextEq : (scale : ℝ) * taylorTerm x (k + 1) =
        ((scale : ℝ) * taylorTerm x k) * ((scale : ℝ) * x) / (d : ℝ) := by
      rw [hden, taylorTerm_succ]
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    have nextLo : ((b.termLow * lo / d : ℤ) : ℝ) ≤ (scale : ℝ) * taylorTerm x (k + 1) := by
      refine (floor_div_le hd _).trans ?_
      rw [nextEq, Int.cast_mul]
      exact div_le_div_of_nonneg_right
        (mul_le_mul termLo hlo hlo' (mul_nonneg hs'.le term0)) hd'.le
    have nextHi : (scale : ℝ) * taylorTerm x (k + 1) ≤
        (roundUp (b.termHigh * hi) d : ℝ) := by
      refine le_trans ?_ (le_roundUp hd _)
      rw [nextEq]
      refine div_le_div_of_nonneg_right ?_ hd'.le
      simpa only [Int.cast_mul] using
        mul_le_mul termHi hhi (mul_nonneg hs'.le hx) ((mul_nonneg hs'.le term0).trans termHi)
    refine ⟨nextLo, nextHi, ?_, ?_⟩
    · simp only [roundedTaylor, Int.cast_add]
      rw [Finset.sum_range_succ, mul_add]
      exact add_le_add sumLo nextLo
    · simp only [roundedTaylor, Int.cast_add]
      rw [Finset.sum_range_succ, mul_add]
      exact add_le_add sumHi nextHi

private theorem exp_le_taylor_add {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    Real.exp x ≤ (∑ j ∈ Finset.range (k + 1), taylorTerm x j) +
      2 / ((k + 1).factorial : ℝ) := by
  have bound := Real.exp_bound' hx hx1 (n := k + 1) (by omega)
  refine bound.trans ?_
  apply add_le_add_right
  have mPos : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  have factPos : 0 < ((k + 1).factorial : ℝ) := by positivity
  have powLe : x ^ (k + 1) ≤ 1 := pow_le_one₀ hx hx1
  have htail : x ^ (k + 1) * (((k + 1 : ℕ) : ℝ) + 1) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
    have mulBound := mul_le_mul_of_nonneg_right powLe
      (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1)
    have hNat : 0 ≤ (k : ℝ) := by positivity
    push_cast at mulBound ⊢
    linarith
  refine (div_le_div_of_nonneg_right htail (mul_nonneg factPos.le mPos.le)).trans_eq ?_
  field_simp

/-- Enclose a scaled exponential using directed rounding of all Taylor terms. -/
def roundedExp (scale lo hi : ℤ) (k : ℕ) : ℤ × ℤ :=
  let bounds := roundedTaylor scale lo hi k
  (bounds.sumLow, bounds.sumHigh + roundUp (2 * scale) ((k + 1).factorial : ℤ))

/-- Soundness of the positive exponential enclosure for every point in the input interval. -/
theorem roundedExp_sound {scale lo hi : ℤ} (hs : 0 < scale) (hlo0 : 0 ≤ lo)
    {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hlo : (lo : ℝ) ≤ (scale : ℝ) * x)
    (hhi : (scale : ℝ) * x ≤ (hi : ℝ)) (k : ℕ) :
    ((roundedExp scale lo hi k).1 : ℝ) ≤ (scale : ℝ) * Real.exp x ∧
      (scale : ℝ) * Real.exp x ≤ ((roundedExp scale lo hi k).2 : ℝ) := by
  have hs' : 0 < (scale : ℝ) := by exact_mod_cast hs
  obtain ⟨_, _, sumLo, sumHi⟩ := roundedTaylor_sound hs hlo0 hx hlo hhi k
  have lower : (∑ j ∈ Finset.range (k + 1), taylorTerm x j) ≤ Real.exp x :=
    Real.sum_le_exp_of_nonneg hx _
  have upper := exp_le_taylor_add hx hx1 k
  have roundedError : (scale : ℝ) * (2 / ((k + 1).factorial : ℝ)) ≤
      (roundUp (2 * scale) ((k + 1).factorial : ℤ) : ℝ) := by
    refine le_trans (le_of_eq ?_) (le_roundUp (by positivity) _)
    push_cast
    ring
  refine ⟨sumLo.trans (mul_le_mul_of_nonneg_left lower hs'.le), ?_⟩
  have h := mul_le_mul_of_nonneg_left upper hs'.le
  rw [mul_add] at h
  simpa only [roundedExp, Int.cast_add] using h.trans (add_le_add sumHi roundedError)

private theorem roundedExp_pos {scale lo hi : ℤ} (hs : 0 < scale) (hlo : 0 ≤ lo) (k : ℕ) :
    0 < (roundedExp scale lo hi k).1 := by
  suffices h : ∀ k, 0 ≤ (roundedTaylor scale lo hi k).termLow ∧
      scale ≤ (roundedTaylor scale lo hi k).sumLow from hs.trans_le (h k).2
  intro k
  induction k with
  | zero => exact ⟨hs.le, le_rfl⟩
  | succ k ih =>
    have hd : (0 : ℤ) ≤ (k + 1 : ℤ) * scale := by positivity
    have hLow : 0 ≤ (roundedTaylor scale lo hi k).termLow * lo / ((k + 1 : ℤ) * scale) :=
      Int.ediv_nonneg (mul_nonneg ih.1 hlo) hd
    exact ⟨hLow, ih.2.trans (le_add_of_nonneg_right hLow)⟩

private def reciprocalBounds (scale : ℤ) (bounds : ℤ × ℤ) : ℤ × ℤ :=
  (scale * scale / bounds.2, roundUp (scale * scale) bounds.1)

private theorem reciprocalBounds_sound {scale : ℤ} (hs : 0 < scale) {y : ℝ} (hy : 0 < y)
    {b : ℤ × ℤ} (b0 : 0 < b.1) (blo : (b.1 : ℝ) ≤ (scale : ℝ) * y)
    (bhi : (scale : ℝ) * y ≤ (b.2 : ℝ)) :
    0 ≤ (reciprocalBounds scale b).1 ∧
    ((reciprocalBounds scale b).1 : ℝ) ≤ (scale : ℝ) * (1 / y) ∧
    (scale : ℝ) * (1 / y) ≤ ((reciprocalBounds scale b).2 : ℝ) := by
  have hs' : 0 < (scale : ℝ) := by exact_mod_cast hs
  have b0' : 0 < (b.1 : ℝ) := by exact_mod_cast b0
  have b2 : 0 < b.2 := by exact_mod_cast (mul_pos hs' hy).trans_le bhi
  have value : (scale : ℝ) * (1 / y) =
      ((scale : ℝ) * scale) / ((scale : ℝ) * y) := by field_simp
  refine ⟨Int.ediv_nonneg (mul_nonneg hs.le hs.le) b2.le, ?_, ?_⟩
  · rw [value]
    refine (floor_div_le b2 _).trans ?_
    rw [Int.cast_mul]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos hs' hy) bhi
  · rw [value]
    refine (div_le_div_of_nonneg_left (by positivity) b0' blo).trans ?_
    simpa only [reciprocalBounds, Int.cast_mul] using le_roundUp b0 (scale * scale)

private def squareBounds (scale : ℤ) (b : ℤ × ℤ) : ℤ × ℤ :=
  (b.1 * b.1 / scale, roundUp (b.2 * b.2) scale)

private theorem squareBounds_sound {scale : ℤ} (hs : 0 < scale) {y : ℝ} (hy : 0 ≤ y)
    {b : ℤ × ℤ} (b0 : 0 ≤ b.1) (blo : (b.1 : ℝ) ≤ (scale : ℝ) * y)
    (bhi : (scale : ℝ) * y ≤ (b.2 : ℝ)) :
    0 ≤ (squareBounds scale b).1 ∧
    ((squareBounds scale b).1 : ℝ) ≤ (scale : ℝ) * y ^ 2 ∧
    (scale : ℝ) * y ^ 2 ≤ ((squareBounds scale b).2 : ℝ) := by
  have hs' : 0 < (scale : ℝ) := by exact_mod_cast hs
  have b0' : 0 ≤ (b.1 : ℝ) := by exact_mod_cast b0
  have value : (scale : ℝ) * y ^ 2 = ((scale : ℝ) * y) ^ 2 / (scale : ℝ) := by field_simp
  refine ⟨Int.ediv_nonneg (mul_nonneg b0 b0) hs.le, ?_, ?_⟩
  · rw [value]
    refine (floor_div_le hs _).trans ?_
    rw [Int.cast_mul, ← pow_two]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ b0' blo 2) hs'.le
  · rw [value]
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hs'.le hy) bhi 2) hs'.le).trans ?_
    simpa only [squareBounds, Int.cast_mul, pow_two] using le_roundUp hs (b.2 * b.2)

private def repeatedSquare (scale : ℤ) (b : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => b
  | n + 1 => squareBounds scale (repeatedSquare scale b n)

private theorem repeatedSquare_sound {scale : ℤ} (hs : 0 < scale) {y : ℝ} (hy : 0 ≤ y)
    {b : ℤ × ℤ} (b0 : 0 ≤ b.1) (blo : (b.1 : ℝ) ≤ (scale : ℝ) * y)
    (bhi : (scale : ℝ) * y ≤ (b.2 : ℝ)) (n : ℕ) :
    0 ≤ (repeatedSquare scale b n).1 ∧
    ((repeatedSquare scale b n).1 : ℝ) ≤ (scale : ℝ) * y ^ (2 ^ n : ℕ) ∧
    (scale : ℝ) * y ^ (2 ^ n : ℕ) ≤ ((repeatedSquare scale b n).2 : ℝ) := by
  induction n with
  | zero => simpa [repeatedSquare] using And.intro b0 (And.intro blo bhi)
  | succ n ih =>
    obtain ⟨nonneg, low, high⟩ := ih
    simpa only [repeatedSquare, pow_succ (2 : ℕ) n, pow_mul] using
      squareBounds_sound hs (pow_nonneg hy _) nonneg low high

/-- Enclose a negative exponential by range reduction, reciprocal, and repeated squaring. -/
def roundedExpNeg (scale lo hi : ℤ) (k bits : ℕ) : ℤ × ℤ :=
  let denom : ℤ := 2 ^ bits
  let small := roundedExp scale (lo / denom) (roundUp hi denom) k
  repeatedSquare scale (reciprocalBounds scale small) bits

/-- Soundness of the negative exponential enclosure, with input at most `2^bits`. -/
theorem roundedExpNeg_sound {scale lo hi : ℤ} (hs : 0 < scale) (hlo0 : 0 ≤ lo)
    {x : ℝ} (hx : 0 ≤ x) (k bits : ℕ) (hxMax : x ≤ (2 : ℝ) ^ bits)
    (hlo : (lo : ℝ) ≤ (scale : ℝ) * x) (hhi : (scale : ℝ) * x ≤ (hi : ℝ)) :
    ((roundedExpNeg scale lo hi k bits).1 : ℝ) ≤ (scale : ℝ) * Real.exp (-x) ∧
    (scale : ℝ) * Real.exp (-x) ≤ ((roundedExpNeg scale lo hi k bits).2 : ℝ) := by
  let denom : ℤ := 2 ^ bits
  let arg : ℝ := x / (denom : ℝ)
  have hden : 0 < denom := by dsimp [denom]; positivity
  have hden' : 0 < (denom : ℝ) := by exact_mod_cast hden
  have harg0 : 0 ≤ arg := div_nonneg hx hden'.le
  have harg1 : arg ≤ 1 := by
    apply (div_le_iff₀ hden').mpr
    simpa [denom] using hxMax
  have lowSmall : ((lo / denom : ℤ) : ℝ) ≤ (scale : ℝ) * arg := by
    refine (floor_div_le hden lo).trans ?_
    rw [show arg = x / (denom : ℝ) from rfl, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hlo hden'.le
  have highSmall : (scale : ℝ) * arg ≤ (roundUp hi denom : ℝ) := by
    refine le_trans ?_ (le_roundUp hden hi)
    rw [show arg = x / (denom : ℝ) from rfl, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hhi hden'.le
  have loSmall0 : 0 ≤ lo / denom := Int.ediv_nonneg hlo0 hden.le
  obtain ⟨low, high⟩ := roundedExp_sound hs loSmall0 harg0 harg1 lowSmall highSmall k
  have small0 := roundedExp_pos (hi := roundUp hi denom) hs loSmall0 k
  obtain ⟨b0, blo, bhi⟩ := reciprocalBounds_sound hs (Real.exp_pos arg) small0 low high
  have pow := (repeatedSquare_sound hs (by positivity : 0 ≤ 1 / Real.exp arg) b0 blo bhi bits).2
  have expEq : (1 / Real.exp arg) ^ (2 ^ bits : ℕ) = Real.exp (-x) := by
    rw [one_div, ← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1
    have castDenom : ((2 ^ bits : ℕ) : ℝ) = (denom : ℝ) := by simp [denom]
    rw [castDenom]
    dsimp [arg]
    field_simp
  simpa only [roundedExpNeg, denom, expEq] using pow

end LeftToSolve.BSD
