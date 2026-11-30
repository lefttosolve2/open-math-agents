-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Directed bounds for the omitted Fourier terms

The second-derivative certificate for 234446.a1 cuts each Fourier sum after
a different number of terms. Under the coefficient bound `|aₙ| ≤ 2n`,
the omitted terms are bounded by the sum of a weighted geometric series.
This file proves that bound, the rounding of its rational factor, and
the right-to-left binary powering used in `complex_second_234446.py`.
The first omitted index `m` equals the prefix length plus one.
-/

namespace LeftToSolve.BSD

private def ceilQuotient (num den : ℤ) : ℤ := -((-num) / den)

private theorem le_ceilQuotient {den : ℤ} (hden : 0 < den) (num : ℤ) :
    (num : ℝ) / (den : ℝ) ≤ (ceilQuotient num den : ℝ) := by
  have hd : 0 < (den : ℝ) := by exact_mod_cast hden
  have h : ((-num / den : ℤ) : ℝ) ≤ ((-num : ℤ) : ℝ) / (den : ℝ) :=
    (le_div_iff₀ hd).mpr (by exact_mod_cast Int.ediv_mul_le (-num) hden.ne')
  unfold ceilQuotient
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

private def multiplyUp (scale u v : ℤ) : ℤ := ceilQuotient (u * v) scale

private theorem multiplyUp_sound {scale u v : ℤ} (hs : 0 < scale) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : (scale : ℝ) * x ≤ (u : ℝ))
    (hv : (scale : ℝ) * y ≤ (v : ℝ)) :
    (scale : ℝ) * (x * y) ≤ (multiplyUp scale u v : ℝ) := by
  have hs' : 0 < (scale : ℝ) := by exact_mod_cast hs
  have castBound := mul_le_mul hu hv (mul_nonneg hs'.le hy) ((mul_nonneg hs'.le hx).trans hu)
  refine le_trans ?_ (le_ceilQuotient hs (u * v))
  rw [Int.cast_mul, le_div_iff₀ hs']
  convert castBound using 1
  ring

private def accumulatePower (scale : ℤ) : ℕ → ℤ → ℤ → ℤ :=
  Nat.binaryRec (motive := fun _ ↦ ℤ → ℤ → ℤ) (fun _ acc ↦ acc)
    (fun bit _ rest base acc ↦
      let nextAcc := if bit then multiplyUp scale acc base else acc
      rest (multiplyUp scale base base) nextAcc)

private theorem accumulatePower_sound {scale : ℤ} (hs : 0 < scale) (n : ℕ)
    {base acc : ℤ} {q v : ℝ}
    (hq : 0 ≤ q) (hv : 0 ≤ v)
    (hbase : (scale : ℝ) * q ≤ (base : ℝ))
    (hacc : (scale : ℝ) * v ≤ (acc : ℝ)) :
    (scale : ℝ) * (v * q ^ n) ≤ (accumulatePower scale n base acc : ℝ) := by
  induction n using Nat.binaryRec generalizing base acc q v with
  | zero => simpa [accumulatePower] using hacc
  | bit bit n ih =>
    unfold accumulatePower
    rw [Nat.binaryRec_eq bit n (Or.inl rfl)]
    change (scale : ℝ) * (v * q ^ (n.bit bit)) ≤
      (accumulatePower scale n (multiplyUp scale base base)
        (if bit then multiplyUp scale acc base else acc) : ℝ)
    cases bit
    · simp only [Nat.bit_false, Bool.false_eq_true, if_false, pow_mul]
      exact ih (sq_nonneg _) hv (by
        simpa only [pow_two] using multiplyUp_sound hs hq hq hbase hbase) hacc
    · simp only [Nat.bit_true]
      rw [pow_succ q, pow_mul]
      rw [show v * ((q ^ 2) ^ n * q) = v * q * (q ^ 2) ^ n by ring]
      exact ih (sq_nonneg _) (mul_nonneg hv hq) (by
        simpa only [pow_two] using multiplyUp_sound hs hq hq hbase hbase)
        (multiplyUp_sound hs hv hq hacc hbase)

private def powerUp (scale base : ℤ) (n : ℕ) : ℤ := accumulatePower scale n base scale

private theorem powerUp_sound {scale base : ℤ} (hs : 0 < scale) {q : ℝ} (hq : 0 ≤ q)
    (hbase : (scale : ℝ) * q ≤ (base : ℝ)) (n : ℕ) :
    (scale : ℝ) * q ^ n ≤ (powerUp scale base n : ℝ) := by
  simpa only [powerUp, one_mul] using
    accumulatePower_sound hs n hq (by norm_num : (0 : ℝ) ≤ 1) hbase (by simp : (scale : ℝ) * 1 ≤ scale)

/-- The sharp weighted geometric bound for the Fourier series starting at index `m`. -/
theorem abs_fourierTail_le {a : ℕ → ℤ} (ha : ∀ n : ℕ, |(a n : ℝ)| ≤ 2 * n)
    (m : ℕ) {q Q : ℝ} (hq : 0 ≤ q) (hqQ : q ≤ Q) (hQ1 : Q < 1) :
    |∑' k : ℕ, (a (k + m) : ℝ) * q ^ (k + m)| ≤
      2 * Q ^ m * ((m : ℝ) / (1 - Q) + Q / (1 - Q) ^ 2) := by
  have Q0 : 0 ≤ Q := hq.trans hqQ
  have Qnorm : ‖Q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg Q0] using hQ1
  let f (k : ℕ) := (a (k + m) : ℝ) * q ^ (k + m)
  let g (k : ℕ) := 2 * Q ^ m * ((m : ℝ) * Q ^ k + (k : ℝ) * Q ^ k)
  have geom := summable_geometric_of_lt_one Q0 hQ1
  have weighted := (hasSum_coe_mul_geometric_of_norm_lt_one Qnorm).summable
  have gSum : Summable g := ((geom.mul_left (m : ℝ)).add weighted).mul_left (2 * Q ^ m)
  have bound (k : ℕ) : ‖f k‖ ≤ g k := by
    simp only [f, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hq _)]
    have coeff := mul_le_mul (ha (k + m)) (pow_le_pow_left₀ hq hqQ (k + m))
      (by positivity) (by positivity : 0 ≤ (2 : ℝ) * ((k + m : ℕ) : ℝ))
    refine coeff.trans_eq ?_
    unfold g
    push_cast
    rw [pow_add]
    ring
  have normSum : Summable (fun k : ℕ ↦ ‖f k‖) := gSum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) bound
  change ‖∑' k : ℕ, f k‖ ≤ _
  refine (norm_tsum_le_tsum_norm normSum).trans ((normSum.tsum_le_tsum bound gSum).trans_eq ?_)
  unfold g
  rw [tsum_mul_left, (geom.mul_left (m : ℝ)).tsum_add weighted, tsum_mul_left,
    tsum_geometric_of_lt_one Q0 hQ1, tsum_coe_mul_geometric_of_norm_lt_one Qnorm]
  simp only [div_eq_mul_inv]

/-- The integer error allowance used by the certificate for its omitted Fourier terms. -/
def roundedFourierTail (scale top : ℤ) (m : ℕ) : ℤ :=
  let remaining := scale - top
  let factor := ceilQuotient ((m : ℤ) * scale) remaining +
    ceilQuotient (top * scale) (remaining ^ 2)
  2 * powerUp scale top m * factor

/-- The directed integer allowance bounds the scaled real Fourier tail for every input in range. -/
theorem roundedFourierTail_sound {a : ℕ → ℤ} (ha : ∀ n : ℕ, |(a n : ℝ)| ≤ 2 * n)
    {scale top : ℤ} (hs : 0 < scale) (hTop : top < scale)
    (m : ℕ) {q : ℝ} (hq : 0 ≤ q) (hqTop : (scale : ℝ) * q ≤ (top : ℝ)) :
    (scale : ℝ) * |∑' k : ℕ, (a (k + m) : ℝ) * q ^ (k + m)| ≤
      (roundedFourierTail scale top m : ℝ) := by
  let Q : ℝ := (top : ℝ) / (scale : ℝ)
  let rem : ℤ := scale - top
  have hs' : 0 < (scale : ℝ) := by exact_mod_cast hs
  have hTop' : (top : ℝ) < (scale : ℝ) := by exact_mod_cast hTop
  have qQ : q ≤ Q := (le_div_iff₀ hs').mpr (by simpa only [mul_comm] using hqTop)
  have Q0 : 0 ≤ Q := hq.trans qQ
  have Q1 : Q < 1 := (div_lt_iff₀ hs').mpr (by simpa using hTop')
  have remPos : 0 < rem := sub_pos.mpr hTop
  have remEq : (rem : ℝ) = (scale : ℝ) * (1 - Q) := by
    dsimp [rem, Q]
    push_cast
    field_simp
  have factorLo : (m : ℝ) / (1 - Q) ≤ (ceilQuotient ((m : ℤ) * scale) rem : ℝ) := by
    refine le_trans (le_of_eq ?_) (le_ceilQuotient remPos _)
    rw [remEq]
    push_cast
    field_simp
  have factorHi : Q / (1 - Q) ^ 2 ≤ (ceilQuotient (top * scale) (rem ^ 2) : ℝ) := by
    refine le_trans (le_of_eq ?_) (le_ceilQuotient (sq_pos_of_pos remPos) _)
    push_cast
    rw [remEq]
    dsimp [Q]
    field_simp
  have baseEq : (scale : ℝ) * Q = (top : ℝ) := by dsimp [Q]; field_simp
  have power : (scale : ℝ) * Q ^ m ≤ (powerUp scale top m : ℝ) :=
    powerUp_sound hs Q0 baseEq.le m
  have powerNonneg := (mul_nonneg hs'.le (pow_nonneg Q0 _)).trans power
  have factorNonneg : 0 ≤ (m : ℝ) / (1 - Q) + Q / (1 - Q) ^ 2 := by
    have := sub_pos.mpr Q1
    positivity
  refine (mul_le_mul_of_nonneg_left (abs_fourierTail_le ha m hq qQ Q1) hs'.le).trans ?_
  rw [roundedFourierTail]
  push_cast
  convert mul_le_mul_of_nonneg_left
    (mul_le_mul power (add_le_add factorLo factorHi) factorNonneg powerNonneg)
    (by norm_num : (0 : ℝ) ≤ 2) using 1 <;> ring

/-- The error allowance applies to the difference between the series and its finite prefix. -/
theorem roundedFourierPrefix_error_le {a : ℕ → ℤ} (ha : ∀ n : ℕ, |(a n : ℝ)| ≤ 2 * n)
    {scale top : ℤ} (hs : 0 < scale) (hTop : top < scale)
    (terms : ℕ) {q : ℝ} (hq : 0 ≤ q) (hqTop : (scale : ℝ) * q ≤ (top : ℝ)) :
    (scale : ℝ) * |(∑' n : ℕ, (a (n + 1) : ℝ) * q ^ (n + 1)) -
      (∑ n ∈ Finset.range terms, (a (n + 1) : ℝ) * q ^ (n + 1))| ≤
      (roundedFourierTail scale top (terms + 1) : ℝ) := by
  have hs' : 0 < (scale : ℝ) := by exact_mod_cast hs
  have hTop' : (top : ℝ) < (scale : ℝ) := by exact_mod_cast hTop
  have hq1 : q < 1 := by
    have leTop : q ≤ (top : ℝ) / (scale : ℝ) :=
      (le_div_iff₀ hs').mpr (by simpa only [mul_comm] using hqTop)
    exact leTop.trans_lt ((div_lt_iff₀ hs').mpr (by simpa only [one_mul] using hTop'))
  have qnorm : ‖q‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hq] using hq1
  have geom := (hasSum_coe_mul_geometric_of_norm_lt_one qnorm).summable.mul_left (2 : ℝ)
  have all : Summable (fun n : ℕ ↦ (a n : ℝ) * q ^ n) := by
    apply geom.of_norm_bounded
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hq _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ha n) (pow_nonneg hq _)
  have shifted : Summable (fun n : ℕ ↦ (a (n + 1) : ℝ) * q ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr all
  have split := shifted.sum_add_tsum_nat_add terms
  change (∑ n ∈ Finset.range terms, (a (n + 1) : ℝ) * q ^ (n + 1)) +
    (∑' n : ℕ, (a (n + terms + 1) : ℝ) * q ^ (n + terms + 1)) =
    (∑' n : ℕ, (a (n + 1) : ℝ) * q ^ (n + 1)) at split
  rw [← split, add_sub_cancel_left]
  simpa only [Nat.add_assoc] using roundedFourierTail_sound ha hs hTop (terms + 1) hq hqTop

end LeftToSolve.BSD
