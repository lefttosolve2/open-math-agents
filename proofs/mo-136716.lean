import OMAStatements.S_mo_136716

-- Problem: geometric inequality
-- Credit: @hkvst

open scoped ComplexConjugate
open Finset

namespace BalancedChords

/-- The real part of the kth angular harmonic for a pair of unit vectors. -/
private def harmonic (k : ℕ) (u v : ℂ) : ℝ := ((u * conj v) ^ k).re

/-- Two majorants for chord length, in the first four angular harmonics. The
first interpolates the chord at lengths 6/5 and 9/5 with double contact.
The second has double contact at 1/2 and 5/3 and is exact at diameter 2. -/
private theorem chord_bounds (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    911250 * ‖u - v‖ ≤ 1203607 - 694950 * harmonic 1 u v -
      86250 * harmonic 2 u v - 15625 * harmonic 3 u v ∧
    6645925 * ‖u - v‖ ≤ 8622072 - 5459965 * harmonic 1 u v -
      1074371 * harmonic 2 u v - 453960 * harmonic 3 u v - 169776 * harmonic 4 u v := by
  let t := ‖u - v‖
  let w := u * conj v
  have ht : 0 ≤ t := norm_nonneg _
  have ht' : 0 ≤ 2 - t := by
    dsimp [t]
    linarith [norm_sub_le u v]
  have hw : ‖w‖ = 1 := by simp [w, hu, hv]
  have h : w.re ^ 2 + w.im ^ 2 = 1 := by
    have he := Complex.sq_norm_sub_sq_re w
    rw [hw] at he
    linarith
  have h1 : w.re = 1 - t ^ 2 / 2 := by
    have he := Complex.normSq_sub u v
    simp only [Complex.normSq_eq_norm_sq, hu, hv] at he
    change (u * conj v).re = 1 - ‖u - v‖ ^ 2 / 2
    linarith
  have h2 : (w ^ 2).re = 2 * w.re ^ 2 - 1 := by
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re]
    linear_combination -h
  have h3 : (w ^ 3).re = 4 * w.re ^ 3 - 3 * w.re := by
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]
    linear_combination -3 * w.re * h
  have h4 : (w ^ 4).re = 8 * w.re ^ 4 - 8 * w.re ^ 2 + 1 := by
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]
    linear_combination (w.im ^ 2 - 7 * w.re ^ 2 + 1) * h
  change 911250 * t ≤ 1203607 - 694950 * (w ^ 1).re -
    86250 * (w ^ 2).re - 15625 * (w ^ 3).re ∧
    6645925 * t ≤ 8622072 - 5459965 * (w ^ 1).re -
    1074371 * (w ^ 2).re - 453960 * (w ^ 3).re - 169776 * (w ^ 4).re
  rw [pow_one, h2, h3, h4, h1]
  constructor
  · have hpos : 0 ≤ (5*t-9)^2 * (5*t-6)^2 * (25*t^2 + 150*t + 279) := by positivity
    linarith only [hpos]
  · have hpos : 0 ≤ (2-t) * (2*t-1)^2 * (3*t-5)^2 *
        (4716*t^3 + 29868*t^2 + 67955*t + 58560) := by positivity
    linarith only [hpos]

private def moment {m : ℕ} (z : Fin m → ℂ) (k : ℕ) : ℂ := ∑ i, z i ^ k

private theorem sum_harmonic {m : ℕ} (z : Fin m → ℂ) (k : ℕ) (u : ℂ) :
    ∑ j, harmonic k u (z j) = (u ^ k * conj (moment z k)).re := by
  simp [harmonic, moment, mul_pow, Finset.mul_sum]

private theorem sum_pair_harmonic {m : ℕ} (z : Fin m → ℂ) (k : ℕ) :
    ∑ i, ∑ j, harmonic k (z i) (z j) = ‖moment z k‖ ^ 2 := by
  simp_rw [sum_harmonic]
  rw [← Complex.re_sum, ← Finset.sum_mul]
  change (moment z k * conj (moment z k)).re = _
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem anchor_lower {m : ℕ} (z : Fin m → ℂ) (u : ℂ) (hu : ‖u‖ = 1) (k : ℕ) :
    -‖moment z k‖ ≤ ∑ j, harmonic k u (z j) := by
  rw [sum_harmonic]
  have h := Complex.abs_re_le_norm (u ^ k * conj (moment z k))
  rw [norm_mul, norm_pow, hu, one_pow, one_mul, Complex.norm_conj] at h
  exact (abs_le.mp h).1

private theorem double_distance {m : ℕ} (z : Fin m → ℂ) :
    2 * (∑ i, ∑ j, if i < j then ‖z i - z j‖ else 0) = ∑ i, ∑ j, ‖z i - z j‖ := by
  let f (i j : Fin m) : ℝ := if i < j then ‖z i - z j‖ else 0
  have hf (i j : Fin m) : f i j + f j i = ‖z i - z j‖ := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [f, h, not_lt_of_gt h]
    · simp [f]
    · simp [f, h, not_lt_of_gt h, norm_sub_rev]
  change 2 * (∑ i, ∑ j, f i j) = _
  simp_rw [← hf, Finset.sum_add_distrib]
  rw [show (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j from Finset.sum_comm]
  ring

/-- Completing squares in the second and third Fourier moments. -/
private theorem combine {N a b X Y Z : ℝ} (hN : 0 < N)
    (hs : 911250 * a ≤ 1203607 * N + 86250 * X + 15625 * Y)
    (hp : 6645925 * b ≤ 8622072 * N^2 - 1074371 * X^2 - 453960 * Y^2 - 169776 * Z^2) :
    a / N + (b / 2) / N^2 ≤ 2 := by
  have hs' := mul_le_mul_of_nonneg_left hs hN.le
  have hx := sq_nonneg (X - (86250 * 6645925 / (911250 * 1074371) : ℝ) * N)
  have hy := sq_nonneg (Y - (15625 * 6645925 / (911250 * 453960) : ℝ) * N)
  field_simp
  nlinarith only [hs', hp, hx, hy, sq_nonneg Z, sq_nonneg N]


end BalancedChords

open BalancedChords in
theorem OMA.solution : type_of% @OMA.S_mo_136716.main := by
  intro n z hz hb
  let N : ℝ := n + 1
  have hN : 0 < N := by dsimp [N]; positivity
  have hM : moment z 1 = 0 := by simpa [moment] using hb
  have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    (chord_bounds (z 0) (z j) (hz 0) (hz j)).1
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hs
  have hs1 : ∑ j, BalancedChords.harmonic 1 (z 0) (z j) = 0 := by simp [sum_harmonic, hM]
  rw [hs1, mul_zero, sub_zero] at hs
  have hs2 := anchor_lower z (z 0) (hz 0) 2
  have hs3 := anchor_lower z (z 0) (hz 0) 3
  have hanchor : 911250 * (∑ j, ‖z 0 - z j‖) ≤ 1203607 * N +
      86250 * ‖moment z 2‖ + 15625 * ‖moment z 3‖ := by
    dsimp [N]
    linarith only [hs, hs2, hs3]
  have hp := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      (chord_bounds (z i) (z j) (hz i) (hz j)).2
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, sum_pair_harmonic,
    hM, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at hp
  have hpair : 6645925 * (∑ i, ∑ j, ‖z i - z j‖) ≤ 8622072 * N^2 -
      1074371 * ‖moment z 2‖^2 - 453960 * ‖moment z 3‖^2 - 169776 * ‖moment z 4‖^2 := by
    dsimp [N]
    linarith only [hp]
  have H := combine hN hanchor hpair
  rw [← double_distance z] at H
  simpa [N, mul_div_cancel_left₀] using H
