import OMAStatements.S_mo_2897
import Mathlib

/-!
# Proof of mo-2897

Exhibits `a = √c` and `b = u * (1 + I)` with `c = (3 + √3) / 6` and `u = √(1 / (12 * c))`,
verifying normalization and all three `1 / 3` Heisenberg overlaps via `Real.sq_sqrt` and `ring`.
-/

open OMA.S_mo_2897

theorem OMA.solution : type_of% @OMA.S_mo_2897.main := by
  let c : ℝ := (3 + Real.sqrt 3) / 6
  have hc_pos : 0 < c := by positivity
  let u : ℝ := Real.sqrt (1 / (12 * c))
  have hu_sq : u ^ 2 = 1 / (12 * c) := Real.sq_sqrt (by positivity)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc_id : 6 * c ^ 2 - 6 * c + 1 = 0 := by
    dsimp [c]
    nlinarith [hsq3]
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have ha_sq : Real.sqrt c ^ 2 = c := Real.sq_sqrt (le_of_lt hc_pos)
  let a : ℂ := ((Real.sqrt c : ℝ) : ℂ)
  let b : ℂ := ((u : ℝ) : ℂ) + ((u : ℝ) : ℂ) * Complex.I
  refine ⟨a, b, ?_, ?_, ?_, ?_⟩
  · have hns_a : Complex.normSq a = c := by
      dsimp [a]
      rw [Complex.normSq_ofReal]
      nlinarith [ha_sq]
    have hns_b : Complex.normSq b = 1 / (6 * c) := by
      dsimp [b]
      rw [Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.add_im, Complex.mul_im,
        add_zero]
      rw [zero_add, ← sq, hu_sq]
      ring
    rw [hns_a, hns_b]
    field_simp
    linarith [hc_id]
  · have hval : star a * b + star b * a = ((2 * Real.sqrt c * u : ℝ) : ℂ) := by
      dsimp [a, b]
      simp only [Complex.conj_ofReal, map_add, map_mul, Complex.conj_I]
      push_cast
      ring
    rw [hval, Complex.normSq_ofReal]
    calc
      2 * Real.sqrt c * u * (2 * Real.sqrt c * u) = 4 * Real.sqrt c ^ 2 * u ^ 2 := by ring
      _ = 4 * c * (1 / (12 * c)) := by rw [ha_sq, hu_sq]
      _ = 1 / 3 := by field_simp; ring
  · have hval : star a * a - star b * b = ((c - 2 * u ^ 2 : ℝ) : ℂ) := by
      dsimp [a, b]
      simp only [Complex.conj_ofReal, map_add, map_mul, Complex.conj_I]
      have hre : ((Real.sqrt c : ℂ) * Real.sqrt c -
          ((u : ℂ) + (u : ℂ) * (-Complex.I)) * ((u : ℂ) + (u : ℂ) * Complex.I)) =
          ((Real.sqrt c ^ 2 - 2 * u ^ 2 : ℝ) : ℂ) := by
        push_cast
        have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination (u : ℂ) ^ 2 * hi
      rw [hre, ha_sq]
    rw [hval, Complex.normSq_ofReal]
    have hsub : c - 2 * u ^ 2 = (Real.sqrt 3) / 3 := by
      rw [hu_sq]
      dsimp [c]
      have hpos3 : 0 < 3 + Real.sqrt 3 := by positivity
      field_simp
      nlinarith [hsq3]
    rw [hsub]
    nlinarith [hsq3]
  · have hval : star a * b - star b * a = ((2 * Real.sqrt c * u : ℝ) : ℂ) * Complex.I := by
      dsimp [a, b]
      simp only [Complex.conj_ofReal, map_add, map_mul, Complex.conj_I]
      push_cast
      ring
    rw [hval, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I, mul_one]
    calc
      2 * Real.sqrt c * u * (2 * Real.sqrt c * u) = 4 * Real.sqrt c ^ 2 * u ^ 2 := by ring
      _ = 4 * c * (1 / (12 * c)) := by rw [ha_sq, hu_sq]
      _ = 1 / 3 := by field_simp; ring
