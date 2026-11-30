import OMAStatements.S_mo_385910
import Mathlib

open Polynomial Finset

private noncomputable def P (r : ℝ) : ℝ[X] :=
  C (9 / r ^ 2) * X ^ 4 - C (20 / r) * X ^ 3 + C 12 * X ^ 2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_385910.main) := by
  rintro ⟨f, hf⟩
  let m : ℝ := f 4
  let B : ℝ := 1 + (m + 1) * (41 * m ^ 2) ^ 2
  let r : ℝ := m + B + 1
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hB : 0 < B := by dsimp [B]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hdeg : (P r).natDegree = 4 := le_antisymm
    (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
      simp [P, coeff_C_mul, coeff_X_pow, show i ≠ 4 by omega, show i ≠ 3 by omega, show i ≠ 2 by omega])
    (le_natDegree_of_ne_zero (by norm_num [P, coeff_C_mul, coeff_X_pow, hr.ne']))
  have h1 : (P r).eval r = r ^ 2 := by norm_num [P]; field_simp; ring
  have h2 : (P r).derivative.eval r = 0 := by norm_num [P, derivative_C_mul_X_pow]; field_simp; ring
  have h3 : (P r).derivative.derivative.eval r = 12 := by
    norm_num [P, derivative_C_mul_X_pow, derivative_C_mul_X]; field_simp; ring
  have h := hf (P r) r
  rw [hdeg, h1, h2, h3, zero_pow two_ne_zero, add_zero] at h
  have hs : (∑ i ∈ range (f 4 + 1), ((P r).eval (i : ℝ)) ^ 2) ≤ (m + 1) * (41 * m ^ 2) ^ 2 := by
    refine (sum_le_sum (g := fun _ => (41 * m ^ 2) ^ 2) fun i hi => ?_).trans (by simp [m])
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have him : (i : ℝ) ≤ m := by dsimp [m]; exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hi)
    let t := (i : ℝ) / r
    have ht0 : 0 ≤ t := div_nonneg hi0 hr.le
    have ht1 : t ≤ 1 := (div_le_one hr).mpr (him.trans (by dsimp [r]; linarith))
    have he : (P r).eval (i : ℝ) = (i : ℝ) ^ 2 * (9 * t ^ 2 - 20 * t + 12) := by norm_num [P, t]; field_simp
    have hc : |(P r).eval (i : ℝ)| ≤ 41 * m ^ 2 := by
      rw [he, abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hcore : |9 * t ^ 2 - 20 * t + 12| ≤ 41 := abs_le.mpr ⟨by nlinarith [sq_nonneg t], by nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]⟩
      have hisq : (i : ℝ) ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hi0 him 2
      nlinarith [abs_nonneg (9 * t ^ 2 - 20 * t + 12)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hc 2
  have hle : 1 + ∑ i ∈ range (f 4 + 1), ((P r).eval (i : ℝ)) ^ 2 ≤ r := by dsimp [r, B]; linarith
  have hsq := pow_le_pow_left₀ (by positivity) hle 2
  nlinarith [sq_pos_of_pos hr]
