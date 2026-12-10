import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Calculus-Free Proof of the Quartic Envelope Boundary & Finite-Difference Package

Proves `DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1` via centered polynomial coordinates `y = x - 3 / 2 ∈ [-1, 1]`, where
`(x - 1 / 2) * (5 / 2 - x) = 1 - y²`:
* `(1 - (y + h)²)² - (1 - y²)² = h * (2 * y + h) * ((y + h)² + y² - 2)`,
* `(1 - (z + h)²)² - 2 * (1 - z²)² + (1 - (z - h)²)² = h² * (12 * z² - 4 + 2 * h²)`.
-/

open Finset
open scoped BigOperators

private lemma sum_Ioc_shift_range (A : ℕ) (f : ℕ → ℂ) :
    ∀ M : ℕ, (∑ n ∈ Finset.Ioc A (A + M), f n) = ∑ k ∈ Finset.range M, f (A + 1 + k) := by
  intro M
  induction M with
  | zero => simp
  | succ m ih =>
    have hLe : A ≤ A + m := Nat.le_add_right A m
    have hAdd : A + (m + 1) = (A + m) + 1 := by omega
    rw [hAdd, Finset.sum_Ioc_succ_top hLe, ih, Finset.sum_range_succ]
    have hIdx : A + m + 1 = A + 1 + m := by omega
    rw [hIdx]

private lemma quartic_first_diff_aux (y h : ℝ) (hy : |y| ≤ 1) (hyh : |y + h| ≤ 1) (hh : 0 ≤ h) :
    |(16 / 9 : ℝ) * (1 - (y + h) ^ (2 : ℕ)) ^ (2 : ℕ) -
      (16 / 9 : ℝ) * (1 - y ^ (2 : ℕ)) ^ (2 : ℕ)| ≤ 8 * h := by
  have hPoly :
      (16 / 9 : ℝ) * (1 - (y + h) ^ (2 : ℕ)) ^ (2 : ℕ) -
          (16 / 9 : ℝ) * (1 - y ^ (2 : ℕ)) ^ (2 : ℕ) =
        ((16 / 9 : ℝ) * h) * ((y + (y + h)) * ((y + h) ^ (2 : ℕ) + y ^ (2 : ℕ) - 2)) := by ring
  rw [hPoly, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (16 / 9 : ℝ) * h), abs_mul]
  have hSum : |y + (y + h)| ≤ 2 := (abs_add_le y (y + h)).trans (by linarith)
  have hQuad : |(y + h) ^ (2 : ℕ) + y ^ (2 : ℕ) - 2| ≤ 2 := by
    have b1 := abs_le.mp hy
    have b2 := abs_le.mp hyh
    have s1 : y ^ (2 : ℕ) ≤ 1 := by nlinarith
    have s2 : (y + h) ^ (2 : ℕ) ≤ 1 := by nlinarith
    rw [abs_le]
    exact ⟨by linarith [sq_nonneg y, sq_nonneg (y + h)], by linarith⟩
  have hProd : |y + (y + h)| * |(y + h) ^ (2 : ℕ) + y ^ (2 : ℕ) - 2| ≤ 4 := by
    exact (mul_le_mul hSum hQuad (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  linarith [mul_le_mul_of_nonneg_left hProd (by positivity : 0 ≤ (16 / 9 : ℝ) * h)]

private lemma quartic_second_diff_aux (z h : ℝ) (hz : z ^ (2 : ℕ) ≤ 1) (hh : h ^ (2 : ℕ) ≤ 1 / 4) :
    |(16 / 9 : ℝ) * (1 - (z + h) ^ (2 : ℕ)) ^ (2 : ℕ) -
      2 * ((16 / 9 : ℝ) * (1 - z ^ (2 : ℕ)) ^ (2 : ℕ)) +
      (16 / 9 : ℝ) * (1 - (z - h) ^ (2 : ℕ)) ^ (2 : ℕ)| ≤ 16 * h ^ (2 : ℕ) := by
  have hPoly :
      (16 / 9 : ℝ) * (1 - (z + h) ^ (2 : ℕ)) ^ (2 : ℕ) -
          2 * ((16 / 9 : ℝ) * (1 - z ^ (2 : ℕ)) ^ (2 : ℕ)) +
          (16 / 9 : ℝ) * (1 - (z - h) ^ (2 : ℕ)) ^ (2 : ℕ) =
        ((16 / 9 : ℝ) * h ^ (2 : ℕ)) * (12 * z ^ (2 : ℕ) - 4 + 2 * h ^ (2 : ℕ)) := by ring
  rw [hPoly, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (16 / 9 : ℝ) * h ^ (2 : ℕ))]
  have hFac : |12 * z ^ (2 : ℕ) - 4 + 2 * h ^ (2 : ℕ)| ≤ 9 := by
    rw [abs_le]
    exact ⟨by linarith [sq_nonneg z, sq_nonneg h], by linarith⟩
  linarith [mul_le_mul_of_nonneg_left hFac (by positivity : 0 ≤ (16 / 9 : ℝ) * h ^ (2 : ℕ))]

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro N hN2
  let M : ℕ := (5 * N) / 2 - N / 2
  let w : ℝ → ℝ := fun x => (16 / 9 : ℝ) * (x - 1 / 2) ^ (2 : ℕ) * (5 / 2 - x) ^ (2 : ℕ)
  let W : ℕ → ℂ := fun k => ((w (((N / 2 + 1 + k : ℕ) : ℝ) / (N : ℝ)) : ℝ) : ℂ)
  have hM2 : 2 ≤ M := by dsimp [M]; omega
  have hMLe3N : M ≤ 3 * N := by dsimp [M]; omega
  have hNPos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNNe : (N : ℝ) ≠ 0 := hNPos.ne'
  have hNGe2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  -- Centered coordinate helper `x_k ∈ [1 / 2, 5 / 2]` for all `k < M`
  let xk : ℕ → ℝ := fun k => ((N / 2 + 1 + k : ℕ) : ℝ) / (N : ℝ)
  have hxBounds : ∀ k < M, 1 / 2 ≤ xk k ∧ xk k ≤ 5 / 2 := by
    intro k hk
    have hLoNat : N ≤ 2 * (N / 2 + 1 + k) := by omega
    have hHiNat : 2 * (N / 2 + 1 + k) ≤ 5 * N := by dsimp [M] at hk; omega
    have hLoR : (N : ℝ) ≤ 2 * ((N / 2 + 1 + k : ℕ) : ℝ) := by exact_mod_cast hLoNat
    have hHiR : 2 * ((N / 2 + 1 + k : ℕ) : ℝ) ≤ 5 * (N : ℝ) := by exact_mod_cast hHiNat
    refine ⟨?_, ?_⟩
    · dsimp [xk]; rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hNPos]; linarith
    · dsimp [xk]; rw [div_le_div_iff₀ hNPos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hwCentered : ∀ x : ℝ, w x = (16 / 9 : ℝ) * (1 - (x - 3 / 2) ^ (2 : ℕ)) ^ (2 : ℕ) := by
    intro x; dsimp [w]; ring
  -- Reindexing
  have hReindex : ∀ f : ℕ → ℂ,
      (∑ n ∈ Finset.Ioc (N / 2) ((5 * N) / 2), f n) =
        ∑ k ∈ Finset.range M, f (N / 2 + 1 + k) := by
    intro f
    have hTop : (5 * N) / 2 = N / 2 + M := by dsimp [M]; omega
    rw [hTop]
    exact sum_Ioc_shift_range (N / 2) f M
  -- Boundary 1: `‖W 0‖ ≤ 8 / N²`
  have hBnd0 : ‖W 0‖ ≤ 8 / (N : ℝ) ^ (2 : ℕ) := by
    dsimp [W]
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hx0 := hxBounds 0 (by omega)
    have hwNN : 0 ≤ w (xk 0) := by dsimp [w]; positivity
    change |w (xk 0)| ≤ 8 / (N : ℝ) ^ (2 : ℕ)
    rw [abs_of_nonneg hwNN]
    have hClose0 : xk 0 - 1 / 2 ≤ 1 / (N : ℝ) := by
      dsimp [xk]
      have hNat : 2 * (N / 2 + 1 + 0) - N ≤ 2 := by omega
      have hNat2 : 2 * (N / 2 + 1 + 0) ≤ N + 2 := by omega
      have hR : 2 * ((N / 2 + 1 + 0 : ℕ) : ℝ) ≤ (N : ℝ) + 2 := by exact_mod_cast hNat2
      have hSub : ((N / 2 + 1 + 0 : ℕ) : ℝ) / (N : ℝ) - 1 / 2 =
          (2 * ((N / 2 + 1 + 0 : ℕ) : ℝ) - (N : ℝ)) / (2 * (N : ℝ)) := by
        field_simp [hNNe]
      rw [hSub, div_le_div_iff₀ (by positivity) hNPos]
      nlinarith
    have hSq1 : (xk 0 - 1 / 2) ^ (2 : ℕ) ≤ (1 / (N : ℝ)) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (by linarith [hx0.1]) hClose0 2
    have hSq2 : (5 / 2 - xk 0) ^ (2 : ℕ) ≤ 4 := by
      have hLe2 : 5 / 2 - xk 0 ≤ 2 := by linarith [hx0.1]
      have hp := pow_le_pow_left₀ (by linarith [hx0.2]) hLe2 2
      linarith
    dsimp [w]
    have hProd : (xk 0 - 1 / 2) ^ (2 : ℕ) * (5 / 2 - xk 0) ^ (2 : ℕ) ≤
        (1 / (N : ℝ)) ^ (2 : ℕ) * 4 :=
      mul_le_mul hSq1 hSq2 (sq_nonneg _) (by positivity)
    have hEq : (16 / 9 : ℝ) * ((1 / (N : ℝ)) ^ (2 : ℕ) * 4) =
        (64 / 9 : ℝ) * (1 / (N : ℝ) ^ (2 : ℕ)) := by ring
    have h8 : 8 / (N : ℝ) ^ (2 : ℕ) = 8 * (1 / (N : ℝ) ^ (2 : ℕ)) := by ring
    have hInvNN : 0 ≤ 1 / (N : ℝ) ^ (2 : ℕ) := by positivity
    nlinarith
  -- Boundary 2: `‖W (M - 1)‖ ≤ 8 / N²`
  have hBndTop : ‖W (M - 1)‖ ≤ 8 / (N : ℝ) ^ (2 : ℕ) := by
    dsimp [W]
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hxTop := hxBounds (M - 1) (by omega)
    have hwNN : 0 ≤ w (xk (M - 1)) := by dsimp [w]; positivity
    change |w (xk (M - 1))| ≤ 8 / (N : ℝ) ^ (2 : ℕ)
    rw [abs_of_nonneg hwNN]
    have hCloseTop : 5 / 2 - xk (M - 1) ≤ 1 / (N : ℝ) := by
      dsimp [xk]
      have hIdx : N / 2 + 1 + (M - 1) = (5 * N) / 2 := by dsimp [M]; omega
      rw [hIdx]
      have hNat : 5 * N ≤ 2 * ((5 * N) / 2) + 2 := by omega
      have hR : 5 * (N : ℝ) ≤ 2 * (((5 * N) / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast hNat
      have hSub : 5 / 2 - (((5 * N) / 2 : ℕ) : ℝ) / (N : ℝ) =
          (5 * (N : ℝ) - 2 * (((5 * N) / 2 : ℕ) : ℝ)) / (2 * (N : ℝ)) := by
        field_simp [hNNe]
      rw [hSub, div_le_div_iff₀ (by positivity) hNPos]
      nlinarith
    have hSq2 : (5 / 2 - xk (M - 1)) ^ (2 : ℕ) ≤ (1 / (N : ℝ)) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (by linarith [hxTop.2]) hCloseTop 2
    have hSq1 : (xk (M - 1) - 1 / 2) ^ (2 : ℕ) ≤ 4 := by
      have hLe2 : xk (M - 1) - 1 / 2 ≤ 2 := by linarith [hxTop.2]
      have hp := pow_le_pow_left₀ (by linarith [hxTop.1]) hLe2 2
      linarith
    dsimp [w]
    have hProd : (xk (M - 1) - 1 / 2) ^ (2 : ℕ) * (5 / 2 - xk (M - 1)) ^ (2 : ℕ) ≤
        4 * (1 / (N : ℝ)) ^ (2 : ℕ) :=
      mul_le_mul hSq1 hSq2 (sq_nonneg _) (by norm_num)
    have hEq : (16 / 9 : ℝ) * (4 * (1 / (N : ℝ)) ^ (2 : ℕ)) =
        (64 / 9 : ℝ) * (1 / (N : ℝ) ^ (2 : ℕ)) := by ring
    have h8 : 8 / (N : ℝ) ^ (2 : ℕ) = 8 * (1 / (N : ℝ) ^ (2 : ℕ)) := by ring
    have hInvNN : 0 ≤ 1 / (N : ℝ) ^ (2 : ℕ) := by positivity
    nlinarith
  -- Uniform amplitude `‖W k‖ ≤ 2`
  have hAmp : ∀ k < M, ‖W k‖ ≤ 2 := by
    intro k hk
    dsimp [W]
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hxk := hxBounds k hk
    change |w (xk k)| ≤ 2
    rw [hwCentered (xk k)]
    let y : ℝ := xk k - 3 / 2
    have hySqLe1 : y ^ (2 : ℕ) ≤ 1 := by dsimp [y]; nlinarith [hxk.1, hxk.2]
    have hySqNN : 0 ≤ y ^ (2 : ℕ) := sq_nonneg y
    have h1MinusSq : (1 - y ^ (2 : ℕ)) ^ (2 : ℕ) ≤ 1 := by nlinarith
    have hNN : 0 ≤ (16 / 9 : ℝ) * (1 - y ^ (2 : ℕ)) ^ (2 : ℕ) := by positivity
    change |(16 / 9 : ℝ) * (1 - y ^ (2 : ℕ)) ^ (2 : ℕ)| ≤ 2
    rw [abs_of_nonneg hNN]
    nlinarith
  -- First difference `‖W (k + 1) - W k‖ ≤ 8 / N`
  have hStepX : ∀ k : ℕ, xk (k + 1) = xk k + 1 / (N : ℝ) := by
    intro k; dsimp [xk]
    have hNat : N / 2 + 1 + (k + 1) = (N / 2 + 1 + k) + 1 := by omega
    rw [hNat]; push_cast; rw [add_div]
  have hDiff1 : ∀ k < M - 1, ‖W (k + 1) - W k‖ ≤ 8 / (N : ℝ) := by
    intro k hk
    have hxk0 := hxBounds k (by omega)
    have hxk1 := hxBounds (k + 1) (by omega)
    dsimp [W]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    change |w (xk (k + 1)) - w (xk k)| ≤ 8 / (N : ℝ)
    rw [hStepX k, hwCentered (xk k + 1 / (N : ℝ)), hwCentered (xk k)]
    have hyAbs : |xk k - 3 / 2| ≤ 1 := by
      rw [abs_le]; exact ⟨by linarith [hxk0.1], by linarith [hxk0.2]⟩
    have hyhAbs : |(xk k - 3 / 2) + 1 / (N : ℝ)| ≤ 1 := by
      have hEq : (xk k - 3 / 2) + 1 / (N : ℝ) = xk (k + 1) - 3 / 2 := by linarith [hStepX k]
      rw [hEq, abs_le]; exact ⟨by linarith [hxk1.1], by linarith [hxk1.2]⟩
    have hShift : xk k + 1 / (N : ℝ) - 3 / 2 = (xk k - 3 / 2) + 1 / (N : ℝ) := by ring
    have h8 : 8 / (N : ℝ) = 8 * (1 / (N : ℝ)) := by ring
    rw [hShift, h8]
    exact quartic_first_diff_aux (xk k - 3 / 2) (1 / (N : ℝ)) hyAbs hyhAbs (by positivity)
  have hDiff2 : ∀ k < M - 2, ‖W (k + 2) - 2 * W (k + 1) + W k‖ ≤ 16 / (N : ℝ) ^ (2 : ℕ) := by
    intro k hk
    have hxk1 := hxBounds (k + 1) (by omega)
    have hRealCast : W (k + 2) - 2 * W (k + 1) + W k =
        ((w (xk (k + 2)) - 2 * w (xk (k + 1)) + w (xk k) : ℝ) : ℂ) := by
      dsimp [W, xk]; push_cast; ring
    rw [hRealCast, Complex.norm_real, Real.norm_eq_abs]
    rw [hwCentered (xk (k + 2)), hwCentered (xk (k + 1)), hwCentered (xk k)]
    have hx2 : xk (k + 2) - 3 / 2 = (xk (k + 1) - 3 / 2) + 1 / (N : ℝ) := by
      linarith [hStepX (k + 1)]
    have hx0 : xk k - 3 / 2 = (xk (k + 1) - 3 / 2) - 1 / (N : ℝ) := by
      linarith [hStepX k]
    have hzSq : (xk (k + 1) - 3 / 2) ^ (2 : ℕ) ≤ 1 := by nlinarith [hxk1.1, hxk1.2]
    have hhLeHalf : 1 / (N : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hNGe2R
    have hhSq : (1 / (N : ℝ)) ^ (2 : ℕ) ≤ 1 / 4 := by
      have hp := pow_le_pow_left₀ (by positivity) hhLeHalf 2; linarith
    have h16 : 16 / (N : ℝ) ^ (2 : ℕ) = 16 * (1 / (N : ℝ)) ^ (2 : ℕ) := by ring
    rw [hx2, hx0, h16]
    exact quartic_second_diff_aux (xk (k + 1) - 3 / 2) (1 / (N : ℝ)) hzSq hhSq
  exact ⟨hM2, hMLe3N, hReindex, hBnd0, hBndTop, hAmp, hDiff1, hDiff2⟩
