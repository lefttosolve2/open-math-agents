import OMAReductions.R_oeis_a127081_R1_H1_R1
import Mathlib

open OMA.S_oeis_a127081
open scoped BigOperators

/-- The (D_5) roots with nonnegative first coordinate. -/
private def rootTable : Array (Array ℤ) := #[
  #[0, -1, -1, 0, 0],
  #[0, -1, 1, 0, 0],
  #[0, 1, -1, 0, 0],
  #[0, 1, 1, 0, 0],
  #[0, -1, 0, -1, 0],
  #[0, -1, 0, 1, 0],
  #[0, 1, 0, -1, 0],
  #[0, 1, 0, 1, 0],
  #[0, -1, 0, 0, -1],
  #[0, -1, 0, 0, 1],
  #[0, 1, 0, 0, -1],
  #[0, 1, 0, 0, 1],
  #[0, 0, -1, -1, 0],
  #[0, 0, -1, 1, 0],
  #[0, 0, 1, -1, 0],
  #[0, 0, 1, 1, 0],
  #[0, 0, -1, 0, -1],
  #[0, 0, -1, 0, 1],
  #[0, 0, 1, 0, -1],
  #[0, 0, 1, 0, 1],
  #[0, 0, 0, -1, -1],
  #[0, 0, 0, -1, 1],
  #[0, 0, 0, 1, -1],
  #[0, 0, 0, 1, 1],
  #[1, -1, 0, 0, 0],
  #[1, 1, 0, 0, 0],
  #[1, 0, -1, 0, 0],
  #[1, 0, 1, 0, 0],
  #[1, 0, 0, -1, 0],
  #[1, 0, 0, 1, 0],
  #[1, 0, 0, 0, -1],
  #[1, 0, 0, 0, 1]]

private def gridRoot (i : Fin 32) (t : Fin 5) : ℤ :=
  (rootTable.getD i.val #[]).getD t.val 0

private def squaredGrid (x : Fin 5 → ℤ) : ℤ :=
  ∑ t : Fin 5, (x t) ^ 2

private theorem gridSide : ∀ i : Fin 32, 0 ≤ gridRoot i 0 := by
  decide +kernel

private theorem gridNorm : ∀ i : Fin 32, squaredGrid (gridRoot i) = 2 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem gridSeparated :
    ∀ i j : Fin 32, i ≠ j → 2 ≤ squaredGrid (fun t => gridRoot i t - gridRoot j t) := by
  intro i
  fin_cases i <;> decide +kernel

private noncomputable def liftRoot (x : Fin 5 → ℤ) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 fun t => Real.sqrt 2 * (x t : ℝ)

private theorem liftRoot_sub (x y : Fin 5 → ℤ) :
    liftRoot x - liftRoot y = liftRoot (fun t => x t - y t) := by
  apply PiLp.ext
  intro t
  change Real.sqrt 2 * (x t : ℝ) - Real.sqrt 2 * (y t : ℝ) =
    Real.sqrt 2 * ((x t - y t : ℤ) : ℝ)
  rw [Int.cast_sub, mul_sub]

private theorem liftRoot_norm_sq (x : Fin 5 → ℤ) :
    ‖liftRoot x‖ ^ 2 = 2 * (squaredGrid x : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq, squaredGrid]
  calc
    ∑ t : Fin 5, (liftRoot x t) ^ 2 = ∑ t : Fin 5, (2 : ℝ) * (x t : ℝ) ^ 2 := by
      apply Finset.sum_congr rfl
      intro t _
      change (Real.sqrt 2 * (x t : ℝ)) ^ 2 = 2 * (x t : ℝ) ^ 2
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    _ = _ := by
      push_cast
      rw [Finset.mul_sum]

theorem OMA.solution : OMA.R_oeis_a127081_R1_H1_R1.H1 := by
  let y (i : Fin 32) : EuclideanSpace ℝ (Fin 5) := c 4 + liftRoot (gridRoot i)
  refine ⟨y, ?_⟩
  constructor
  · intro i
    constructor
    · change 1 ≤ c 4 0 + Real.sqrt 2 * (gridRoot i 0 : ℝ)
      rw [show c 4 0 = 1 by simp [c]]
      have hside : 0 ≤ (gridRoot i 0 : ℝ) := by exact_mod_cast gridSide i
      exact le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) hside)
    · rw [dist_eq_norm]
      change ‖c 4 + liftRoot (gridRoot i) - c 4‖ = 2
      rw [show c 4 + liftRoot (gridRoot i) - c 4 = liftRoot (gridRoot i) by abel]
      apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mp
      rw [liftRoot_norm_sq, gridNorm]
      norm_num
  · intro i j hij
    rw [dist_eq_norm]
    change 2 ≤ ‖c 4 + liftRoot (gridRoot i) - (c 4 + liftRoot (gridRoot j))‖
    rw [show c 4 + liftRoot (gridRoot i) - (c 4 + liftRoot (gridRoot j)) =
      liftRoot (gridRoot i) - liftRoot (gridRoot j) by abel, liftRoot_sub]
    apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _)).mp
    rw [liftRoot_norm_sq]
    have hsep : (2 : ℝ) ≤ (squaredGrid (fun t => gridRoot i t - gridRoot j t) : ℝ) := by
      exact_mod_cast gridSeparated i j hij
    linarith only [hsep]
