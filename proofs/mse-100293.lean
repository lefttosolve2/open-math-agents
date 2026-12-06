import OMAStatements.S_mse_100293
import Mathlib.Tactic

/-!
# Proof for MSE 100293 (L-triomino tiling of 3n-by-2n rectangle and the plane)

We prove `OMA.S_mse_100293.main`: for every positive integer `n`,
1. the scaled L-shape `inL n` and its 180-degree rotation around `(3n - 1, 2n - 1)`
   form a disjoint partition of `[0, 3n) × [0, 2n)`, verified by linear integer arithmetic;
2. every lattice point `(x, y) : ℤ × ℤ` translates into `[0, 3n) × [0, 2n)` by a unique
   `q = (x / (3 * n), y / (2 * n))`.
-/

/-- Proves `OMA.S_mse_100293.main`. -/
theorem OMA.solution : type_of% @OMA.S_mse_100293.main := by
  intro n hn
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · unfold OMA.S_mse_100293.inRectangle OMA.S_mse_100293.inL
    omega
  · refine ⟨(x / (3 * n), y / (2 * n)), ?_, ?_⟩
    · have h3n : 0 < 3 * n := by omega
      have h2n : 0 < 2 * n := by omega
      have hx_eq : x - 3 * n * (x / (3 * n)) = x % (3 * n) := (Int.emod_def x (3 * n)).symm
      have hy_eq : y - 2 * n * (y / (2 * n)) = y % (2 * n) := (Int.emod_def y (2 * n)).symm
      dsimp only
      unfold OMA.S_mse_100293.inRectangle
      rw [hx_eq, hy_eq]
      exact ⟨Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x h3n,
        Int.emod_nonneg y (by omega), Int.emod_lt_of_pos y h2n⟩
    · rintro ⟨q1, q2⟩ hrect
      unfold OMA.S_mse_100293.inRectangle at hrect
      have hx_div : x - 3 * n * (x / (3 * n)) = x % (3 * n) := (Int.emod_def x (3 * n)).symm
      have hy_div : y - 2 * n * (y / (2 * n)) = y % (2 * n) := (Int.emod_def y (2 * n)).symm
      have hx_rem0 : 0 ≤ x % (3 * n) := Int.emod_nonneg x (by omega)
      have hx_rem1 : x % (3 * n) < 3 * n := Int.emod_lt_of_pos x (by omega)
      have hy_rem0 : 0 ≤ y % (2 * n) := Int.emod_nonneg y (by omega)
      have hy_rem1 : y % (2 * n) < 2 * n := Int.emod_lt_of_pos y (by omega)
      have hq1 : q1 = x / (3 * n) := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : q1 ≤ x / (3 * n) - 1 := by omega
          nlinarith
        · have : x / (3 * n) + 1 ≤ q1 := by omega
          nlinarith
      have hq2 : q2 = y / (2 * n) := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : q2 ≤ y / (2 * n) - 1 := by omega
          nlinarith
        · have : y / (2 * n) + 1 ≤ q2 := by omega
          nlinarith
      exact Prod.ext hq1 hq2
