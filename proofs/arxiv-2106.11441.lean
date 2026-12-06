import OMAStatements.S_arxiv_2106_11441
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_11441.main := by
  intro L _ _ G _ bracket _ skew jacobi i j x y hx hy hi hj
  have hii : (-1 : ℝ) ^ (i * i) = -1 := (hi.mul hi).neg_one_zpow
  have hij : (-1 : ℝ) ^ (i * j) = -1 := (hi.mul hj).neg_one_zpow
  have hji : (-1 : ℝ) ^ (j * i) = -1 := (hj.mul hi).neg_one_zpow
  have hskew : bracket y x = bracket x y := by
    have h := skew j i y x hy hx
    rw [hji] at h
    simpa using h
  have hjc := jacobi i i j x x y hx hx hy
  rw [hij, hii, hji, hskew] at hjc
  simp only [neg_smul, one_smul] at hjc
  have h1 : -(bracket (bracket x x) y + (bracket (bracket x y) x + bracket (bracket x y) x)) = 0 := by
    rw [← hjc]
    abel
  rw [neg_eq_zero] at h1
  have hres := eq_neg_of_add_eq_zero_left h1
  rw [hres, ← two_smul ℝ, ← neg_smul]
