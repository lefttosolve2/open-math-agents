import OMAStatements.S_arxiv_2106_11441
import Mathlib

/-!
Apply the graded Jacobi identity to `(x, x, y)`. All three signs are `-1` because the degrees
are odd, and graded skew-symmetry gives `⁅y, x⁆ = ⁅x, y⁆` for odd degrees. The identity becomes
`-⁅⁅x, x⁆, y⁆ - 2 ⁅⁅x, y⁆, x⁆ = 0`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_11441.main := by
  intro L _ _ G _ bracket _ skew jacobi i j x y hx hy hi hj
  have hij : (-1 : ℝ) ^ (i * j) = -1 := Odd.neg_one_zpow (hi.mul hj)
  have hii : (-1 : ℝ) ^ (i * i) = -1 := Odd.neg_one_zpow (hi.mul hi)
  have hji : (-1 : ℝ) ^ (j * i) = -1 := Odd.neg_one_zpow (hj.mul hi)
  have hsk : bracket y x = bracket x y := by
    rw [skew j i y x hy hx, hji, neg_neg, one_smul]
  have hjac := jacobi i i j x x y hx hx hy
  rw [hij, hii, hji, hsk, neg_one_smul, neg_one_smul] at hjac
  have h2 : (-2 : ℝ) • bracket (bracket x y) x
      = -bracket (bracket x y) x + -bracket (bracket x y) x := by
    rw [show (-2 : ℝ) = -1 + -1 by norm_num, add_smul, neg_one_smul]
  rw [h2]
  rw [add_assoc, neg_add_eq_zero] at hjac
  exact hjac
