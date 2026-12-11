import OMAStatements.S_mo_363689
import Mathlib

open WeierstrassCurve Affine OMA.S_mo_363689 in
theorem OMA.solution : type_of% @OMA.S_mo_363689.main := by
  have n (x y : ℚ) (h : y ^ 2 + x * y = x ^ 3 - x ^ 2 + 8 * x - 6 ∧
      (¬y - (3 * x ^ 2 + -(2 * x) + 8) = 0 ∨ ¬2 * y + x = 0) := by norm_num) : W.toAffine.Nonsingular x y := by
    rw [nonsingular_iff', equation_iff]; simp [W]; exact ⟨by linarith [h.1], h.2⟩
  refine ⟨by norm_num [Δ, b₂, b₄, b₆, b₈, W], n (3/4) (-3/8), n 1 1, n 1 (-2), n 35 188, n 35 (-223),
    Point.add_self_of_Y_eq (by norm_num [negY, W]), ?_, ?_, ?_, ?_⟩ <;>
  rw [Point.add_of_X_ne (by norm_num), Point.some.injEq, slope_of_X_ne (by norm_num)] <;>
  norm_num [addX, addY, negAddY, negY, W]
