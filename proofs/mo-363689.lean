import OMAStatements.S_mo_363689
import Mathlib

open WeierstrassCurve WeierstrassCurve.Affine OMA.S_mo_363689

-- Problem: The action of a subgroup of the torsion group of elliptic curves on integral points?
-- Upstream: formal-conjectures statements/mo-363689.lean:0 (declaration main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_363689.main := by
  have ht : W.toAffine.Nonsingular (3 / 4 : ℚ) (-3 / 8) := by
    rw [nonsingular_iff', equation_iff]
    norm_num [W]
  have h1 : W.toAffine.Nonsingular (1 : ℚ) (1) := by
    rw [nonsingular_iff', equation_iff]
    norm_num [W]
  have h2 : W.toAffine.Nonsingular (1 : ℚ) (-2) := by
    rw [nonsingular_iff', equation_iff]
    norm_num [W]
  have h3 : W.toAffine.Nonsingular (35 : ℚ) (188) := by
    rw [nonsingular_iff', equation_iff]
    norm_num [W]
  have h4 : W.toAffine.Nonsingular (35 : ℚ) (-223) := by
    rw [nonsingular_iff', equation_iff]
    norm_num [W]
  refine ⟨?_, ht, h1, h2, h3, h4, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Δ, b₂, b₄, b₆,
      b₈, W]
  · exact Point.add_self_of_Y_eq
      (by norm_num [negY, W])
  · rw [Point.add_of_X_ne (by norm_num), Point.some.injEq]
    rw [slope_of_X_ne (by norm_num)]
    norm_num [addX, addY, negAddY,
      negY, W]
  · rw [Point.add_of_X_ne (by norm_num), Point.some.injEq]
    rw [slope_of_X_ne (by norm_num)]
    norm_num [addX, addY, negAddY,
      negY, W]
  · rw [Point.add_of_X_ne (by norm_num), Point.some.injEq]
    rw [slope_of_X_ne (by norm_num)]
    norm_num [addX, addY, negAddY,
      negY, W]
  · rw [Point.add_of_X_ne (by norm_num), Point.some.injEq]
    rw [slope_of_X_ne (by norm_num)]
    norm_num [addX, addY, negAddY,
      negY, W]

