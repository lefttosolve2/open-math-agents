import OMAStatements.S_mo_363689
import Mathlib

-- Explicit computation with Mathlib's affine group law: the chord through t and (1, 1) has
-- slope 11/2 and meets the curve again at x = 35, giving t + (1, 1) = (35, -223);
-- the other sums are similar, and t + t = 0 because y(t) = negY(t).

namespace OMA.Proof_mo_363689

open OMA.S_mo_363689 WeierstrassCurve.Affine

theorem ns (x y : ℚ) (he : y ^ 2 + 1 * x * y + 0 * y - (x ^ 3 + (-1) * x ^ 2 + 8 * x + (-6)) = 0)
    (hd : 2 * y + 1 * x + 0 ≠ 0 ∨ 1 * y - (3 * x ^ 2 + 2 * (-1) * x + 8) ≠ 0) :
    W.toAffine.Nonsingular x y := by
  rw [nonsingular_iff']
  refine ⟨(equation_iff' _ _).2 he, ?_⟩
  rcases hd with h | h
  · exact Or.inr h
  · exact Or.inl h

theorem main_proof : W.Δ ≠ 0 ∧
    ∃ (ht : W.toAffine.Nonsingular (3 / 4) (-3 / 8)) (h₁ : W.toAffine.Nonsingular 1 1)
      (h₂ : W.toAffine.Nonsingular 1 (-2)) (h₃ : W.toAffine.Nonsingular 35 188)
      (h₄ : W.toAffine.Nonsingular 35 (-223)),
      WeierstrassCurve.Affine.Point.some _ _ ht + WeierstrassCurve.Affine.Point.some _ _ ht = 0 ∧
      WeierstrassCurve.Affine.Point.some _ _ ht + WeierstrassCurve.Affine.Point.some _ _ h₁ =
        WeierstrassCurve.Affine.Point.some _ _ h₄ ∧
      WeierstrassCurve.Affine.Point.some _ _ ht + WeierstrassCurve.Affine.Point.some _ _ h₂ =
        WeierstrassCurve.Affine.Point.some _ _ h₃ ∧
      WeierstrassCurve.Affine.Point.some _ _ ht + WeierstrassCurve.Affine.Point.some _ _ h₃ =
        WeierstrassCurve.Affine.Point.some _ _ h₂ ∧
      WeierstrassCurve.Affine.Point.some _ _ ht + WeierstrassCurve.Affine.Point.some _ _ h₄ =
        WeierstrassCurve.Affine.Point.some _ _ h₁ := by
  refine ⟨?_, ns _ _ (by norm_num) (by norm_num), ns _ _ (by norm_num) (by norm_num),
    ns _ _ (by norm_num) (by norm_num), ns _ _ (by norm_num) (by norm_num),
    ns _ _ (by norm_num) (by norm_num), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, W]
    norm_num
  · exact Point.add_of_Y_eq rfl (by simp only [negY, W]; norm_num)
  all_goals
    rw [Point.add_of_X_ne (by norm_num)]
    simp only [Point.some.injEq, addY, negAddY, addX, negY, WeierstrassCurve.Affine.slope]
    simp only [W]
    norm_num

end OMA.Proof_mo_363689

open OMA.Proof_mo_363689 in
theorem OMA.solution : type_of% @OMA.S_mo_363689.main := main_proof
