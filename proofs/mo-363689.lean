import OMAStatements.S_mo_363689
import Mathlib

/-!
Proof of mo-363689:
Direct verification on `W = ⟨1, -1, 0, 8, -6⟩` over `ℚ`:
* `W.Δ ≠ 0`;
* `t = (3/4, -3/8)` and the four integral points `(1, 1), (1, -2), (35, 188), (35, -223)` are
  nonsingular on `W`;
* `t + t = 0` via `WeierstrassCurve.Affine.Point.add_of_Y_eq`, and the four translations by `t`
  are checked via `WeierstrassCurve.Affine.Point.add_of_X_ne` and rational arithmetic.
-/

namespace MO363689Proof

open OMA.S_mo_363689

lemma nonsing_t : W.toAffine.Nonsingular (3 / 4) (-3 / 8) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  constructor
  · norm_num [W, WeierstrassCurve.toAffine]
  · left; norm_num [W, WeierstrassCurve.toAffine]

lemma nonsing_1 : W.toAffine.Nonsingular 1 1 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  constructor
  · norm_num [W, WeierstrassCurve.toAffine]
  · right; norm_num [W, WeierstrassCurve.toAffine]

lemma nonsing_2 : W.toAffine.Nonsingular 1 (-2) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  constructor
  · norm_num [W, WeierstrassCurve.toAffine]
  · right; norm_num [W, WeierstrassCurve.toAffine]

lemma nonsing_3 : W.toAffine.Nonsingular 35 188 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  constructor
  · norm_num [W, WeierstrassCurve.toAffine]
  · right; norm_num [W, WeierstrassCurve.toAffine]

lemma nonsing_4 : W.toAffine.Nonsingular 35 (-223) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  constructor
  · norm_num [W, WeierstrassCurve.toAffine]
  · right; norm_num [W, WeierstrassCurve.toAffine]

end MO363689Proof

theorem OMA.solution : type_of% @OMA.S_mo_363689.main := by
  refine ⟨?_, MO363689Proof.nonsing_t, MO363689Proof.nonsing_1, MO363689Proof.nonsing_2,
    MO363689Proof.nonsing_3, MO363689Proof.nonsing_4, ?_, ?_, ?_, ?_, ?_⟩
  · simp [OMA.S_mo_363689.W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  · apply WeierstrassCurve.Affine.Point.add_of_Y_eq rfl
    norm_num [OMA.S_mo_363689.W, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY]
  · rw [WeierstrassCurve.Affine.Point.add_of_X_ne (by norm_num),
      WeierstrassCurve.Affine.Point.some.injEq]
    norm_num [OMA.S_mo_363689.W, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.slope]
  · rw [WeierstrassCurve.Affine.Point.add_of_X_ne (by norm_num),
      WeierstrassCurve.Affine.Point.some.injEq]
    norm_num [OMA.S_mo_363689.W, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.slope]
  · rw [WeierstrassCurve.Affine.Point.add_of_X_ne (by norm_num),
      WeierstrassCurve.Affine.Point.some.injEq]
    norm_num [OMA.S_mo_363689.W, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.slope]
  · rw [WeierstrassCurve.Affine.Point.add_of_X_ne (by norm_num),
      WeierstrassCurve.Affine.Point.some.injEq]
    norm_num [OMA.S_mo_363689.W, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.slope]
