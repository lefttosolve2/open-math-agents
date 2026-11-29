import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H1.R1 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H1
-- Credit: @PetrouilFan

/-!
Mordell-Weil finite generation over `ℚ` by a genuine two-step descent.

`H1` is weak Mordell-Weil: the quotient of the rational-point group by twice
itself has finite index, i.e. `E(ℚ) / 2E(ℚ)` is finite.

`H2` is the height-descent input: a nonnegative function on rational points
satisfying the approximate parallelogram law with finite sublevel sets (the
Northcott property). These are the two classical ingredients of the standard
proof of the Mordell-Weil theorem.

The bridge is proved outright from Mathlib's `AddCommGroup.fg_of_descent'`,
which turns exactly these two inputs into finite generation of the abelian
group, combined with `Module.Finite.iff_addGroup_fg`. Both hypotheses are
load-bearing and neither is a restatement of the goal.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H1_R1

/-- Weak Mordell-Weil: `E(ℚ) / 2E(ℚ)` is finite. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (nsmulAddMonoidHom (α := E.Point) 2).range.FiniteIndex

/-- Height descent: a nonnegative height on rational points with the approximate
    parallelogram law and finite sublevel sets. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (h : E.Point → ℝ) (C : ℝ),
      (∀ x, 0 ≤ h x) ∧
      (∀ x y, |h (x + y) + h (x - y) - 2 * (h x + h y)| ≤ C) ∧
      Northcott h

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2.H1 := by
  intro hw ht E hE
  obtain ⟨h, C, hnonneg, hpara, hnorth⟩ := ht E
  have hfg : AddGroup.FG E.Point :=
    @AddCommGroup.fg_of_descent' E.Point inferInstance h C (hw E) hnonneg hpara hnorth
  exact Module.Finite.iff_addGroup_fg.mpr hfg

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H1_R1
