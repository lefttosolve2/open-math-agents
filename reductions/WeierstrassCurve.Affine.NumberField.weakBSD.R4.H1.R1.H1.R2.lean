import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H1.R1.H1.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R4.H1.R1.H1
-- Credit: @LiJiaHua1024

/-! Split Hasse–Weil meromorphic continuation for elliptic curves over a
degree-one number field (`Module.finrank ℚ K = 1`) according to whether the
curve possesses a nontrivial `K`-rational 2-torsion point:
H1: curves with a nontrivial `K`-rational 2-torsion point
    (`∃ P : E.Point, P ≠ 0 ∧ 2 • P = 0`), where the mod-2 Galois representation
    is reducible and 2-isogeny / dihedral modularity switches apply;
H2: curves with trivial `K`-rational 2-torsion
    (`∀ P : E.Point, 2 • P = 0 → P = 0`), covering the complementary case where
    no nontrivial rational 2-torsion point exists. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H1_R2

/-- Hasse–Weil meromorphic continuation over degree-1 number fields for curves with nontrivial rational 2-torsion. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    (∃ P : E.Point, P ≠ 0 ∧ 2 • P = 0) →
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

/-- Hasse–Weil meromorphic continuation over degree-1 number fields for curves with trivial rational 2-torsion. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    (∀ P : E.Point, 2 • P = 0 → P = 0) →
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1.H1 := by
  intro htor htriv K _ _ _ E _ hdeg
  classical
  by_cases h2 : ∃ P : E.Point, P ≠ 0 ∧ 2 • P = 0
  · exact htor K E hdeg h2
  · refine htriv K E hdeg ?_
    intro P hP
    by_contra hne
    exact h2 ⟨P, hne, hP⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H1_R2
