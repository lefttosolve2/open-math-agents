import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R1.H2
-- Credit: @LiJiaHua1024

/-! Split the Mordell-Weil finite generation theorem (`Module.Finite ℤ E.Point`)
for elliptic curves `E` over `ℚ` into three classical arithmetic descent regimes
by `ℚ`-rational 2-torsion and integrality of the `j`-invariant:
H1: curves with a non-trivial `ℚ`-rational 2-torsion point, amenable to descent
    via 2-isogeny;
H2: curves with trivial `ℚ`-rational 2-torsion and integral `j`-invariant
    (`E.«j».den = 1`, potentially good reduction at every finite prime,
    covering all CM curves over `ℚ`);
H3: curves with trivial `ℚ`-rational 2-torsion and non-integral `j`-invariant
    (`E.«j».den ≠ 1`, potentially multiplicative reduction at some finite prime). -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1_H2_R1

open WeierstrassCurve WeierstrassCurve.Affine

/-- Mordell-Weil finite generation over `ℚ` for elliptic curves with a non-trivial
`ℚ`-rational 2-torsion point. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∃ P : E.Point, P ≠ 0 ∧ 2 • P = 0) →
    Module.Finite ℤ E.Point

/-- Mordell-Weil finite generation over `ℚ` for elliptic curves with trivial `ℚ`-rational
2-torsion and integral `j`-invariant. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∀ P : E.Point, 2 • P = 0 → P = 0) →
    E.«j».den = 1 →
    Module.Finite ℤ E.Point

/-- Mordell-Weil finite generation over `ℚ` for elliptic curves with trivial `ℚ`-rational
2-torsion and non-integral `j`-invariant. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∀ P : E.Point, 2 • P = 0 → P = 0) →
    E.«j».den ≠ 1 →
    Module.Finite ℤ E.Point

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1.H2 := by
  intro htor hgood hmult E _
  classical
  by_cases ht : ∃ P : E.Point, P ≠ 0 ∧ 2 • P = 0
  · exact htor E ht
  · have hnotor : ∀ P : E.Point, 2 • P = 0 → P = 0 := by
      intro P h2P
      by_contra hne
      exact ht ⟨P, hne, h2P⟩
    by_cases hj : E.«j».den = 1
    · exact hgood E hnotor hj
    · exact hmult E hnotor hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1_H2_R1
