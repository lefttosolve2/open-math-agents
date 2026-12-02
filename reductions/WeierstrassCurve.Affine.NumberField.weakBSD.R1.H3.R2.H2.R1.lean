import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R1.H3.R2.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R1.H3.R2.H2
-- Credit: @LiJiaHua1024

/-!
Splits finiteness of the 2-torsion of the Tate-Shafarevich group `Sha(E/K)[2]` over number
fields into two classical 2-descent regimes:
- `H1`: curves with a nontrivial `K`-rational 2-torsion point (where descent by 2-isogeny
  applies).
- `H2`: curves with trivial `K`-rational 2-torsion (the full 2-descent regime without a
  rational 2-isogeny).
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R2_H2_R1

/-- Finiteness of `Sha(E/K)[2]` when `E(K)` has a nontrivial 2-torsion point
(the 2-isogeny descent regime). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    (∃ P : E.«Point», P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    Finite {x : E.tateShafarevich // 2 • x = 0}

/-- Finiteness of `Sha(E/K)[2]` when `E(K)[2]` is trivial
(the full 2-descent regime without a rational 2-isogeny). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    (∀ P : E.«Point», (2 : ℕ) • P = 0 → P = 0) →
    Finite {x : E.tateShafarevich // 2 • x = 0}

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R2.H2 := by
  intro h1 h2 K _ _ _ E _
  by_cases h : ∃ P : E.«Point», P ≠ 0 ∧ (2 : ℕ) • P = 0
  · exact h1 K E h
  · apply h2 K E
    intro P hP
    by_contra hne
    exact h ⟨P, hne, hP⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R2_H2_R1
