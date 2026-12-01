import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R1.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R1.H2
-- Credit: @LiJiaHua1024

/-! Split the Mordell-Weil finite-generation theorem `Module.Finite ℤ E.Point`
for elliptic curves `E` over `ℚ` by automorphism-group `j`-invariant regime:
- `H1`: `E.«j» = 0` (CM sextic-twist family `y^2 = x^3 + D` with `Aut(E) ≅ μ_6`);
- `H2`: `E.«j» = 1728` (CM quartic-twist family `y^2 = x^3 + D x` with `Aut(E) ≅ μ_4`);
- `H3`: `E.«j» ≠ 0 ∧ E.«j» ≠ 1728` (generic curves with `Aut(E) = {±1}`). -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1_H2_R2

/-- Mordell-Weil finite generation for elliptic curves over `ℚ` with `j = 0`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j» = 0 → Module.Finite ℤ E.Point

/-- Mordell-Weil finite generation for elliptic curves over `ℚ` with `j = 1728`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j» = 1728 → Module.Finite ℤ E.Point

/-- Mordell-Weil finite generation for generic elliptic curves over `ℚ` (`j ≠ 0, 1728`). -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j» ≠ 0 → E.«j» ≠ 1728 → Module.Finite ℤ E.Point

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1.H2 := by
  intro h0 h1728 hgen E _
  by_cases hj0 : E.«j» = 0
  · exact h0 E hj0
  · by_cases hj1728 : E.«j» = 1728
    · exact h1728 E hj1728
    · exact hgen E hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1_H2_R2
