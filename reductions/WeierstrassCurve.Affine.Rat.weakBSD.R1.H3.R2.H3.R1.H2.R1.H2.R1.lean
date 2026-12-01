import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R1.H2.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R1.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the vanishing-order parity deduction from a local functional equation at `z = 1`
into two independent steps:
- `H1`: Leading-term reflection under `z ↦ 2 - z` forces `(-1 : ℂ) ^ r = (-1 : ℂ) ^ a`.
- `H2`: Equality of powers of `-1` in `ℂ` implies `r % 2 = a % 2`.
-/

open Filter WeierstrassCurve
open scoped Topology

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H2_R1_H2_R1

/-- Local reflection symmetry `G (2 - z) = (-1)^r * G z` around `z = 1` with vanishing order `a` forces `(-1)^r = (-1)^a`. -/
def H1 : Prop :=
  ∀ (G : ℂ → ℂ) (r a : ℕ), AnalyticAt ℂ G 1 →
    meromorphicOrderAt G 1 = (a : WithTop ℤ) →
    (∀ᶠ z in 𝓝 (1 : ℂ), G (2 - z) = (-1 : ℂ) ^ r * G z) →
    (-1 : ℂ) ^ r = (-1 : ℂ) ^ a

/-- Equality `(-1 : ℂ) ^ r = (-1 : ℂ) ^ a` forces `r` and `a` to have the same parity. -/
def H2 : Prop :=
  ∀ (r a : ℕ), (-1 : ℂ) ^ r = (-1 : ℂ) ^ a → r % 2 = a % 2

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H2_R1.H2 := by
  intro hsign hpar G r a hG ha hfe
  exact hpar r a (hsign G r a hG ha hfe)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H2_R1_H2_R1
