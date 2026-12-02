import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R4.H3.R1.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R4.H3.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits the finite-order central logarithmic-derivative upper bound into two analytic pieces:
- `H1`: Local Weierstrass factorization decomposition of `Re((x - 1) * logDeriv L x)` near `s = 1`
  as the integer order `m` plus the regular holomorphic remainder `Re((x - 1) * logDeriv g x)` for
  an analytic function `g` with `g 1 ≠ 0`.
- `H2`: Eventual upper bound `Re((x - 1) * logDeriv g x) ≤ 1 / 2` as `x → 1⁺` for any function `g`
  analytic and nonvanishing at `1`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R1_H1_R1

open Filter Topology

/-- Local logarithmic-derivative decomposition at `s = 1`: when `meromorphicOrderAt L 1 = m`,
`Re((x - 1) * logDeriv L x)` splits eventually as `x → 1⁺` into `m` plus the regular
logarithmic-derivative term of a function `g` analytic and nonvanishing at `1`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) →
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧ g 1 ≠ 0 ∧
      ∀ᶠ x : ℝ in 𝓝[>] 1,
        (((x : ℂ) - 1) * logDeriv L (x : ℂ)).«re» =
          (m : ℝ) + (((x : ℂ) - 1) * logDeriv g (x : ℂ)).«re»

/-- Regular holomorphic remainder bound: for any function `g : ℂ → ℂ` analytic and nonvanishing
at `1`, `Re((x - 1) * logDeriv g x) ≤ 1 / 2` eventually as `x → 1⁺`. -/
def H2 : Prop :=
  ∀ g : ℂ → ℂ, AnalyticAt ℂ g 1 → g 1 ≠ 0 →
    ∀ᶠ x : ℝ in 𝓝[>] 1,
      (((x : ℂ) - 1) * logDeriv g (x : ℂ)).«re» ≤ 1 / 2

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R1.H1 := by
  intro h1 h2 K _ _ _ E _ L hL m hm
  obtain ⟨g, hg, hne, hdecomp⟩ := h1 K E L hL m hm
  filter_upwards [hdecomp, h2 g hg hne] with x hxeq hrem
  linarith

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R1_H1_R1
