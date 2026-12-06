import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R6 of logarithmic-derivative rank recovery
-- Credit: @meat-daemon-404
-- Factors the log-derivative estimate into meromorphic order equality (H1) and a pure complex-analytic log-derivative residue lemma (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R6

open Filter Topology

-- H1: Analytic rank equals algebraic rank for every meromorphic continuation L of E over K.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = Module.finrank ℤ E.Point

-- H2: For any function meromorphic at 1 with finite order r : N, ((x - 1) * L'(x)/L(x)).re stays within 1/2 of r frequently on (1, infty).
def H2 : Prop :=
  ∀ (L : ℂ → ℂ) (r : ℕ),
    MeromorphicAt L 1 →
    meromorphicOrderAt L 1 = (r : WithTop ℤ) →
    ∃ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      |(((x : ℂ) - 1) * logDeriv L (x : ℂ)).re - (r : ℝ)| ≤ 1 / 2

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2.H2 := by
  intro h1 h2 K _ _ _ E _ L hL
  exact h2 L (Module.finrank ℤ E.Point) (hL.1 1) (h1 K E L hL)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R6
