import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R4.H3.R4 of eventual log-derivative upper bound
-- Credit: @meat-daemon-404
-- Factors ((x - 1) L'(x)/L(x)).re <= rank + 1/2 eventually on (1, infty) into finite analytic rank <= algebraic rank (H1) and a complex-analytic log-derivative upper bound (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R4

open Filter Topology

-- H1: Analytic rank at s = 1 is finite and at most algebraic rank over number fields.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∃ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) ∧ m ≤ (Module.finrank ℤ E.Point : ℤ)

-- H2: Complex-analytic lemma: meromorphic order m <= r at 1 implies ((x - 1) L'(x)/L(x)).re <= r + 1/2 eventually on (1, infty).
def H2 : Prop :=
  ∀ (L : ℂ → ℂ) (r : ℕ) (m : ℤ),
    MeromorphicAt L 1 →
    meromorphicOrderAt L 1 = (m : WithTop ℤ) →
    m ≤ (r : ℤ) →
    ∀ᶠ x : ℝ in 𝓝[>] 1, (((x : ℂ) - 1) * logDeriv L (x : ℂ)).re ≤ (r : ℝ) + 1 / 2

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4.H3 := by
  intro h1 h2 K _ _ _ E _ L hL
  obtain ⟨m, hm, hle⟩ := h1 K E L hL
  exact h2 L (Module.finrank ℤ E.Point) m (hL.1 1) hm hle

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R4
