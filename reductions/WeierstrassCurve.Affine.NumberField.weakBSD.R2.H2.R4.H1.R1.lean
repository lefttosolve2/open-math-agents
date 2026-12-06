import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R4.H1.R1 of eventual non-vanishing on (1, 1 + eps)
-- Credit: @meat-daemon-404
-- Factors eventual non-vanishing of L(x) as x -> 1+ into finite meromorphic order at s = 1 (H1) and isolated-zeros lemma for meromorphic functions (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H1_R1

open Filter Topology

-- H1: Every Hasse-Weil meromorphic continuation L(E, s) is not identically zero near s = 1.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 ≠ ⊤

-- H2: Isolated-zeros lemma: a function meromorphic at 1 with finite order is eventually nonzero on (1, 1 + eps).
def H2 : Prop :=
  ∀ (L : ℂ → ℂ),
    MeromorphicAt L 1 →
    meromorphicOrderAt L 1 ≠ ⊤ →
    ∀ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4.H1 := by
  intro h1 h2 K _ _ _ E _ L hL
  exact h2 L (hL.1 1) (h1 K E L hL)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H1_R1
