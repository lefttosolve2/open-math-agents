import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H3.R1.H2.R1.H1.R1 of dyadic Laurent leading-term limit
-- Credit: @meat-daemon-404
-- Factors the dyadic Laurent leading-term limit into non-identical vanishing at s = 1 (H1) and a pure complex-analytic Laurent limit lemma (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H2_R1_H1_R1

open Filter Topology WeierstrassCurve

-- H1: Every Hasse-Weil meromorphic continuation L(E, s) has finite meromorphic order at s = 1.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 ≠ ⊤

-- H2: Complex-analytic Laurent leading-term lemma: meromorphic order d at 1 implies 2^(n*d) * L(1 + 2^(-n)) -> c != 0.
def H2 : Prop :=
  ∀ (L : ℂ → ℂ) (d : ℤ),
    MeromorphicAt L 1 →
    meromorphicOrderAt L 1 = (d : WithTop ℤ) →
    ∃ c : ℂ, c ≠ 0 ∧
      Tendsto (fun n : ℕ ↦ (2 : ℂ) ^ ((n : ℤ) * d) * L (1 + (2 : ℂ)⁻¹ ^ n)) atTop (𝓝 c)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H2_R1.H1 := by
  intro h1 h2 K _ _ _ E _ L hL
  have hne := h1 K E L hL
  rcases WithTop.ne_top_iff_exists.mp hne with ⟨d, hd⟩
  obtain ⟨c, hc, hlim⟩ := h2 L d (hL.1 1) hd.symm
  exact ⟨d, c, hd.symm, hc, hlim⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H2_R1_H1_R1
