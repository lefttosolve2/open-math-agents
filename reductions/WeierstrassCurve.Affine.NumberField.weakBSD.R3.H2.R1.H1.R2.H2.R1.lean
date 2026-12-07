import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H1_R2

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R1.H1.R2.H2.R1 of signed functional equation near s = 1
-- Credit: @meat-daemon-404
-- Splits the completed functional equation with root number (-1)^rank into even rank (+1, H1) and odd rank (-1, H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H1_R2_H2_R1

open Filter Topology

-- H1: Even algebraic rank implies +1 functional equation near s = 1.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Even (Module.finrank ℤ E.Point) →
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ z : ℂ in nhdsWithin 1 {1}ᶜ,
        (c : ℂ) ^ (-(2 - z)) * Complex.Gamma (2 - z) ^ Module.finrank ℚ K * L (2 - z) =
          (c : ℂ) ^ (-z) * Complex.Gamma z ^ Module.finrank ℚ K * L z

-- H2: Odd algebraic rank implies -1 functional equation near s = 1.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Odd (Module.finrank ℤ E.Point) →
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ z : ℂ in nhdsWithin 1 {1}ᶜ,
        (c : ℂ) ^ (-(2 - z)) * Complex.Gamma (2 - z) ^ Module.finrank ℚ K * L (2 - z) =
          -((c : ℂ) ^ (-z) * Complex.Gamma z ^ Module.finrank ℚ K * L z)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H1_R2.H2 := by
  intro h1 h2 K _ _ _ E _ L hL
  rcases Nat.even_or_odd (Module.finrank ℤ E.Point) with hev | hodd
  · obtain ⟨c, hc, hfe⟩ := h1 K E L hL hev
    refine ⟨c, hc, hfe.mono fun z hz ↦ ?_⟩
    rw [hev.neg_one_pow, one_mul]
    exact hz
  · obtain ⟨c, hc, hfe⟩ := h2 K E L hL hodd
    refine ⟨c, hc, hfe.mono fun z hz ↦ ?_⟩
    rw [hodd.neg_one_pow, neg_one_mul]
    exact hz

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H1_R2_H2_R1
