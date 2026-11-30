import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2.R5 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits far-right-ray meromorphic continuation of the Hasse–Weil L-series over an
arbitrary number field `K` by the archimedean signature type of `K`:
- `H1`: totally real number fields (`IsTotallyReal K`), where potential modularity and
  meromorphic continuation are established (Taylor; Freitas–Le Hung–Siksek;
  Boxer–Calegari–Gee–Pilloni).
- `H2`: CM number fields (`IsCMField K`), where potential automorphy and meromorphic
  continuation are established (Allen–Calegari–Caraiani–Gee–Helm–Le Hung–Newton–
  Scholze–Taylor–Thorne).
- `H3`: non-totally-real, non-CM number fields (such as mixed-signature cubics), where
  meromorphic continuation remains open in general.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R5

open NumberField

/-- Far-right-ray meromorphic continuation of `E.LSeries` over totally real number fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    IsTotallyReal K →
    ∃ L : ℂ → ℂ, Meromorphic L ∧
      ∃ σ : ℝ, ∀ x : ℝ, σ < x → L x = WeierstrassCurve.LSeries E x

/-- Far-right-ray meromorphic continuation of `E.LSeries` over CM number fields. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    IsCMField K →
    ∃ L : ℂ → ℂ, Meromorphic L ∧
      ∃ σ : ℝ, ∀ x : ℝ, σ < x → L x = WeierstrassCurve.LSeries E x

/-- Far-right-ray meromorphic continuation of `E.LSeries` over non-totally-real, non-CM fields. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ¬ IsTotallyReal K → ¬ IsCMField K →
    ∃ L : ℂ → ℂ, Meromorphic L ∧
      ∃ σ : ℝ, ∀ x : ℝ, σ < x → L x = WeierstrassCurve.LSeries E x

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1.H2 := by
  intro h1 h2 h3 K _ _ _ E _
  classical
  by_cases hR : IsTotallyReal K
  · exact h1 K E hR
  · by_cases hC : IsCMField K
    · exact h2 K E hC
    · exact h3 K E hR hC

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R5
