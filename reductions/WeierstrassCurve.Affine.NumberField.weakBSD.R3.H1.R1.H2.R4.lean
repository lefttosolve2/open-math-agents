import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2.R4 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2
-- Credit: @LiJiaHua1024

/-!
Meromorphic continuation of the L-series of an elliptic curve over an arbitrary number field `K`
splits cleanly by whether the curve lies in one of the two extra-automorphism CM loci (`j = 0`,
with CM by `ℤ[ζ₃]`, and `j = 1728`, with CM by `ℤ[i]`) or in the generic locus (`j ≠ 0` and
`j ≠ 1728`). On the two CM loci, Deuring's theorem identifies the L-series with a Hecke
Grössencharakter L-function, giving entire continuation over every number field `K` regardless of
degree or signature. The generic locus isolates the non-CM open core.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R4

/-- Meromorphic continuation on a right real ray for elliptic curves with `j = 0` over any number
field (CM by `ℤ[ζ₃]`, covered by Deuring's theorem). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    E.«j» = 0 →
    ∃ L : ℂ → ℂ, Meromorphic L ∧
      ∃ σ : ℝ, ∀ x : ℝ, σ < x → L x = WeierstrassCurve.LSeries E x

/-- Meromorphic continuation on a right real ray for elliptic curves with `j = 1728` over any
number field (CM by `ℤ[i]`, covered by Deuring's theorem). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    E.«j» = 1728 →
    ∃ L : ℂ → ℂ, Meromorphic L ∧
      ∃ σ : ℝ, ∀ x : ℝ, σ < x → L x = WeierstrassCurve.LSeries E x

/-- Meromorphic continuation on a right real ray for elliptic curves with generic invariant
(`j ≠ 0` and `j ≠ 1728`) over any number field. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    E.«j» ≠ 0 → E.«j» ≠ 1728 →
    ∃ L : ℂ → ℂ, Meromorphic L ∧
      ∃ σ : ℝ, ∀ x : ℝ, σ < x → L x = WeierstrassCurve.LSeries E x

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1.H2 := by
  intro h1 h2 h3 K _ _ _ E _
  by_cases h0 : E.«j» = 0
  · exact h1 K E h0
  · by_cases h1728 : E.«j» = 1728
    · exact h2 K E h1728
    · exact h3 K E h0 h1728

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R4
