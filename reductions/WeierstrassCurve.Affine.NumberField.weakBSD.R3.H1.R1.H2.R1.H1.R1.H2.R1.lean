import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H1_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2.R1.H1.R1.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2.R1.H1.R1.H2
-- Credit: @LiJiaHua1024

/-!
Split meromorphic continuation for non-CM elliptic curves over `ℚ` by integrality of the
`j`-invariant (Silverman, The Arithmetic of Elliptic Curves, Chapter VII, Proposition 5.5):
1. `H1`: integral `j`-invariant (`E.«j».den = 1`), that is, curves with potentially good reduction at
   every finite prime (every bad prime is necessarily additive, requiring the full
   Breuil-Conrad-Diamond-Taylor 2001 non-semistable modularity machinery).
2. `H2`: non-integral `j`-invariant (`1 < E.«j».den`), that is, curves with potentially multiplicative
   (Tate-curve / Steinberg) reduction at every prime dividing `E.«j».den`, which includes all
   semistable elliptic curves over `ℚ` (Wiles 1995 and Taylor-Wiles 1995).
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H1_R1_H2_R1

/-- Meromorphic continuation for non-CM elliptic curves over `ℚ` with integral `j`-invariant
(potentially good reduction everywhere). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j» ∉ ({0, 1728, -3375, 8000, -32768, 54000, 287496, -884736, -12288000, 16581375,
      -884736000, -147197952000, -262537412640768000} : Set ℚ) →
    E.«j».den = 1 →
    ∃ L : ℂ → ℂ, Meromorphic L ∧
      ∃ σ : ℝ, ∀ x : ℝ, σ < x → L x = WeierstrassCurve.LSeries E x

/-- Meromorphic continuation for non-CM elliptic curves over `ℚ` with non-integral `j`-invariant
(potentially multiplicative reduction at some prime). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j» ∉ ({0, 1728, -3375, 8000, -32768, 54000, 287496, -884736, -12288000, 16581375,
      -884736000, -147197952000, -262537412640768000} : Set ℚ) →
    1 < E.«j».den →
    ∃ L : ℂ → ℂ, Meromorphic L ∧
      ∃ σ : ℝ, ∀ x : ℝ, σ < x → L x = WeierstrassCurve.LSeries E x

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 E _ hj
  have hpos : 0 < E.«j».den := E.«j».den_pos
  by_cases hden : E.«j».den = 1
  · exact h1 E hj hden
  · exact h2 E hj (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H1_R1_H2_R1
