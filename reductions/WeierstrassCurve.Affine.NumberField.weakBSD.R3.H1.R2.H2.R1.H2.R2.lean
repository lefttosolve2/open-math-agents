import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H2.R1.H2.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Split the local functional-equation symmetry of `deriv (logDeriv G)` about `1` by the degree
`Module.finrank ℚ K` of the base number field `K` over `ℚ`:
- `H1`: degree `1` (`K ≃ ℚ`), where modularity (Wiles, Taylor-Wiles, Breuil-Conrad-Diamond-Taylor)
  and Hecke's functional equation establish the symmetry unconditionally;
- `H2`: degree `2` (quadratic fields), where modularity is established for all real quadratic
  fields (Freitas-Le Hung-Siksek) and studied via Bianchi forms for imaginary quadratic fields;
- `H3`: degree `≥ 3`, where automorphy and the Hasse-Weil functional equation remain largely open.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1_H2_R2

open Filter
open scoped Topology

/-- Local logarithmic-derivative symmetry for elliptic curves over degree-`1` number fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (F G : ℂ → ℂ) (n : ℕ),
    Module.finrank ℚ K = 1 →
    AnalyticOnNhd ℂ F {s | 1 / 2 < s.«re»} →
    (∀ s : ℂ, 3 / 2 < s.«re» → F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s) →
    AnalyticAt ℂ G 1 → G 1 ≠ 0 → (F =ᶠ[𝓝 (1 : ℂ)] fun z ↦ (z - 1) ^ n * G z) →
    ∃ᶠ z in 𝓝[≠] (1 : ℂ), deriv (logDeriv G) z = deriv (logDeriv G) (2 - z)

/-- Local logarithmic-derivative symmetry for elliptic curves over quadratic number fields. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (F G : ℂ → ℂ) (n : ℕ),
    Module.finrank ℚ K = 2 →
    AnalyticOnNhd ℂ F {s | 1 / 2 < s.«re»} →
    (∀ s : ℂ, 3 / 2 < s.«re» → F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s) →
    AnalyticAt ℂ G 1 → G 1 ≠ 0 → (F =ᶠ[𝓝 (1 : ℂ)] fun z ↦ (z - 1) ^ n * G z) →
    ∃ᶠ z in 𝓝[≠] (1 : ℂ), deriv (logDeriv G) z = deriv (logDeriv G) (2 - z)

/-- Local logarithmic-derivative symmetry for elliptic curves over number fields of degree `≥ 3`. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (F G : ℂ → ℂ) (n : ℕ),
    3 ≤ Module.finrank ℚ K →
    AnalyticOnNhd ℂ F {s | 1 / 2 < s.«re»} →
    (∀ s : ℂ, 3 / 2 < s.«re» → F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s) →
    AnalyticAt ℂ G 1 → G 1 ≠ 0 → (F =ᶠ[𝓝 (1 : ℂ)] fun z ↦ (z - 1) ^ n * G z) →
    ∃ᶠ z in 𝓝[≠] (1 : ℂ), deriv (logDeriv G) z = deriv (logDeriv G) (2 - z)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1.H2 := by
  intro h1 h2 h3 K _ _ _ E _ F G n hF hser hG hG1 hFG
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E F G n hd1 hF hser hG hG1 hFG
  · by_cases hd2 : Module.finrank ℚ K = 2
    · exact h2 K E F G n hd2 hF hser hG hG1 hFG
    · exact h3 K E F G n (by omega) hF hser hG hG1 hFG

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1_H2_R2
