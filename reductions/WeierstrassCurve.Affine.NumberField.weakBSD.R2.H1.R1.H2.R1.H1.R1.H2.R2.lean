import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H1.R1.H2.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H1.R1.H2
-- Credit: @LiJiaHua1024

/-!
# Field-degree and signature split of small-argument theta integrability

Splits the universal quantifier over number fields `K` in small-argument
integrability of the multi-dimensional theta profile on `(0, 1]` into three
arithmetically distinct regimes:
- `H1`: degree-one number fields (`Module.finrank ℚ K = 1`), where the
  auxiliary integral is empty (`W x = Real.exp (-x)`) and integrability on
  `(0, 1]` follows from modularity of elliptic curves over `ℚ`.
- `H2`: totally real number fields of degree `≥ 2`, where potential automorphy
  and modularity over totally real fields apply.
- `H3`: non-totally-real number fields of degree `≥ 2`, the remaining general
  regime.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1_H2_R2

open MeasureTheory Set NumberField

/-- Degree-one number fields (`[K : ℚ] = 1`). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    let W := fun x : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.exp (-(x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    IntegrableOn (fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)) (Ioc 0 1)

/-- Totally real number fields of degree greater than one. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    1 < Module.finrank ℚ K → IsTotallyReal K →
    let W := fun x : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.exp (-(x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    IntegrableOn (fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)) (Ioc 0 1)

/-- Non-totally-real number fields of degree greater than one. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    1 < Module.finrank ℚ K → ¬ IsTotallyReal K →
    let W := fun x : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.exp (-(x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    IntegrableOn (fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)) (Ioc 0 1)

theorem main :
    H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 K _ _ _ E _
  classical
  by_cases hdeg : Module.finrank ℚ K = 1
  · exact @h1 K _ _ _ E _ hdeg
  · have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
    have hlt : 1 < Module.finrank ℚ K := lt_of_le_of_ne hpos (Ne.symm hdeg)
    by_cases htr : IsTotallyReal K
    · exact @h2 K _ _ _ E _ hlt htr
    · exact @h3 K _ _ _ E _ hlt htr

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1_H2_R2
