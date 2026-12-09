import Mathlib

/-!
# Geodesic smoothness of f-divergence with respect to the 2-Wasserstein metric

Source: https://mathoverflow.net/questions/322809

We characterize when an `f`-divergence `D_f(P ‖ Q) = ∫ f(dP / dQ) dQ` is geodesically `μ`-smooth
with respect to the 2-Wasserstein metric `W₂` on `ℝ`, for a convex generator `f : (0, ∞) → ℝ`
with `f 1 = 0` and a strictly positive continuous reference probability density `q` with finite
second moment.

Under the Otto Riemannian structure on `(P₂(ℝ), W₂)`, every `C¹` orientation-preserving
diffeomorphism `T : ℝ → ℝ` pushing `P` forward to `P' = T_# P` is the unique `W₂`-optimal
transport map from `P` to `P'`, so the inverse exponential map is `exp_P⁻¹(P') = T - id` and
geodesic `μ`-smoothness takes the form
`D_f(P' ‖ Q) ≤ D_f(P ‖ Q) + ⟨G, T - id⟩_P + (μ / 2) W₂²(P, P')`
for some tangent vector `G ∈ L²(P)` representing `grad D_f(P ‖ Q)`.

The main theorem proves that, regardless of any additional regularity on `f` or `q`,
`D_f(· ‖ Q)` is geodesically `μ`-smooth (for some `μ ∈ ℝ`) if and only if `f` is affine on
`(0, ∞)` (i.e. `f t = a * (t - 1)` for all `t > 0`, making `D_f(· ‖ Q) ≡ 0`).
-/

namespace OMA.S_mo_322809

open MeasureTheory

/-- A strictly positive continuous probability density on `ℝ` with finite second moment. -/
def IsProbDensity2 (q : ℝ → ℝ) : Prop :=
  Continuous q ∧ (∀ x, 0 < q x) ∧ Integrable q volume ∧ (∫ x, q x = 1) ∧
    Integrable (fun x => x ^ 2 * q x) volume

/-- The measure on `ℝ` with density `p` with respect to Lebesgue measure. -/
noncomputable def densityMeasure (p : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (p x))

/-- An admissible probability density `p` relative to `q`: continuous, unit integral, and
bounded above and below by positive multiples of `q`. -/
def IsAdmissibleDensity (q p : ℝ → ℝ) : Prop :=
  Continuous p ∧ (∫ x, p x = 1) ∧
    ∃ m M : ℝ, 0 < m ∧ ∀ x, m * q x ≤ p x ∧ p x ≤ M * q x

/-- The `f`-divergence `D_f(P ‖ Q) = ∫ f(p(x) / q(x)) q(x) dx`. -/
noncomputable def fDiv (f q p : ℝ → ℝ) : ℝ :=
  ∫ x, f (p x / q x) * q x

/-- A coupling of two measures `P` and `P'` on `ℝ`. -/
def IsCoupling (P P' : Measure ℝ) (γ : Measure (ℝ × ℝ)) : Prop :=
  Measure.map Prod.fst γ = P ∧ Measure.map Prod.snd γ = P'

/-- The squared 2-Wasserstein distance `W₂²(P, P')` on `ℝ`. -/
noncomputable def w2Sq (P P' : Measure ℝ) : ℝ :=
  sInf { c : ℝ | ∃ γ : Measure (ℝ × ℝ), IsCoupling P P' γ ∧
    Integrable (fun z : ℝ × ℝ => (z.2 - z.1) ^ 2) γ ∧
    c = ∫ z, (z.2 - z.1) ^ 2 ∂γ }

/-- A `C¹` orientation-preserving diffeomorphism of `ℝ`. Every such map is the unique
`W₂`-optimal transport map pushing `P` to `T_# P`, so `exp_P⁻¹(T_# P) = T - id`. -/
def IsMonotoneDiffeo (T : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 T ∧ Function.Bijective T ∧ ∀ x, 0 < deriv T x

/-- Geodesic `μ`-smoothness of `P ↦ D_f(P ‖ Q)` with respect to `W₂`: at every admissible
density `p`, there exists a `W₂`-gradient `G ∈ L²(P)` such that for every admissible `p'`
and `C¹` monotone optimal transport map `T` with `T_# P = P'`,
`D_f(P' ‖ Q) ≤ D_f(P ‖ Q) + ⟨G, T - id⟩_P + (μ / 2) W₂²(P, P')`. -/
def IsW2GeodesicallySmooth (f q : ℝ → ℝ) (μ : ℝ) : Prop :=
  ∀ p : ℝ → ℝ, IsAdmissibleDensity q p →
    ∃ G : ℝ → ℝ, MemLp G 2 (densityMeasure p) ∧
      ∀ (p' T : ℝ → ℝ), IsAdmissibleDensity q p' → IsMonotoneDiffeo T →
        Measure.map T (densityMeasure p) = densityMeasure p' →
        fDiv f q p' ≤ fDiv f q p +
          (∫ x, G x * (T x - x) ∂(densityMeasure p)) +
          (μ / 2) * w2Sq (densityMeasure p) (densityMeasure p')

/-- Complete characterization of `W₂`-geodesic smoothness of `f`-divergences: for any convex
`f : (0, ∞) → ℝ` with `f 1 = 0` and any strictly positive continuous probability density `q`
with finite second moment, `D_f(· ‖ Q)` is geodesically `μ`-smooth for some `μ ∈ ℝ` if and
only if `f` is affine on `(0, ∞)`. -/
theorem main :
    ∀ (f q : ℝ → ℝ),
      ConvexOn ℝ (Set.Ioi 0) f → f 1 = 0 → IsProbDensity2 q →
        ((∃ μ : ℝ, IsW2GeodesicallySmooth f q μ) ↔
          ∃ a : ℝ, ∀ t : ℝ, 0 < t → f t = a * (t - 1)) := by
  sorry

end OMA.S_mo_322809
