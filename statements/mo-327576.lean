import Mathlib

/-!
# First variation in L² sense of the square of the Wasserstein metric

Source: https://mathoverflow.net/questions/327576

Consider the squared quadratic Wasserstein functional `ℱ(ρ) = W₂²(μ, ρ)` on the space
`𝒫_{ac,2}(Ω)` of Borel probability measures on `Ω` that are absolutely continuous with respect
to Lebesgue measure and have finite second moment. On a bounded domain `Ω ⊂ ℝ^d`, Santambrogio
(*Optimal Transport for Applied Mathematicians*, Chapter 7, Proposition 7.17) shows that the
first variation of `ℱ` at `ρ` is represented by a Kantorovich potential `φ` from `ρ` to `μ`
for the quadratic cost `dist(x, y)²`: along convex perturbations `(1 - ε) ρ + ε σ`, the right
derivative at `ε = 0` equals `∫ φ d(σ - ρ)`.

The post asks whether this first-variation representation in the `L²` sense continues to hold
on the unbounded domain `Ω = ℝ^d`. The open-ended follow-up asking how to adapt the proof or
what extra hypotheses suffice is not formalized here.
-/

namespace OMA.S_mo_327576

open MeasureTheory
open scoped ENNReal

/-- A Borel probability measure on `ℝ^d` belongs to `𝒫_{ac,2}(ℝ^d)` if it is absolutely
continuous with respect to Lebesgue measure and has finite second moment. -/
def InPac2 {d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsProbabilityMeasure ρ ∧
    ρ ≪ volume ∧
    (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂ρ) < ⊤

/-- A measure on `ℝ^d` has an `L²` Lebesgue density. -/
def HasL2Density {d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
    (∀ x, 0 ≤ f x) ∧
    MemLp f 2 volume ∧
    ρ = volume.withDensity (fun x => ENNReal.ofReal (f x))

/-- A transport plan (coupling) between measures `μ` and `ρ` on `ℝ^d`. -/
def IsCoupling {d : ℕ}
    (μ ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : Prop :=
  Measure.map Prod.fst π = μ ∧ Measure.map Prod.snd π = ρ

/-- The squared quadratic Wasserstein distance `W₂²(μ, ρ)` on `ℝ^d`. -/
noncomputable def w2Sq {d : ℕ}
    (μ ρ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (⨅ (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (_ : IsCoupling μ ρ π),
    ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ 2) ∂π).toReal

/-- `φ` is a Kantorovich potential from `ρ` to `μ` for the quadratic cost `dist(x, y)²`. -/
def IsKantorovichPotential {d : ℕ}
    (ρ μ : Measure (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Integrable φ ρ ∧
    ∃ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
      Integrable ψ μ ∧
      (∀ x y : EuclideanSpace ℝ (Fin d), φ x + ψ y ≤ dist x y ^ 2) ∧
      ∫ x, φ x ∂ρ + ∫ y, ψ y ∂μ = w2Sq μ ρ

/-- Convex perturbation `(1 - ε) ρ + ε σ` of `ρ` toward `σ`. -/
noncomputable def convexComb {d : ℕ}
    (ρ σ : Measure (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ENNReal.ofReal (1 - ε) • ρ + ENNReal.ofReal ε • σ

/-- Does the `L²`-sense first variation of `ρ ↦ W₂²(μ, ρ)` on `𝒫_{ac,2}(ℝ^d)` equal a
Kantorovich potential from `ρ` to `μ` for all `d ≥ 1` and all `μ, ρ ∈ 𝒫_{ac,2}(ℝ^d)` (with `L²`
densities)? -/
theorem main :
    ∀ (d : ℕ), 0 < d →
      ∀ (μ ρ : Measure (EuclideanSpace ℝ (Fin d))),
        InPac2 μ → InPac2 ρ → HasL2Density ρ →
          ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
            IsKantorovichPotential ρ μ φ ∧
            ∀ σ : Measure (EuclideanSpace ℝ (Fin d)),
              InPac2 σ → HasL2Density σ →
                Integrable φ σ ∧
                Filter.Tendsto
                  (fun ε : ℝ => (w2Sq μ (convexComb ρ σ ε) - w2Sq μ ρ) / ε)
                  (nhdsWithin 0 (Set.Ioi 0))
                  (nhds (∫ x, φ x ∂σ - ∫ x, φ x ∂ρ)) := by
  sorry

end OMA.S_mo_327576
