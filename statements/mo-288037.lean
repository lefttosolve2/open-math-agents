import Mathlib

/-!
# For skew product maps, does ergodicity of the two-point motion imply weak mixing?

Source: https://mathoverflow.net/questions/288037 (posed by Julian Newman, ds.dynamical-systems)
Listed on the desk as https://lefttosolve.com/p/mo-288037

The source question. Let `(Ω, P)` be a Polish space with a Borel probability measure, and let
`θ : Ω → Ω` be a measurably invertible map that is mixing with respect to `P`. Let `X` be a
Polish space and `φ : Ω × X → X` a measurable map, with skew products
`Θ(ω, x) = (θ ω, φ(ω, x))` on `Ω × X` and `Θ₂(ω, x, y) = (θ ω, φ(ω, x), φ(ω, y))` on `Ω × X²`.
Let `μ` be a `Θ`-invariant probability measure on `Ω × X` with `μ(A) = ∫ μ_ω(A_ω) dP(ω)`
for all Borel `A`, and let `μ₂` be the probability measure on `Ω × X²` with
`μ₂(A) = ∫ (μ_ω ⊗ μ_ω)(A_ω) dP(ω)`. The question: if `μ₂` is ergodic for `Θ₂`, does it follow
that `μ ⊗ μ` is ergodic for `Θ × Θ`? The author suspects yes but could not prove it.

Which part is stated. The body of the question is a yes/no question about the implication
"`μ₂` ergodic for `Θ₂` ⇒ `μ ⊗ μ` ergodic for `Θ × Θ`". `main` states that implication in its
universal reading: for every choice of the data above, the implication holds. A proof answers
the question yes; a counterexample (one choice of data with `μ₂` ergodic and `μ ⊗ μ` not
ergodic) refutes it. The title's "weak mixing" is not stated separately: by the classical
characterization of weak mixing, `Θ × Θ` being ergodic for `μ ⊗ μ` is equivalent to weak
mixing of `Θ` for `μ`, and that equivalence is not formalized here. The source's follow-up
("if not, are there natural additional conditions, e.g. continuity of `φ(ω, ·)`?") is not
stated, because it only arises if the answer is no and names no definite condition.

Conventions.
- `Ω` and `X` are Polish, with the Borel σ-algebra (`BorelSpace`), and `Ω`'s measure `P` is a
  probability measure.
- "Measurably invertible" is `θ : Ω ≃ᵐ Ω`, a measurable bijection with measurable inverse.
- "Mixing with respect to `P`" includes that `P` is `θ`-invariant (the standard definition for
  measure-preserving maps), and `P (θⁿ⁻¹ A ∩ B) → P A * P B` for all Borel `A`, `B`.
- The disintegration `μ(A) = ∫ μ_ω(A_ω) dP(ω)` is encoded by a Markov kernel `κ : Kernel Ω X`
  (each `κ ω` a probability measure, the standard reading of "probability measures `μ_ω`") and
  the equation for all measurable `A ⊆ Ω × X`. `μ₂` is the measure with the analogous equation
  for measurable `A ⊆ Ω × (X × X)`, with `(κ ω).prod (κ ω)` playing the role of `μ_ω ⊗ μ_ω`.
  Both `μ` and `μ₂` are determined by these equations, since they hold for all measurable sets.
- `Ergodic f ν` is Mathlib's notion: `f` preserves `ν`, and every `f`-invariant measurable set
  is `ν`-null or `ν`-conull. The invariance of `μ₂` under `Θ₂`, which the source notes, is part
  of this hypothesis, and the invariance of `μ ⊗ μ` under `Θ × Θ` is part of the conclusion.
- `Θ` is written as `Ω × X → Ω × X`, `Θ₂` as `Ω × (X × X) → Ω × (X × X)`, and `Θ × Θ` as the
  product map on `(Ω × X) × (Ω × X)`.
-/

namespace OMA.S_mo_288037

open MeasureTheory ProbabilityTheory

/-- `θ` is mixing with respect to the probability measure `P`: `P` is `θ`-invariant, and
`P (θⁿ⁻¹(A) ∩ B) → P A * P B` as `n → ∞` for all measurable `A`, `B`. -/
def IsMixingWrt {Ω : Type} [MeasurableSpace Ω] (θ : Ω → Ω) (P : Measure Ω) : Prop :=
  MeasurePreserving θ P P ∧
    ∀ A B : Set Ω, MeasurableSet A → MeasurableSet B →
      Filter.Tendsto (fun n : ℕ => P ((θ^[n]) ⁻¹' A ∩ B)) Filter.atTop
        (nhds (P A * P B))

/-- If the two-point motion measure `μ₂` is ergodic for `Θ₂`, then `μ ⊗ μ` is ergodic for the
product map `Θ × Θ` on `(Ω × X) × (Ω × X)`. -/
theorem main :
    ∀ (Ω : Type) [TopologicalSpace Ω] [PolishSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (θ : Ω ≃ᵐ Ω),
      IsMixingWrt (⇑θ) P →
    ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
      (φ : Ω × X → X), Measurable φ →
    ∀ (κ : Kernel Ω X) [IsMarkovKernel κ]
      (μ : Measure (Ω × X)) [IsProbabilityMeasure μ],
      (∀ A : Set (Ω × X), MeasurableSet A → μ A = ∫⁻ ω, κ ω (Prod.mk ω ⁻¹' A) ∂P) →
      MeasurePreserving (fun p : Ω × X => (⇑θ p.1, φ p)) μ μ →
    ∀ (μ₂ : Measure (Ω × (X × X))),
      (∀ A : Set (Ω × (X × X)), MeasurableSet A →
        μ₂ A = ∫⁻ ω, ((κ ω).prod (κ ω)) (Prod.mk ω ⁻¹' A) ∂P) →
      Ergodic (fun q : Ω × (X × X) => (⇑θ q.1, (φ (q.1, q.2.1), φ (q.1, q.2.2)))) μ₂ →
      Ergodic (fun p : (Ω × X) × (Ω × X) => ((⇑θ p.1.1, φ p.1), (⇑θ p.2.1, φ p.2)))
        (μ.prod μ) := by
  sorry

end OMA.S_mo_288037
