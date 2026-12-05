import Mathlib

/-!
# Countable-coordinate and stopped-path factorization

Source: https://mathoverflow.net/questions/492656, citing Exercise 1.5.6
of Stroock and Varadhan, Multidimensional Diffusion Processes. The source
asks specifically for a proof of the second part shown in the photograph.
The first and second assertions of the exercise are both stated below.

The proof gives the time-independent assertion. An individual measurable
set in a join of sigma fields uses only countably many of them. Apply this
to the preimages of a countable generator of the target, enumerate the
coordinates, and apply the measurable Doob-Dynkin factorization theorem.

The second assertion fails under the displayed hypotheses. Choose a
non-Borel subset A of the unit interval. The observation reveals q from
time zero and additionally reveals membership in A at time 2. Its paths
are right-continuous. Set theta(s,q) equal to one on the diagonal over A
and zero elsewhere. It is jointly measurable using the full observation
field. Each fixed-time section has empty or singleton support and is
adapted. At horizon 1 a Borel factorization using stopped observations
would give a Borel indicator of A on substituting s=q. The same diagonal
test disproves progressive measurability directly.

For related background, Ondreját and Seidler, Example 0.3,
https://doi.org/10.1214/ECP.v18-2548, give a different diagonal example
for a general filtration. The observation filtration here is generated
by an explicit right-continuous Polish-valued path as in the exercise.
-/

noncomputable section
open Set Filter MeasurableSpace MeasureTheory Cardinal
open scoped Topology NNReal Cardinal
namespace OMA.S_mo_492656

def allInfo {E X : Type*} [m : MeasurableSpace X] (η : ℝ≥0 → E → X) : MeasurableSpace E :=
  ⨆ s, m.comap (η s)
def info {E X : Type*} [m : MeasurableSpace X] (η : ℝ≥0 → E → X) (t : ℝ≥0) : MeasurableSpace E :=
  ⨆ s : Iic t, m.comap (η s)


def StoppedRepresentation {E X M : Type*} [MeasurableSpace X] [MeasurableSpace M]
    (η : ℝ≥0 → E → X) (θ : ℝ≥0 × E → M) : Prop :=
  ∃ (seq : ℕ → ℝ≥0) (F : ℝ≥0 × (ℕ → X) → M), Measurable F ∧
    ∀ (s t : ℝ≥0), s ≤ t → ∀ q,
      θ (min s t,q) = F (min s t,fun n => η (min (seq n) t) q)


theorem main :
    (∀ (E X M : Type) [Nonempty E] [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
       [TopologicalSpace M] [PolishSpace M] [MeasurableSpace M] [BorelSpace M]
       (η : ℝ≥0 → E → X) (f : E → M), Measurable[allInfo η] f →
       ∃ (t : ℕ → ℝ≥0) (F : (ℕ → X) → M), Measurable F ∧ ∀ q, f q = F (fun i => η (t i) q)) ∧
    (∀ (E X M : Type) [Nonempty E] [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
       [TopologicalSpace M] [PolishSpace M] [MeasurableSpace M] [BorelSpace M]
       (η : ℝ≥0 → E → X) (θ : ℝ≥0 × E → M),
       (∀ q t, ContinuousWithinAt (fun s => η s q) (Ici t) t) →
       Measurable[(inferInstance : MeasurableSpace ℝ≥0).prod (allInfo η)] θ →
       (∀ t, Measurable[info η t] (fun q => θ (t,q))) →
       StoppedRepresentation η θ ∧ ∀ t : ℝ≥0,
         Measurable[(inferInstance : MeasurableSpace (Iic t)).prod (info η t)]
           (fun z : Iic t × E => θ (z.1.1,z.2))) := by
  sorry

end OMA.S_mo_492656
