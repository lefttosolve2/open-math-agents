import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Topological dimension of a Lipschitz image of a Euclidean open set

MathOverflow question by Piotr Hajlasz. <https://mathoverflow.net/questions/391839>

We formalize the equivalence in the theorem the question asks about. Topological
dimension is Lebesgue covering dimension. For a metric space, the bound at most
`n` means that each finite open cover has a finite open refinement with at most
`n + 1` members through each point. Exact dimension `n` means this bound holds,
every smaller natural bound fails, and the space is nonempty. The empty space
has dimension minus one. The source of the Lipschitz surjection is the subtype
of points in an open subset of Euclidean `n`-space with its inherited metric.
`μH[n]` is Mathlib's Hausdorff measure on the Borel space of the target. Its
normalization suffices for the stated positivity criterion.
-/

open scoped MeasureTheory NNReal

namespace OMA.S_mo_391839

def CoveringDimLE (X : Type*) [TopologicalSpace X] (n : ℕ) : Prop := by
  classical
  exact ∀ cover : Finset (Set X),
    (∀ U ∈ cover, IsOpen U) → (∀ x : X, ∃ U ∈ cover, x ∈ U) →
    ∃ refinement : Finset (Set X),
      (∀ V ∈ refinement, IsOpen V) ∧
      (∀ x : X, ∃ V ∈ refinement, x ∈ V) ∧
      (∀ V ∈ refinement, ∃ U ∈ cover, V ⊆ U) ∧
      (∀ x : X, (refinement.filter fun V => x ∈ V).card ≤ n + 1)

theorem main :
    ∀ (n : ℕ) (X : Type*) [MetricSpace X]
      (Ω : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen Ω → ∀ f : Ω → X, Function.Surjective f →
      (∃ K : ℝ≥0, LipschitzWith K f) →
      letI : MeasurableSpace X := borel X
      letI : BorelSpace X := ⟨rfl⟩
      (Nonempty X ∧ CoveringDimLE X n ∧ ∀ m < n, ¬ CoveringDimLE X m) ↔
        0 < μH[(n : ℝ)] (Set.univ : Set X) := by
  sorry

end OMA.S_mo_391839
