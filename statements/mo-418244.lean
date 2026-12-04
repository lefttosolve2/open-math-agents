import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# A plane ray which limits onto itself

Source: https://mathoverflow.net/questions/418244
Credit: @gawydion

A plane ray is the image `X = f([0, ∞))` of a continuous injective map `f : [0, ∞) → ℝ²`.
It limits onto itself if for every `x ∈ X` there exists a sequence `(aₙ)` in `[0, ∞)` with
`aₙ → ∞` and `f(aₙ) → x`. A connected space is indecomposable if it cannot be written as the
union of two proper closed connected subsets. The question asks whether every plane ray that
limits onto itself is indecomposable.
-/

namespace OMA.S_mo_418244

/-- A plane ray `f : [0, ∞) → ℝ²` limits onto itself if every point of its image is the limit
of `f(aₙ)` for some sequence `aₙ → ∞`. -/
def LimitsOntoItself (f : Set.Ici (0 : ℝ) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ x ∈ Set.range f,
    ∃ a : ℕ → Set.Ici (0 : ℝ),
      Filter.Tendsto (fun n => (a n : ℝ)) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n => f (a n)) Filter.atTop (nhds x)

/-- A topological space is indecomposable if it cannot be expressed as the union of two proper
closed connected subsets. -/
def IsIndecomposable (X : Type) [TopologicalSpace X] : Prop :=
  ¬ ∃ A B : Set X,
      IsClosed A ∧ IsClosed B ∧
      IsConnected A ∧ IsConnected B ∧
      A ≠ Set.univ ∧ B ≠ Set.univ ∧
      A ∪ B = Set.univ

theorem main :
    ∀ f : Set.Ici (0 : ℝ) → EuclideanSpace ℝ (Fin 2),
      Continuous f →
      Function.Injective f →
      LimitsOntoItself f →
      IsIndecomposable (Set.range f) := by
  sorry

end OMA.S_mo_418244
