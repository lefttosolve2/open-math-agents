import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.MetricSpace.Polish

/-!
# Borel complexity of special unions of Polish spaces

Source: https://mathoverflow.net/questions/380999

Let `X` be a compact metrizable space and `(A_q)_{q ∈ ℚ}` be a pairwise disjoint family of subsets
of `X` such that:
1. for every compact subset `K ⊆ ℚ`, `⋃_{q ∈ K} A_q` is a `G_δ`-subset of `X`;
2. for every discrete subspace `D ⊆ ℚ`, `⋃_{q ∈ D} A_q` is a difference of two `G_δ`-sets in `X`;
3. for every Polish subspace `P ⊆ ℚ`, `⋃_{q ∈ P} A_q` is an `F_{σδ}`-subset of `X`;
4. for every point `x ∈ X`, the set `Q_x = {q ∈ ℚ | x ∈ closure (A_q)}` has at most one
   accumulation point (strengthened to hold simultaneously in `ℚ`, `ℝ`, and the one-point
   compactification `OnePoint ℝ`, covering all standard readings of the index-space condition).

We formalize the exact resolution of both questions:
- **Optimal upper bound**: condition (1) implies `⋃_{q ∈ ℚ} A_q` is `G_{δσ}` (`Σ⁰₃`) in every
  topological space `X` (in fact without needing (2)–(4) or compactness/metrizability).
- **Negative answer & sharpness**: `⋃_{q ∈ ℚ} A_q` need **not** be `F_{σδ}` (`Π⁰₃`). There exists
  a compact metrizable space `X` and a pairwise disjoint family `(A_q)_{q ∈ ℚ}` of **nonempty**
  `G_δ` subsets satisfying (1)–(4) in their strongest form (with `Q_x` having zero accumulation
  points in `ℚ` and at most one accumulation point in `ℝ` and in `OnePoint ℝ`), such that
  `⋃_{q ∈ ℚ} A_q` is `G_{δσ}`, is **not** `F_{σδ}`, and is Wadge-complete for `G_{δσ}` over the
  Cantor space `ℕ → Bool` (every `G_{δσ}` subset of `ℕ → Bool` continuously reduces to it).
-/

namespace OMA.S_mo_380999

/-- A subset of a topological space is `G_δ` (`Π⁰₂`) if it is a countable intersection of open
sets. -/
def IsGδSet {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ U : ℕ → Set X, (∀ n, IsOpen (U n)) ∧ s = ⋂ n, U n

/-- A subset of a topological space is `F_σ` (`Σ⁰₂`) if it is a countable union of closed sets. -/
def IsFσSet {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ s = ⋃ n, F n

/-- A subset of a topological space is `G_{δσ}` (`Σ⁰₃`) if it is a countable union of `G_δ`
sets. -/
def IsGδσSet {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ G : ℕ → Set X, (∀ n, IsGδSet (G n)) ∧ s = ⋃ n, G n

/-- A subset of a topological space is `F_{σδ}` (`Π⁰₃`) if it is a countable intersection of `F_σ`
sets. -/
def IsFσδSet {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ H : ℕ → Set X, (∀ n, IsFσSet (H n)) ∧ s = ⋂ n, H n

/-- A subset is a difference of two `G_δ` sets (`D₂(Π⁰₂)`). -/
def IsDiffTwoGδ {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ G₁ G₂ : Set X, IsGδSet G₁ ∧ IsGδSet G₂ ∧ s = G₁ \ G₂

/-- A subset `s` of a topological space `Y` has at most one accumulation point in `Y`, where `y` is
an accumulation point of `s` iff every neighborhood of `y` meets `s \ {y}` (`AccPt y (𝓟 s)`). -/
def HasAtMostOneAccPt {Y : Type*} [TopologicalSpace Y] (s : Set Y) : Prop :=
  Set.Subsingleton {y : Y | AccPt y (Filter.principal s)}

/-- The full list of hypotheses on a family `(A_q)_{q ∈ ℚ}` of subsets of `X` from MO 380999,
with the accumulation-point condition required simultaneously in `ℚ`, `ℝ`, and `OnePoint ℝ`. -/
def SatisfiesAllHypotheses {X : Type*} [TopologicalSpace X] (A : ℚ → Set X) : Prop :=
  Pairwise (fun p q => Disjoint (A p) (A q)) ∧
  (∀ K : Set ℚ, IsCompact K → IsGδSet (⋃ q ∈ K, A q)) ∧
  (∀ D : Set ℚ, DiscreteTopology D → IsDiffTwoGδ (⋃ q ∈ D, A q)) ∧
  (∀ P : Set ℚ, PolishSpace P → IsFσδSet (⋃ q ∈ P, A q)) ∧
  (∀ x : X, HasAtMostOneAccPt {q : ℚ | x ∈ closure (A q)}) ∧
  (∀ x : X, HasAtMostOneAccPt (((↑) : ℚ → ℝ) '' {q : ℚ | x ∈ closure (A q)})) ∧
  (∀ x : X, HasAtMostOneAccPt
    (((↑) : ℝ → OnePoint ℝ) '' (((↑) : ℚ → ℝ) '' {q : ℚ | x ∈ closure (A q)})))

/-- Exact resolution of MO 380999:
1. `G_{δσ}` is always an upper bound (already from the compact-union `G_δ` hypothesis alone).
2. `⋃_{q ∈ ℚ} A_q` need not be `F_{σδ}` (and `G_{δσ}` is Wadge-sharp): there exists a compact
   metrizable space `X` and a pairwise disjoint family `(A_q)_{q ∈ ℚ}` of nonempty sets satisfying
   all four hypotheses (with zero accumulation points of `{q | x ∈ closure (A_q)}` in `ℚ` and at
   most one in `ℝ` and in `OnePoint ℝ`) whose union is `G_{δσ}`, not `F_{σδ}`, and `G_{δσ}`-hard
   for continuous reductions from the Cantor space `ℕ → Bool`. -/
theorem main :
    (∀ {X : Type*} [TopologicalSpace X] (A : ℚ → Set X),
      (∀ K : Set ℚ, IsCompact K → IsGδSet (⋃ q ∈ K, A q)) →
        IsGδσSet (⋃ q : ℚ, A q)) ∧
    (∃ (X : Type) (_ : TopologicalSpace X),
      CompactSpace X ∧ TopologicalSpace.MetrizableSpace X ∧
      ∃ A : ℚ → Set X,
        (∀ q : ℚ, (A q).Nonempty) ∧
        SatisfiesAllHypotheses A ∧
        (∀ x : X, ∀ q : ℚ, ¬ AccPt q (Filter.principal {r : ℚ | x ∈ closure (A r)})) ∧
        IsGδσSet (⋃ q : ℚ, A q) ∧
        ¬ IsFσδSet (⋃ q : ℚ, A q) ∧
        (∀ E : Set (ℕ → Bool), IsGδσSet E →
          ∃ f : (ℕ → Bool) → X, Continuous f ∧ f ⁻¹' (⋃ q : ℚ, A q) = E)) := by
  sorry

end OMA.S_mo_380999
