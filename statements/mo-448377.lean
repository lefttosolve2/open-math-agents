import Mathlib

/-!
# Detecting topology change of tubular neighbourhoods via smoothness of volume function

Source: https://mathoverflow.net/questions/448377 (Ariana, 2023-06-07; CC BY-SA).

Let $M$ be an embedded closed manifold in $\mathbb{R}^n$, and define the open $r$-neighbourhood
$M_r = \{x \in \mathbb{R}^n : d(x, M) < r\}$. Define $r \in \mathcal{S}_M$ if and only if for every
$\delta > 0$ there exists $0 < \varepsilon < \delta$ such that the inclusion
$M_r \hookrightarrow M_{r + \varepsilon}$ is not a homotopy equivalence. Define
$V(r) = \operatorname{Vol}(M_r)$.

We formalize Conjecture 1: for every embedded closed smooth manifold $M$ in $\mathbb{R}^n$, $V$ is
not smooth at $r$ for any $r \in \mathcal{S}_M$ (with $r > 0$).

Conventions: Ambient space $\mathbb{R}^n$ is `EuclideanSpace ℝ (Fin n)` with its standard smooth
structure `𝓡 n`, Euclidean metric, and Lebesgue measure `MeasureTheory.volume` valued in `ℝ` via
`Measure.real`. An embedded closed manifold of dimension `d` in $\mathbb{R}^n$ is the range of a
`Manifold.IsSmoothEmbedding` of regularity `∞` from a nonempty compact Hausdorff second-countable
smooth manifold without boundary modeled on `𝓡 d` (following standard differential-topology usage,
a closed manifold is compact and boundaryless and need not be connected). The open tubular
neighbourhood $M_r$ is `{x | Metric.infDist x M < r}`, and `IsHomotopyEquivalence` asks for a
continuous two-sided homotopy inverse with respect to `ContinuousMap.Homotopic`. Smoothness of $V$
at $r$ is `ContDiffAt ℝ ∞ (tubeVolume M) r`, restricted to positive radii $r > 0$ (matching the
question's remark that $\mathcal{S}_M$ is bounded below for smooth $M$).

Not stated here: Conjecture 1.1 (the analytic equivalence) and Conjecture 2 (finiteness of
$\mathcal{S}_M$ for real-analytic $M$).
-/

namespace OMA.S_mo_448377

open MeasureTheory
open scoped ContDiff Manifold Topology

/-- The standard real Euclidean space of dimension `n`. -/
abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A subset `M` of `ℝ^n` is an embedded closed smooth `d`-manifold if it is the range of a `C^∞`
embedding from a nonempty compact Hausdorff second-countable boundaryless smooth `d`-manifold. -/
def IsEmbeddedClosedManifold {n : ℕ} (d : ℕ) (M : Set (Euclidean n)) : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : SecondCountableTopology X)
    (_ : CompactSpace X) (_ : Nonempty X) (_ : ChartedSpace (Euclidean d) X)
    (_ : IsManifold (𝓡 d) ∞ X) (f : X → Euclidean n),
    Manifold.IsSmoothEmbedding (𝓡 d) (𝓡 n) ∞ f ∧ Set.range f = M

/-- The open `r`-neighbourhood `M_r = {x ∈ ℝ^n : d(x, M) < r}` of `M`. -/
def tubeNeighborhood {n : ℕ} (M : Set (Euclidean n)) (r : ℝ) : Set (Euclidean n) :=
  {x | Metric.infDist x M < r}

/-- A continuous map is a homotopy equivalence if it admits a two-sided homotopy inverse. -/
def IsHomotopyEquivalence {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (i : C(A, B)) : Prop :=
  ∃ g : C(B, A), (g.comp i).Homotopic (ContinuousMap.id A) ∧
    (i.comp g).Homotopic (ContinuousMap.id B)

/-- The set `S_M` of radii `r` for which the inclusion `M_r ↪ M_{r + ε}` fails to be a homotopy
equivalence for arbitrarily small `ε > 0`. -/
def topologyChangeSet {n : ℕ} (M : Set (Euclidean n)) : Set ℝ :=
  {r | ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧
    ∃ hsub : tubeNeighborhood M r ⊆ tubeNeighborhood M (r + ε),
      ¬ IsHomotopyEquivalence ⟨Set.inclusion hsub, continuous_inclusion hsub⟩}

/-- The volume function `V(r) = Vol(M_r)` given by `n`-dimensional Lebesgue measure. -/
noncomputable def tubeVolume {n : ℕ} (M : Set (Euclidean n)) (r : ℝ) : ℝ :=
  volume.real (tubeNeighborhood M r)

theorem main :
    ∀ (n d : ℕ) (M : Set (Euclidean n)),
      IsEmbeddedClosedManifold d M →
        ∀ r : ℝ, 0 < r → r ∈ topologyChangeSet M →
          ¬ ContDiffAt ℝ ∞ (tubeVolume M) r := by
  sorry

end OMA.S_mo_448377
