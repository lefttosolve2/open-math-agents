import Mathlib

/-!
# Contractibility of regular CW sphere minus open star

Source: https://mathoverflow.net/questions/207976

Let `S` be any regular CW decomposition of a space homeomorphic to the `n`-sphere `S^n`, and let
`σ` be a cell of `S` of dimension `d ∈ {0, ..., n}`. Let `S'` be the subspace remaining after the
open star of `σ` is removed (removing the interior of `σ` together with the interiors of all cells
`τ` that contain the closure of `σ` in their boundary). The question asks whether `S'` is always
contractible.

Conventions:
* `stdSphere n` is the standard Euclidean `n`-sphere `Metric.sphere 0 1` in
  `EuclideanSpace ℝ (Fin (n + 1))`.
* A Hausdorff CW complex `[Topology.CWComplex S]` is regular (`IsRegularCW S`) if every
  characteristic map restricts to a topological embedding on `Metric.closedBall 0 1` (hence a
  homeomorphism onto its closed cell `Topology.CWComplex.closedCell k τ`).
* The open star `openStar S d σ` is `openCell d σ` together with the union of `openCell k τ` over
  all cells `τ` with `closedCell d σ ⊆ cellFrontier k τ`.
-/

namespace OMA.S_mo_207976

open Metric Set Topology

/-- The standard Euclidean `n`-sphere `S^n ⊆ ℝ^{n+1}`. -/
abbrev stdSphere (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  Metric.sphere 0 1

/-- A CW complex `S` is regular if each characteristic map restricts to a topological embedding on
the closed unit ball `Metric.closedBall 0 1`. -/
def IsRegularCW {X : Type*} [TopologicalSpace X] (S : Set X) [CWComplex S] : Prop :=
  ∀ (k : ℕ) (τ : RelCWComplex.cell S k),
    IsEmbedding (fun x : Metric.closedBall (0 : Fin k → ℝ) 1 => RelCWComplex.map (C := S) k τ x)

/-- The open star of a `d`-cell `σ` in a CW complex `S`: the open cell of `σ` together with all
open cells whose boundary contains the closed cell of `σ`. -/
def openStar {X : Type*} [TopologicalSpace X] (S : Set X) [CWComplex S]
    (d : ℕ) (σ : RelCWComplex.cell S d) : Set X :=
  CWComplex.openCell (C := S) d σ ∪
    ⋃ (k : ℕ) (τ : RelCWComplex.cell S k)
      (_ : CWComplex.closedCell (C := S) d σ ⊆ CWComplex.cellFrontier (C := S) k τ),
      CWComplex.openCell (C := S) k τ

/-- Removing the open star of any `d`-cell (`d ≤ n`) from any regular CW decomposition of a space
homeomorphic to the `n`-sphere yields a contractible space. -/
theorem main :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] (S : Set X) [CWComplex S],
      IsRegularCW S →
      ∀ (n : ℕ), Nonempty (S ≃ₜ stdSphere n) →
      ∀ (d : ℕ), d ≤ n → ∀ (σ : RelCWComplex.cell S d),
        ContractibleSpace ↑(S \ openStar S d σ) := by
  sorry

end OMA.S_mo_207976
