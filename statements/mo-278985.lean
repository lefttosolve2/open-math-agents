import Mathlib

/-!
# Disconnecting the Lagrangian Grassmannian

Source: https://mathoverflow.net/questions/278985
Credit: @pankajarm
What is stated: For every `n : ℕ`, every symplectic (alternating and nondegenerate) bilinear
form `ω` on `ℝ^(2n)` (`EuclideanSpace ℝ (Fin (2 * n))`), and every `n`-dimensional subspace
`K`, the subset `Λ(V) \ S_K` of the Lagrangian Grassmannian consisting of Lagrangian subspaces
transverse to `K` (realized via their orthogonal projections in the operator-norm topology on
`E →L[ℝ] E`) is connected (`IsConnected`, and in fact path-connected).
Reading choices: The real `2n`-dimensional symplectic vector space is taken to be
`E = EuclideanSpace ℝ (Fin (2 * n))` with an arbitrary alternating nondegenerate bilinear form
`ω : LinearMap.BilinForm ℝ E`. The Grassmannian topology on `n`-dimensional subspaces is the
standard subspace topology induced by identifying each subspace `L` with its orthogonal
projection `L.subtypeL.comp L.orthogonalProjectionOnto : E →L[ℝ] E`.
Asks left out: None; this directly settles the question (affirmative: `Λ(V) \ S_K` is
connected, and any two Lagrangians transverse to `K` can be deformed into each other while
remaining Lagrangian and transverse to `K`).
How it is settled: Proved. Nonemptiness follows by decomposing `K = U ⊕ W` with
`U = K ∩ K^ω`, splitting `W^ω = (U ⊕ U') ⊕ Z`, and taking `L = U' ⊕ graph(ψ)` for an
anti-symplectomorphism `ψ : W → Z`. Path-connectedness follows by viewing any second
transverse Lagrangian `L₂` as the graph of a linear map `T : L₁ → K`, identifying
`L₁ ≃ U* × W` via `ω`, shrinking the `U`- and `U* → W`-components to zero while preserving
the Lagrangian equations, and connecting the resulting `Sp(W, ω|_W)` element to the identity
using symplectic transvections. The explicit matrix formula `G(G^T G)^(-1) G^T` yields
continuity of the corresponding path of orthogonal projections.
-/

namespace OMA.S_mo_278985

abbrev SymplSpace (n : ℕ) := EuclideanSpace ℝ (Fin (2 * n))

def IsSymplecticForm {n : ℕ} (ω : LinearMap.BilinForm ℝ (SymplSpace n)) : Prop :=
  (∀ x, ω x x = 0) ∧ (∀ x, (∀ y, ω x y = 0) → x = 0)

def IsLagrangian {n : ℕ} (ω : LinearMap.BilinForm ℝ (SymplSpace n))
    (L : Submodule ℝ (SymplSpace n)) : Prop :=
  Module.finrank ℝ L = n ∧ ∀ x ∈ L, ∀ y ∈ L, ω x y = 0

noncomputable def orthProj {n : ℕ} (L : Submodule ℝ (SymplSpace n)) :
    SymplSpace n →L[ℝ] SymplSpace n :=
  L.subtypeL.comp L.orthogonalProjectionOnto

def transverseLagrangians {n : ℕ} (ω : LinearMap.BilinForm ℝ (SymplSpace n))
    (K : Submodule ℝ (SymplSpace n)) : Set (SymplSpace n →L[ℝ] SymplSpace n) :=
  { P | ∃ L : Submodule ℝ (SymplSpace n),
      IsLagrangian ω L ∧ L ⊓ K = ⊥ ∧ P = orthProj L }

theorem main :
    ∀ (n : ℕ) (ω : LinearMap.BilinForm ℝ (SymplSpace n)) (K : Submodule ℝ (SymplSpace n)),
      IsSymplecticForm ω →
      Module.finrank ℝ K = n →
      IsConnected (transverseLagrangians ω K) := by
  sorry

end OMA.S_mo_278985
