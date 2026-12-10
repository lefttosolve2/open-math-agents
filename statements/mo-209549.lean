import Mathlib

/-!
# MO 209549: Uniform `ℓ^q`-norm equivalence for irreducible decompositions on `ℓ^p` spaces

Source: https://mathoverflow.net/questions/209549

Formalizes the concrete `ℓ^p` question from MathOverflow 209549 (Izhar Oppenheim, including
the author's edits): given a complex Banach space `X`, consider the property that for every
compact group `G` and every strongly continuous linear isometric representation `π` of `G` on `X`,
there exist a universal constant `K > 0` and a dense set `Y ⊆ X` of finite-type vectors such that
for every `v ∈ Y`, the finite-dimensional `G`-invariant subspace `W = span(π(G)·v)` admits a
direct-sum decomposition `W = V₁ ⊕ ⋯ ⊕ Vₙ` into irreducible `G`-subrepresentations, an exponent
`1 ≤ q ≤ ∞`, and constants `K₁, K₂ > 0` with `K₁ * K₂ ≤ K` (where `q, K₁, K₂` may depend on `v`)
such that for every `w ∈ W` with decomposition `w = ∑ i, wᵢ` (`wᵢ ∈ Vᵢ`),
  `(1 / K₁) * ‖(‖wᵢ‖)‖_q ≤ ‖w‖ ≤ K₂ * ‖(‖wᵢ‖)‖_q`.

The statement asks whether this property holds for `X = ℓ^p(ℕ, ℂ)` for some `1 ≤ p < ∞`, `p ≠ 2`.
-/

namespace OMA.S_mo_209549

open scoped ENNReal

/-- A strongly continuous linear isometric representation of a topological group `G` on a complex
Banach space `X`. -/
structure IsometricRep (G X : Type*) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup X] [NormedSpace ℂ X] where
  /-- Action of each group element as a linear isometry of `X`. -/
  act : G → (X →ₗᵢ[ℂ] X)
  /-- The identity element acts as the identity map. -/
  map_one : ∀ x : X, act 1 x = x
  /-- Multiplicativity of the group action. -/
  map_mul : ∀ g h : G, ∀ x : X, act (g * h) x = act g (act h x)
  /-- Continuity in the strong operator topology. -/
  continuous_orbit : ∀ x : X, Continuous (fun g : G => act g x)

/-- The linear span of the `G`-orbit of `v`. -/
def orbitSpan {G X : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (π : IsometricRep G X) (v : X) : Submodule ℂ X :=
  Submodule.span ℂ (Set.range (fun g : G => π.act g v))

/-- A vector `v` has finite type if `span(π(G)·v)` is finite-dimensional. -/
def IsFiniteType {G X : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (π : IsometricRep G X) (v : X) : Prop :=
  Module.Finite ℂ (orbitSpan π v)

/-- A `G`-invariant subspace of `X`. -/
def IsInvariant {G X : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (π : IsometricRep G X) (V : Submodule ℂ X) : Prop :=
  ∀ g : G, ∀ x ∈ V, π.act g x ∈ V

/-- An irreducible `G`-subrepresentation of `X`: nonzero, `G`-invariant, with no proper nonzero
`G`-invariant subspace. -/
def IsIrreducible {G X : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (π : IsometricRep G X) (V : Submodule ℂ X) : Prop :=
  IsInvariant π V ∧ V ≠ ⊥ ∧
    ∀ U : Submodule ℂ X, IsInvariant π U → U ≤ V → U = ⊥ ∨ U = V

/-- The finite-dimensional `ℓ^q`-norm (`1 ≤ q ≤ ∞`) of a real vector on `Fin n`. -/
noncomputable def lqNorm {n : ℕ} (q : ℝ≥0∞) (a : Fin n → ℝ) : ℝ :=
  if q = ⊤ then
    ((Finset.univ.sup (fun i : Fin n => Real.toNNReal |a i|) : NNReal) : ℝ)
  else
    (∑ i : Fin n, |a i| ^ q.toReal) ^ (1 / q.toReal)

/-- The uniform irreducible-decomposition `ℓ^q`-norm equivalence property from MO 209549. -/
def HasUniformIrredEquiv (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (π : IsometricRep G X),
    ∃ (K : ℝ) (Y : Set X),
      0 < K ∧ Dense Y ∧ (∀ v ∈ Y, IsFiniteType π v) ∧
      ∀ v ∈ Y,
        ∃ (n : ℕ) (V : Fin n → Submodule ℂ X) (q : ℝ≥0∞) (K₁ K₂ : ℝ),
          1 ≤ q ∧ 0 < K₁ ∧ 0 < K₂ ∧ K₁ * K₂ ≤ K ∧
          (∀ i, IsIrreducible π (V i)) ∧
          iSupIndep V ∧ (⨆ i, V i) = orbitSpan π v ∧
          ∀ (w : X) (f : Fin n → X),
            (∀ i, f i ∈ V i) → (∑ i, f i = w) →
              (1 / K₁) * lqNorm q (fun i => ‖f i‖) ≤ ‖w‖ ∧
              ‖w‖ ≤ K₂ * lqNorm q (fun i => ‖f i‖)

/-- Existence of a non-Hilbertian `ℓ^p(ℕ, ℂ)` space (`1 ≤ p < ∞`, `p ≠ 2`) satisfying the
uniform irreducible-decomposition `ℓ^q`-norm equivalence property of MO 209549. -/
theorem main :
    ∃ (p : ℝ) (_ : Fact (1 ≤ ENNReal.ofReal p)), 1 ≤ p ∧ p ≠ 2 ∧
      HasUniformIrredEquiv (lp (fun _ : ℕ => ℂ) (ENNReal.ofReal p)) := by
  sorry

end OMA.S_mo_209549
