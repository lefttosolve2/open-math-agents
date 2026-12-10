import Mathlib

/-!
# Non-admissible smooth representations: a counterexample to duality
Source: https://mathoverflow.net/questions/375377

In the theory of automorphic forms one works with admissible representations.  The asker wonders what breaks
for non-admissible ones and asks for clear counterexamples.

Definitions (for a topological group `G` and a complex representation `π` on `W`):
* a vector is smooth if its stabilizer contains an open subgroup;
* `π` is admissible if it is smooth and, for every compact open subgroup `K`, the space of `K`-fixed vectors is
  finite dimensional;
* the contragredient `π^∨` is the space of smooth vectors of the dual representation
  (`(g f)(w) = f(g⁻¹ w)`) on the algebraic dual of `W`;
* the canonical map `W → (π^∨)^*` is `w ↦ (f ↦ f w)`, and the double contragredient `π^∨∨` is the space of smooth
  vectors of `(π^∨)^*` (here: the functionals invariant under some open subgroup).

Claim: for EVERY compact topological group `G`, the trivial representation of `G` on the infinite dimensional
space `ℂ^(ℕ)` (infinitely many copies of the trivial character) is smooth but not admissible, and the canonical
map `π → π^∨∨` is not surjective: there is a smooth functional on `π^∨` which is not evaluation at a vector.
For admissible representations of reductive p-adic groups this map is an isomorphism, so the finiteness of
the `K`-fixed spaces (the multiplicities of the `K`-types) is exactly what duality needs.
-/

namespace OMA.S_mo_375377

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {W : Type} [AddCommGroup W] [Module ℂ W]

/-- The smooth vectors: those fixed by some open subgroup. -/
def smoothVectors (π : Representation ℂ G W) : Submodule ℂ W where
  carrier := {w | ∃ K : OpenSubgroup G, ∀ k ∈ K, π k w = w}
  add_mem' := by
    rintro a b ⟨K₁, h₁⟩ ⟨K₂, h₂⟩
    exact ⟨K₁ ⊓ K₂, fun k hk => by rw [map_add, h₁ k hk.1, h₂ k hk.2]⟩
  zero_mem' := ⟨⊤, fun k _ => map_zero _⟩
  smul_mem' := by
    rintro c a ⟨K, h⟩
    exact ⟨K, fun k hk => by rw [map_smul, h k hk]⟩

/-- The vectors fixed by every element of the subgroup `K`. -/
def fixedBy (K : Subgroup G) (π : Representation ℂ G W) : Submodule ℂ W :=
  ⨅ k : K, LinearMap.ker (π (k : G) - LinearMap.id)

/-- Admissible: smooth, and finite dimensional fixed spaces for all compact open subgroups. -/
def IsAdmissible (π : Representation ℂ G W) : Prop :=
  smoothVectors π = ⊤ ∧
    ∀ K : OpenSubgroup G, IsCompact (K : Set G) → Module.Finite ℂ (fixedBy K.toSubgroup π)

/-- The contragredient: smooth vectors of the dual representation on the algebraic dual. -/
def contragredient (π : Representation ℂ G W) : Submodule ℂ (Module.Dual ℂ W) :=
  smoothVectors (Representation.dual π)

/-- A functional on the contragredient is smooth (for the dual action) if some open subgroup fixes it. -/
def IsSmoothDual (π : Representation ℂ G W) (Φ : Module.Dual ℂ (contragredient π)) : Prop :=
  ∃ K : OpenSubgroup G, ∀ k ∈ K, ∀ f : contragredient π,
    ∀ h : Representation.dual π k f.1 ∈ contragredient π, Φ ⟨Representation.dual π k f.1, h⟩ = Φ f

/-- The canonical map `W → (π^∨)^*`, `w ↦ (f ↦ f w)`. -/
def evalContra (π : Representation ℂ G W) (w : W) : Module.Dual ℂ (contragredient π) :=
  (Module.Dual.eval ℂ W w).comp (contragredient π).subtype

theorem main : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G],
    smoothVectors (Representation.trivial ℂ G (ℕ →₀ ℂ)) = ⊤ ∧
    ¬ IsAdmissible (Representation.trivial ℂ G (ℕ →₀ ℂ)) ∧
    ∃ Φ : Module.Dual ℂ (contragredient (Representation.trivial ℂ G (ℕ →₀ ℂ))),
      IsSmoothDual (Representation.trivial ℂ G (ℕ →₀ ℂ)) Φ ∧
      ∀ v : ℕ →₀ ℂ, Φ ≠ evalContra (Representation.trivial ℂ G (ℕ →₀ ℂ)) v := by
  sorry

end OMA.S_mo_375377
