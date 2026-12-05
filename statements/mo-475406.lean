import Mathlib

/-!
# Does there exist a 5-connected planar graph that is perfect?

Source: https://mathoverflow.net/questions/475406

The question asks whether some 5-connected planar graph is perfect. The asker proved that no
5-connected *maximal* planar graph is perfect. `main` states the negative answer in general.

Conventions.
* Graphs are finite simple graphs on `Fin n`.
* A graph is perfect if every induced subgraph has chromatic number equal to its clique number.
* A graph is 5-connected if it has more than 5 vertices and it stays connected after deleting
  any set of fewer than 5 vertices.
* Planarity is stated combinatorially by a rotation system of genus 0. A rotation system assigns
  to each vertex a cyclic order of the darts leaving it, given by a permutation `σ` of the darts
  that fixes the tail of every dart and moves every dart at a vertex to every other dart at that
  vertex. Its faces are the orbits of `φ = σ ∘ reverse`. For a connected graph, Euler's formula
  `V - E + F = 2` holds exactly when the embedding is in the sphere (Mohar–Thomassen,
  *Graphs on Surfaces*, Theorem 3.3.1 and Section 3.2), so a connected graph is planar iff it
  has a rotation system with `V - E + F = 2`. All graphs in `main` are connected.
-/

namespace OMA.S_mo_475406

open SimpleGraph

variable {n : ℕ}

/-- A rotation system: a permutation of the darts that fixes tails and acts transitively on the
darts leaving each vertex (so it is one cyclic order per vertex). -/
def IsRotation (G : SimpleGraph (Fin n)) (σ : Equiv.Perm G.Dart) : Prop :=
  (∀ d, (σ d).fst = d.fst) ∧ ∀ d d' : G.Dart, d.fst = d'.fst → ∃ k : ℕ, (σ ^ k) d = d'

/-- The face permutation of a rotation system: reverse the dart, then rotate. -/
def facePerm (G : SimpleGraph (Fin n)) (σ : Equiv.Perm G.Dart) : Equiv.Perm G.Dart :=
  (Equiv.mk Dart.symm Dart.symm Dart.symm_symm Dart.symm_symm).trans σ

/-- The number of faces: the number of orbits of the face permutation. -/
noncomputable def numFaces (G : SimpleGraph (Fin n)) (σ : Equiv.Perm G.Dart) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (facePerm G σ)))

/-- Combinatorial planarity (for connected graphs): a rotation system of genus 0. -/
def IsPlanar (G : SimpleGraph (Fin n)) : Prop :=
  ∃ σ : Equiv.Perm G.Dart, IsRotation G σ ∧
    (n : ℤ) - (G.edgeSet.ncard : ℤ) + (numFaces G σ : ℤ) = 2

/-- `G` is 5-connected: more than 5 vertices, and connected after deleting fewer than 5. -/
def IsFiveConnected (G : SimpleGraph (Fin n)) : Prop :=
  5 < n ∧ ∀ S : Set (Fin n), S.ncard < 5 → (G.induce Sᶜ).Connected

/-- `G` is perfect: every induced subgraph has chromatic number equal to its clique number. -/
def IsPerfect (G : SimpleGraph (Fin n)) : Prop :=
  ∀ s : Set (Fin n), (G.induce s).chromaticNumber = ((G.induce s).cliqueNum : ℕ∞)

/-- No 5-connected planar graph is perfect. -/
theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    IsPlanar G → IsFiveConnected G → ¬ IsPerfect G := by
  sorry

end OMA.S_mo_475406
