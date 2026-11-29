import Mathlib

/-!
# On the number of connected functional digraphs recoverable from the preimage set size structure

Source: https://mathoverflow.net/questions/355698 (bmf, 25 March 2020)
Credit: @sobrien032

Question. “I Suspect: 1. In each class $[f]={g:\Sigma g=\Sigma f}$ there is only one
single-component functional digraph. 2. There are no two functions with the same size cycle”

`main` states both numbered suspicions affirmatively.

Conventions:
* The finite domain is enumerated as `Fin n`. We take `n > 0`, the setting of the
  question about a single component. The functions are all endofunctions of that domain.
* In `sigma f`, row `x` is tied to its vertex label and column `j : Fin n` counts the
  preimages of `x` under the iterate of depth `j + 1`. The matrix uses every depth
  from 1 through `n`. Equality of these matrices defines the class of `f`.
* A single-component functional digraph is weakly connected. `underlyingGraph`
  symmetrizes the arcs `x → f x` and omits loops for the connectivity check.
  “Only one” means existence and uniqueness up to directed graph isomorphism.
  `DigraphIsomorphic` uses a vertex bijection that commutes with the successor maps.
* We read the second suspicion within a matrix class and for its connected members,
  which each have one directed cycle. A cycle length is the positive minimum period
  of a vertex on that cycle. The second suspicion rules out distinct functions with
  that same length.
* The request for references or suggestions and the informal discussion of changing
  cycle size in the example are background to the two numbered assertions.
-/

namespace OMA.S_mo_355698

/-- Exact-depth preimage counts, with rows indexed by the original vertex labels. -/
def sigma {n : ℕ} (f : Fin n → Fin n) : Matrix (Fin n) (Fin n) ℕ :=
  fun x j => (Finset.univ.filter fun y => f^[j.val + 1] y = x).card

/-- The undirected simple graph used to test weak connectivity of the functional digraph. -/
def underlyingGraph {n : ℕ} (f : Fin n → Fin n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun x y => f x = y

/-- Isomorphism of functional digraphs, preserving every directed arc. -/
def DigraphIsomorphic {n : ℕ} (f g : Fin n → Fin n) : Prop :=
  ∃ e : Fin n ≃ Fin n, Function.Semiconj e f g

/-- A positive cycle length realized in a functional digraph. -/
def HasCycleLength {n : ℕ} (f : Fin n → Fin n) (m : ℕ) : Prop :=
  0 < m ∧ ∃ x, Function.minimalPeriod f x = m

/-- Both conjectures on the connected members of the preimage-count matrix classes. -/
theorem main : ∀ n : ℕ, 0 < n →
    (∀ f : Fin n → Fin n, ∃ g : Fin n → Fin n,
      sigma g = sigma f ∧ (underlyingGraph g).Connected ∧
      ∀ h : Fin n → Fin n, sigma h = sigma f → (underlyingGraph h).Connected →
        DigraphIsomorphic g h) ∧
    (∀ f g : Fin n → Fin n, sigma f = sigma g →
      (underlyingGraph f).Connected → (underlyingGraph g).Connected →
      ∀ m : ℕ, HasCycleLength f m → HasCycleLength g m → f = g) := by
  sorry

end OMA.S_mo_355698
