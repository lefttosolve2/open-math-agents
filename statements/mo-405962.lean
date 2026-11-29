import Mathlib

/-!
# Generating Hamilton cycles by deleting cycle-cover edges from a complete graph

Source: https://mathoverflow.net/questions/405962
Credit: @marcusbuffett

Question (MathOverflow 405962). Start from the complete graph `G` on `n` vertices, whose edges may
be read as pairs of antiparallel arcs. A vertex disjoint cycle cover without pairs of antiparallel
arcs is the arc set `{(i, δ⁻¹(i))}` of a derangement `δ` of the vertices that has no `2`-cycles.
Repeatedly
* calculate a vertex disjoint cycle cover `C` of `G` without pairs of antiparallel arcs, and
* delete from `G` an edge `e` of `C` such that `G \ e` still has such a cycle cover.
Is it guaranteed that one of the generated cycle covers is a Hamilton cycle?

`main` states that it is guaranteed: every run of the procedure, carried on until it cannot
continue, generates a Hamilton cycle at some step.

Conventions:
* The vertices are `Fin n` with `n ≥ 3`, and graphs are `SimpleGraph (Fin n)`; the starting graph
  is the complete graph `⊤`.
* `IsCover G δ`: `δ` is a derangement, `δ⁻¹(δ⁻¹(i)) ≠ i` for all `i` (no pair of antiparallel
  arcs), and every arc `(i, δ⁻¹(i))` is an edge of `G`. Its undirected edges are `s(i, δ⁻¹(i))`.
* The cover is a Hamilton cycle when `δ` is a single cycle through all vertices.
* A run of length `k` consists of graphs `G 0 = ⊤, …, G k`, covers `δ 0, …, δ k` of them and
  deleted edges `e 0, …, e (k - 1)`, where `e i` is an edge of `δ i`, `(G i) \ e i` has a cover,
  and `G (i + 1) = (G i) \ e i`. The run cannot continue when no cover of `G k` has an edge whose
  deletion leaves a graph with a cover.
-/

namespace OMA.S_mo_405962

open Equiv

/-- `δ` gives a vertex disjoint cycle cover of `G` without pairs of antiparallel arcs. -/
def IsCover {n : ℕ} (G : SimpleGraph (Fin n)) (δ : Perm (Fin n)) : Prop :=
  (∀ i, δ i ≠ i) ∧ (∀ i, δ.symm (δ.symm i) ≠ i) ∧ ∀ i, G.Adj i (δ.symm i)

/-- The undirected edges `s(i, δ⁻¹(i))` of the cycle cover given by `δ`. -/
def coverEdges {n : ℕ} (δ : Perm (Fin n)) : Set (Sym2 (Fin n)) :=
  Set.range fun i => s(i, δ.symm i)

/-- `G` has a vertex disjoint cycle cover without pairs of antiparallel arcs. -/
def HasCover {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ δ : Perm (Fin n), IsCover G δ

/-- The cycle cover given by `δ` is a Hamilton cycle. -/
def IsHamiltonian {n : ℕ} (δ : Perm (Fin n)) : Prop :=
  ∀ i j, δ.SameCycle i j

/-- `G, δ, e` is a run of the procedure of length `k` that cannot be continued. -/
def IsMaximalRun {n : ℕ} (k : ℕ) (G : ℕ → SimpleGraph (Fin n)) (δ : ℕ → Perm (Fin n))
    (e : ℕ → Sym2 (Fin n)) : Prop :=
  G 0 = ⊤ ∧ (∀ i ≤ k, IsCover (G i) (δ i)) ∧
    (∀ i < k, e i ∈ coverEdges (δ i) ∧ HasCover ((G i).deleteEdges {e i}) ∧
      G (i + 1) = (G i).deleteEdges {e i}) ∧
    ∀ δ' : Perm (Fin n), IsCover (G k) δ' →
      ∀ e' ∈ coverEdges δ', ¬ HasCover ((G k).deleteEdges {e'})

/-- The procedure always generates a Hamilton cycle. -/
theorem main : ∀ (n : ℕ), 3 ≤ n → ∀ (k : ℕ) (G : ℕ → SimpleGraph (Fin n))
    (δ : ℕ → Perm (Fin n)) (e : ℕ → Sym2 (Fin n)),
    IsMaximalRun k G δ e → ∃ i ≤ k, IsHamiltonian (δ i) := by
  sorry

end OMA.S_mo_405962
