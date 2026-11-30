import Mathlib

/-!
# The universality problem for C-free graphs

Source: https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Model_theory_and_formal_languages
Credit: @synrize

The source states the problem, in the section on model theory and formal languages, as:

  The universality problem for C-free graphs: for which finite sets C of graphs does the class of
  C-free countable graphs have a universal member under strong embeddings?

The question is a classification question: it asks for the sets `C` for which a certain countable
graph exists, and the source proposes no criterion, conjectured list or order type that could be
turned into an equivalence `HasUniversal C ↔ ...`. The formulation that does not change the
question is the algorithmic one, which is exactly how the problem is posed in the literature it
comes from: Cherlin and Shelah, *Universal graphs with forbidden subgraphs*, ask

  Problem 1. For a given finite set C of finite connected graphs, is there a universal countable
  C-free graph?

and add that "the point worth noticing ... is that this is a simple yes/no question about a finite
set of data", and that "ultimately the question is whether this is an algorithmically decidable
problem as one varies the set of constraints". A decision procedure for the answer would settle
the source's question for every `C`, so the statement below asserts precisely that the answer is
computable. (Cherlin and Shelah state the problem for finite *connected* constraints; the source
dropped that restriction, and the statement below follows the source and allows any finite simple
graphs.)

Reading used here.
* Graphs are undirected, loopless and simple, and finite; `GraphCode` codes a finite graph by its
  number of vertices `n` and a finite list of edges, each edge being a pair of vertex indices. An
  edge with an index `>= n` and a repeated entry are ignored, so every graph code decodes to a
  graph on `Fin n`. A finite family `C` is a finite list of graph codes; the `C`-free condition
  depends only on the set of graphs listed, so repeated codes are harmless.
* A graph `G` contains a copy of a graph `c` when some injective map from the vertices of `c` to
  the vertices of `G` sends every edge of `c` to an edge of `G`. Non-edges of `c` impose no
  condition: the forbidden substructures are subgraphs, not induced subgraphs (this is the
  graph-theoretic convention; with induced forbidden substructures the problem is known to be
  undecidable, see Cherlin's survey).
* `G` is `C`-free when it contains no copy of any member of `C`.
* A strong embedding of `G` into `U` is an injective map which preserves and reflects adjacency,
  i.e. an isomorphism of `G` onto an induced subgraph of `U`. A universal member for the class of
  `C`-free countable graphs is a countable `C`-free graph `U` such that every countable `C`-free
  graph has a strong embedding into `U`; Cherlin and Shelah call such a graph strongly universal
  ("strongly universal if every such graph is isomorphic to an induced subgraph of G").
* Countable means at most countable: the vertex types `V` and `W` range over countable types. Up
  to isomorphism every countable graph is a graph on a subset of `ℕ`, so quantifying over
  countable types is the same as quantifying over the countable graphs.
* `HasUniversal C` says that the class of `C`-free countable graphs has a universal member under
  strong embeddings, and `main` says that the set of codes `C` with this property is decidable by
  an algorithm, i.e. that the universality problem is a computable decision problem.
-/

namespace OMA.S_wp_journal_of_combinatorial_theory

/-- A code for a finite simple graph: the number of vertices and a finite list of edges, each edge
being a pair of vertex indices. -/
abbrev GraphCode : Type := ℕ × List (ℕ × ℕ)

/-- The simple graph on `Fin n` whose edges are the unordered pairs occurring in the edge list
`e`. An entry with an index `>= n` and an entry `(i, i)` with equal indices are ignored. -/
def decodeGraph (n : ℕ) (e : List (ℕ × ℕ)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j : Fin n => (i.val, j.val) ∈ e

/-- `G` contains a copy of the graph coded by `c`: there is an injective map from the vertices of
the coded graph into `G` which carries every edge of the coded graph to an edge of `G`. Non-edges
of the coded graph impose no condition, since the forbidden substructures are subgraphs and not
induced subgraphs. -/
def ContainsCopy {V : Type} (G : SimpleGraph V) (c : GraphCode) : Prop :=
  ∃ f : Fin c.1 → V, Function.Injective f ∧
    ∀ i j : Fin c.1, (decodeGraph c.1 c.2).Adj i j → G.Adj (f i) (f j)

/-- A graph is `C`-free when it contains no copy of any graph in the finite family `C`. -/
def IsCFree {V : Type} (G : SimpleGraph V) (C : List GraphCode) : Prop :=
  ∀ c ∈ C, ¬ ContainsCopy G c

/-- The class of `C`-free countable graphs has a universal member under strong embeddings: there
is a countable `C`-free graph `U` such that every countable `C`-free graph `G` admits an injective
map into `U` which preserves and reflects adjacency, that is, a strong embedding of `G` into `U`
as an induced subgraph. -/
def HasUniversal (C : List GraphCode) : Prop :=
  ∃ (V : Type) (_ : Countable V) (U : SimpleGraph V),
    IsCFree U C ∧
      ∀ (W : Type) (_ : Countable W) (G : SimpleGraph W),
        IsCFree G C →
          ∃ f : W → V, Function.Injective f ∧
            ∀ x y : W, (G.Adj x y ↔ U.Adj (f x) (f y))

/-- The universality problem for `C`-free graphs is a computable decision problem: there is an
algorithm which, given a finite family `C` of finite graphs, decides whether the class of `C`-free
countable graphs has a universal member under strong embeddings. -/
theorem main : ComputablePred HasUniversal := by
  sorry

end OMA.S_wp_journal_of_combinatorial_theory
