import Mathlib

/-!
# What is the current status of the snark theorem?

Source: https://math.stackexchange.com/questions/3692582/what-is-the-current-status-of-the-snark-theorem
Credit: @SirMacke

The question asks whether the snark theorem, quoted from Wikipedia as
"W. T. Tutte conjectured that every snark has the Petersen graph as a minor", is really proved
(a proof was announced in 1999 by Robertson, Sanders, Seymour and Thomas and is largely
unpublished). The mathematical content is that statement, which is what is formalized here.

Conventions.
* Snark, as defined in the Wikipedia article the question quotes: a simple, connected, bridgeless
  cubic graph with chromatic index 4. Graphs are finite. Cubic: every vertex has exactly three
  neighbours. By Vizing's theorem a cubic graph has chromatic index 3 or 4, so chromatic index 4
  is stated as: the edges have no proper colouring with 3 colours, that is, the line graph
  (Mathlib's `SimpleGraph.lineGraph`: edges, adjacent when distinct with a common endpoint) is
  not 3-colourable. Wikipedia notes that some authors add girth or cyclic connectivity
  conditions; those only shrink the class, so this reading gives the strongest statement and it
  is the one of the Robertson-Sanders-Seymour-Thomas theorem (every bridgeless cubic graph
  with no Petersen minor is 3-edge-colourable).
* The Petersen graph is the Kneser graph `K(5,2)`: vertices are the 2-element subsets of a
  5-element set, adjacent when disjoint.
* Minor: `H` is a minor of `G` if `H` is obtained from a subgraph of `G` by contracting edges.
  For simple `H` this is the standard branch set condition: pairwise disjoint nonempty vertex
  sets `B p` of `G`, one per vertex `p` of `H`, each inducing a connected subgraph of `G`, with
  an edge of `G` between `B p` and `B q` whenever `p` and `q` are adjacent in `H`.
-/

namespace OMA.S_mse_3692582

/-- The Petersen graph, as the Kneser graph `K(5,2)`. -/
def petersen : SimpleGraph {s : Finset (Fin 5) // s.card = 2} :=
  SimpleGraph.fromRel fun s t => Disjoint s.1 t.1

/-- `G` has a minor isomorphic to `H`, given by branch sets. -/
def HasMinor {V P : Type} (G : SimpleGraph V) (H : SimpleGraph P) : Prop :=
  ∃ B : P → Set V, (∀ p, (B p).Nonempty) ∧ (∀ p q, p ≠ q → Disjoint (B p) (B q)) ∧
    (∀ p, (G.induce (B p)).Connected) ∧
    ∀ p q, H.Adj p q → ∃ a ∈ B p, ∃ b ∈ B q, G.Adj a b

/-- A snark: a (finite simple) connected, bridgeless, cubic graph with no proper
3-edge-colouring. -/
def IsSnark {V : Type} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ (∀ e, ¬ G.IsBridge e) ∧ (∀ v : V, (G.neighborSet v).ncard = 3) ∧
    ¬ G.lineGraph.Colorable 3

theorem main :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsSnark G → HasMinor G petersen := by
  sorry

end OMA.S_mse_3692582
