import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

/-!
# The approximation power of priority-guided blossom-root coloring

Source: https://mathoverflow.net/questions/227370
Credit: the question by Manfred Weis, priority characterization by @siddsg7.

The proposed coloring scheme removes roots until the remaining graph is
bipartite, then repeats on the removed vertices using fresh colors.
Here we address the approximation question. The source specifies neither
a distribution nor a rule for picking matchings. Use the following rule.

Expose any chordless odd cycle. Equivalently, take an inclusion-minimal
vertex set whose induced graph is not two-colorable. This is the usual
odd-cycle characterization of bipartiteness: a shortest odd cycle is
chordless, and deleting any vertex of a chordless cycle leaves a path.
Any vertex on that cycle can serve as a blossom root by matching alternate
edges of the remaining path and leaving the root exposed. Rebuild this
matching as needed. Choose a root of maximum priority on that cycle.
All choices of cycles and ties are allowed, even adaptively. Keep the
same priorities through every layer. A bipartite layer uses two colors
unless it is edgeless, in which case it uses one or zero.

The optimum worst-case cost over priority choices equals the chromatic
number. More precisely, a given k-coloring itself serves as a priority
function guaranteeing cost at most k on every induced subgraph. Conversely
any possible run yields a coloring of its cost. Thus finding priorities
with an approximation guarantee is as hard as coloring to that guarantee.
This also applies in expectation over randomized priority rules by the
pointwise comparison. It does not posit a random law for blossom choices
or claim an efficient way of obtaining optimal priorities.
-/
namespace OMA.S_mo_227370
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)

def Proper (S : Finset V) (r : V → ℕ) (lo k : ℕ) : Prop :=
  (∀ x ∈ S, lo ≤ r x ∧ r x < lo+k) ∧
  ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → r x ≠ r y

def Paint (S : Finset V) (k : ℕ) : Prop := ∃ r, Proper G S r 0 k

def Blossom (B : Finset V) : Prop :=
  ¬ Paint G B 2 ∧ ∀ A : Finset V, A ⊂ B → Paint G A 2

inductive Peel (r : V → ℕ) : Finset V → Finset V → Prop
  | stop {S} (ok : Paint G S 2) : Peel r S S
  | root {S T B x} (sub : B ⊆ S) (odd : Blossom G B)
      (mem : x ∈ B) (best : ∀ y ∈ B, r y ≤ r x)
      (rest : Peel r (S.erase x) T) : Peel r S T

inductive Run (r : V → ℕ) : Finset V → ℕ → Prop
  | last {S k} (ok : Paint G S k) (small : k ≤ 2)
      (least : ∀ j, Paint G S j → k ≤ j) : Run r S k
  | layer {S T j} (bad : ¬ Paint G S 2) (stage : Peel G r S T)
      (next : Run r (S \ T) j) : Run r S (2+j)

def Claim : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (S : Finset V),
    (∀ r, ∃ j, Run G r S j) ∧
    (∀ r j, Run G r S j → Paint G S j) ∧
    (∀ r k, Proper G S r 0 k → ∀ W ⊆ S, ∀ j, Run G r W j → j ≤ k) ∧
    ∀ k, Paint G S k ↔ ∃ r, ∀ j, Run G r S j → j ≤ k

theorem main : Claim := by
  sorry
end OMA.S_mo_227370
