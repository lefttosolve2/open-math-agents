import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.List.Destutter

/-!
# How does this algorithmic proof of Edmonds–Gallai work?
Source: https://mathoverflow.net/questions/103124

The question challenges the first-visit replacement in Lecture 3. Given an alternating
path from an unmatched vertex to a vertex outside a blossom, the proposed replacement
runs inside the flower up to the first vertex of the path on the flower. It keeps the
original suffix from that vertex. The claim under review is that one can obtain a simple
alternating path of the same edge-length parity in the contracted graph by this construction.

The flower consists of an even stem followed by an odd cycle. The base appears once in
the list of distinct vertices and again to close the cycle. Either direction around the
cycle is available to the replacement. Contraction uses the base as the representative
of the blossom and removes consecutive occurrences of that representative. Matching and
nonmatching edges are projected separately, allowing parallel edges of different kinds.
-/

namespace OMA.S_mo_103124

variable {V : Type*}

def Exposed (M : SimpleGraph V) (v : V) : Prop :=
  ∀ w, ¬ M.Adj v w

def IsMaximalMatching (G M : SimpleGraph V) : Prop :=
  (∀ a b, M.Adj a b → G.Adj a b) ∧
  (∀ a b c, M.Adj a b → M.Adj a c → b = c) ∧
  (∀ a b, G.Adj a b → ¬ (Exposed M a ∧ Exposed M b))

def EdgeOfKind (G M : SimpleGraph V) (matched : Bool) (a b : V) : Prop :=
  if matched then M.Adj a b else G.Adj a b ∧ ¬ M.Adj a b

def Alternates (edge : Bool → V → V → Prop) (matched : Bool) : List V → Prop
  | a :: b :: tail => edge matched a b ∧ Alternates edge (!matched) (b :: tail)
  | _ => True

def StartsIn (vertices : V → Prop) : List V → Prop
  | a :: _ => vertices a
  | [] => False

def IsAlternatingPath (edge : Bool → V → V → Prop) (roots : V → Prop) (p : List V) :
    Prop :=
  p.Nodup ∧ StartsIn roots p ∧ Alternates edge false p

def IsFlower (G M : SimpleGraph V) (stem : List V) (base : V) (petals : List V) : Prop :=
  let distinctVertices := stem ++ base :: petals
  let closedWalk := distinctVertices ++ [base]
  distinctVertices.Nodup ∧ stem.length % 2 = 0 ∧
    2 ≤ petals.length ∧ petals.length % 2 = 0 ∧
    StartsIn (Exposed M) closedWalk ∧ Alternates (EdgeOfKind G M) false closedWalk

def FlowerEdge (closedWalk : List V) (a b : V) : Prop :=
  let directedEdges := closedWalk.zip closedWalk.tail
  (a, b) ∈ directedEdges ∨ (b, a) ∈ directedEdges

def shrink [DecidableEq V] (base : V) (petals : List V) (v : V) : V :=
  if v ∈ petals then base else v

def ContractedEdge (relabel : V → V) (edge : Bool → V → V → Prop)
    (matched : Bool) (a b : V) : Prop :=
  a ≠ b ∧ ∃ u v, relabel u = a ∧ relabel v = b ∧ edge matched u v

theorem main :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G M : SimpleGraph V),
      IsMaximalMatching G M →
      ∀ (stem : List V) (base : V) (petals : List V),
        IsFlower G M stem base petals →
        ∀ (before : List V) (first : V) (after : List V) (target : V),
          let flower := stem ++ base :: petals
          let blossom := base :: petals
          let p := before ++ first :: after
          let relabel := shrink base petals
          IsAlternatingPath (EdgeOfKind G M) (Exposed M) p →
          p.getLast? = some target →
          target ∉ blossom →
          (∃ w ∈ p, w ∈ blossom) →
          (∀ w ∈ before, w ∉ flower) →
          first ∈ flower →
          ∃ replacement : List V,
            let q := ((replacement ++ first :: after).map relabel).destutter (· ≠ ·)
            (replacement ++ [first]).IsChain (FlowerEdge (flower ++ [base])) ∧
            StartsIn (Exposed M) (replacement ++ [first]) ∧
            IsAlternatingPath (ContractedEdge relabel (EdgeOfKind G M))
              (fun r => ∃ v, Exposed M v ∧ relabel v = r) q ∧
            q.getLast? = some target ∧ q.length % 2 = p.length % 2 := by
  sorry

end OMA.S_mo_103124
