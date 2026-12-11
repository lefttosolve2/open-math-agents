import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1
import Mathlib.Tactic

-- Reduction BergeFulkersonConjecture.berge_fulkerson_conjecture.R1.H2.R2 of the snark branch
-- Credit: @zxcipo753

/-!
# Strong-induction reduction of the snark branch to connected triangle-free snarks

Splits `BergeFulkersonConjecture.R1.H2` (bridgeless cubic non-3-edge-colourable graphs) by
strong induction on vertex cardinality:

* `H1`: inductive reduction for disconnected snarks.
* `H2`: inductive reduction for snarks containing a triangle.
* `H3`: connected triangle-free snarks.
-/

namespace OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R2

open SimpleGraph BergeFulkersonConjecture

/-- Inductive step for disconnected snarks. -/
def H1 : Prop :=
  ∀ n : ℕ,
    (∀ (W : Type) [Fintype W] [DecidableEq W] (K : SimpleGraph W) [DecidableRel K.Adj],
      Fintype.card W < n → IsCubic K → K.IsBridgeless → ¬ K.lineGraph.Colorable 3 →
        ∃ M : Fin 6 → K.Subgraph, IsPerfectMatchingCover K 6 2 M) →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → IsCubic G → G.IsBridgeless → ¬ G.lineGraph.Colorable 3 →
      ¬ G.Connected →
        ∃ M : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 M

/-- Inductive step for snarks containing a triangle. -/
def H2 : Prop :=
  ∀ n : ℕ,
    (∀ (W : Type) [Fintype W] [DecidableEq W] (K : SimpleGraph W) [DecidableRel K.Adj],
      Fintype.card W < n → IsCubic K → K.IsBridgeless → ¬ K.lineGraph.Colorable 3 →
        ∃ M : Fin 6 → K.Subgraph, IsPerfectMatchingCover K 6 2 M) →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → IsCubic G → G.IsBridgeless → ¬ G.lineGraph.Colorable 3 →
      (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
        ∃ M : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 M

/-- Berge–Fulkerson conjecture for connected triangle-free snarks. -/
def H3 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsCubic G → G.IsBridgeless → ¬ G.lineGraph.Colorable 3 →
    G.Connected → (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
      ∃ M : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 M

theorem main : H1 → H2 → H3 → OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1.H2 := by
  intro h1 h2 h3 V _ _ G _ hcub hbr hnc
  suffices hall :
      ∀ n : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (K : SimpleGraph W) [DecidableRel K.Adj],
        Fintype.card W = n → IsCubic K → K.IsBridgeless → ¬ K.lineGraph.Colorable 3 →
          ∃ M : Fin 6 → K.Subgraph, IsPerfectMatchingCover K 6 2 M from
    hall (Fintype.card V) V G rfl hcub hbr hnc
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ _ K _ hcard hKcub hKbr hKnc
    have ih' : ∀ (U : Type) [Fintype U] [DecidableEq U] (J : SimpleGraph U) [DecidableRel J.Adj],
        Fintype.card U < n → IsCubic J → J.IsBridgeless → ¬ J.lineGraph.Colorable 3 →
          ∃ M : Fin 6 → J.Subgraph, IsPerfectMatchingCover J 6 2 M := by
      intro U _ _ J _ hlt hJcub hJbr hJnc
      exact ih (Fintype.card U) hlt U J rfl hJcub hJbr hJnc
    by_cases hconn : K.Connected
    · by_cases htri : ∃ a b c : W, K.Adj a b ∧ K.Adj b c ∧ K.Adj c a
      · exact h2 n ih' W K hcard hKcub hKbr hKnc htri
      · exact h3 K hKcub hKbr hKnc hconn htri
    · exact h1 n ih' W K hcard hKcub hKbr hKnc hconn

end OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R2
