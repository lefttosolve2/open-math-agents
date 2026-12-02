import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Finite

/-!
The orientable five-cycle double cover conjecture of Archdeacon and Jaeger.
Catalogue: https://lefttosolve.com/p/orientable-five-cycle-double-cover
Source: https://arxiv.org/html/2607.16356v1#S9.SS2.
-/

namespace OMA.S_orientable_five_cycle_double_cover

/-- Edge indices distinguish parallel edges. The endpoints fix reference directions even for loops. -/
def IsBridgeless {n m : ℕ} (tail head : Fin m → Fin n) : Prop :=
  ∀ e : Fin m, Relation.ReflTransGen
    (fun u v => ∃ f : Fin m, f ≠ e ∧
      ((tail f = u ∧ head f = v) ∨ (head f = u ∧ tail f = v))) (tail e) (head e)

/-- The two directions of each edge get different colors. Each color has balanced in- and
out-degrees at every vertex, so its edges form a directed Eulerian subgraph. Unused colors are
empty subgraphs. -/
def HasOrientableFiveCover {n m : ℕ} (tail head : Fin m → Fin n) : Prop :=
  ∃ forward reverse : Fin m → Fin 5,
    (∀ e, forward e ≠ reverse e) ∧
    (∀ (v : Fin n) (color : Fin 5),
      Nat.card {e : Fin m // tail e = v ∧ forward e = color} +
          Nat.card {e : Fin m // head e = v ∧ reverse e = color} =
        Nat.card {e : Fin m // head e = v ∧ forward e = color} +
          Nat.card {e : Fin m // tail e = v ∧ reverse e = color})

theorem main :
    ∀ (n m : ℕ) (tail head : Fin m → Fin n),
      IsBridgeless tail head → HasOrientableFiveCover tail head := by
  sorry

end OMA.S_orientable_five_cycle_double_cover
