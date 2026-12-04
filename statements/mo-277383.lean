import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# A bound for orientation (d) in directed path systems

Source: https://mathoverflow.net/questions/277383

Orientation (d) in the source's diagram is the three-edge directed path
together with the shortcut from its initial to its final vertex. Each of
its four arcs must be witnessed by a different path, with its endpoints in
order, possibly nonconsecutively. Paths here are represented by their
injective sequences of vertices. No graph adjacency restriction is needed
for the upper bound, and every such sequence is a path in the complete
directed graph. The length parameter counts vertices, so the length in
edges is one less for a nonempty path.
-/

namespace OMA.S_mo_277383

def tail : Fin 4 → Fin 4 := ![0, 1, 2, 0]
def head : Fin 4 → Fin 4 := ![1, 2, 3, 3]

def precedes {n m : ℕ} (path : Fin m ↪ Fin n) (u v : Fin n) : Prop :=
  ∃ i j : Fin m, i < j ∧ path i = u ∧ path j = v

def hasD {n m : ℕ} (paths : Fin n → (Fin m ↪ Fin n)) : Prop :=
  ∃ (v : Fin 4 ↪ Fin n) (p : Fin 4 ↪ Fin n),
    ∀ e, precedes (paths (p e)) (v (tail e)) (v (head e))

/-- In particular, the extremal length for orientation (d) is O(√n). -/
theorem main :
    ∀ (n m : ℕ), 0 < n → ∀ paths : Fin n → (Fin m ↪ Fin n),
      ¬ hasD paths → (m / 4)^2 ≤ 12 * n := by
  sorry

end OMA.S_mo_277383
