import Mathlib

open Finset

namespace OMA.S_mo_277276

def neighbors {L R : Type} [Fintype R] (E : L → R → Prop)
    [∀ u v, Decidable (E u v)] (S : Finset L) : Finset R :=
  univ.filter (fun v => ∃ u ∈ S, E u v)

/-- In a biregular bipartite graph the neighborhood has size at least
the size of the left set scaled by the ratio of its degree to the right
degree. A move preserves neighborhood size exactly when the gained and
lost right vertices have equal counts. -/
theorem main :
    ∀ (L R : Type) [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
      (E : L → R → Prop) [∀ u v, Decidable (E u v)]
      (dL dR : ℕ),
      (∀ u, (univ.filter (E u)).card = dL) →
      (∀ v, (univ.filter (fun u => E u v)).card = dR) →
      ∀ S : Finset L,
        S.card * dL ≤ (neighbors E S).card * dR ∧
        ∀ u v : L,
          let core := neighbors E (S.erase v)
          let before := neighbors E S
          let after := neighbors E ((insert u S).erase v)
          before.card = after.card ↔ (before \ core).card = (after \ core).card := by
  sorry

end OMA.S_mo_277276
