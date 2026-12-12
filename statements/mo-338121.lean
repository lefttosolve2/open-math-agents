import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset

/-!
# The direct LP versus matching gadgets for minimum-weight cycle covers

Source: Manfred Weis, https://mathoverflow.net/questions/338121
Credit: @MacChan1203

We measure footprint by stored incidences and gadget links, and search by
the number of candidate edge sets. Wall-clock rankings of implementations
depend on the solver and hardware. A symmetric simple graph stores each
edge once, smaller endpoint first. A spanning 2-factor is an undirected
cycle cover, with no doubled edges or loops. Costs may be arbitrary reals.
-/

namespace OMA.S_mo_338121

open Finset
abbrev Edge (n : ℕ) := Fin n × Fin n
variable {n : ℕ}

def complete (n : ℕ) : Finset (Edge n) :=
  univ.filter fun e => e.1 < e.2

def row (E : Finset (Edge n)) (v : Fin n) :=
  E.filter fun e => v = e.1 ∨ v = e.2

def Factor (E : Finset (Edge n)) (d : ℕ) (F : Finset (Edge n)) : Prop :=
  F ⊆ E ∧ ∀ v, (row F v).card = d

def Relax (E : Finset (Edge n)) (d : ℕ) (x : Edge n → ℝ) : Prop :=
  (∀ e ∈ E, 0 ≤ x e ∧ x e ≤ 1) ∧ ∀ v, ∑ e ∈ row E v, x e = (d : ℝ)

noncomputable def value (E : Finset (Edge n)) (c x : Edge n → ℝ) :=
  ∑ e ∈ E, c e * x e

/-- The two ends of each edge give columns with two nonzeros. -/
def entries (E : Finset (Edge n)) := ∑ v, (row E v).card

/-- Tutte's deficiency construction has one link across each edge and
a complete bipartite block at each vertex for the unused incidences. -/
def links (E : Finset (Edge n)) (d : ℕ) :=
  E.card + ∑ v, (row E v ×ˢ range ((row E v).card - d)).card

noncomputable def rc (c : Edge n → ℝ) (y : Fin n → ℝ) (e : Edge n) :=
  c e - (y e.1 + y e.2)

noncomputable def lower (E : Finset (Edge n)) (d : ℕ) (c : Edge n → ℝ) (y : Fin n → ℝ) :=
  (∑ v, y v * d) + ∑ e ∈ E, min 0 (rc c y e)

/-- For a cost ceiling U, only these edges need binary decisions. -/
noncomputable def freeEdges (E : Finset (Edge n)) (d : ℕ) (c : Edge n → ℝ)
    (y : Fin n → ℝ) (U : ℝ) :=
  E.filter fun e => |rc c y e| ≤ U - lower E d c y

noncomputable def candidates (E : Finset (Edge n)) (d : ℕ) (c : Edge n → ℝ)
    (y : Fin n → ℝ) (U : ℝ) :=
  let forced := E.filter fun e => rc c y e < -(U - lower E d c y)
  (freeEdges E d c y U).powerset.image fun S => forced ∪ S

/-- The compact degree formulation, its limitation even on a complete
positive-cost instance, and an exact primal-dual search rule. Any feasible
cover supplies a ceiling U. Alternatively take the sum of positive costs.
The minimum over surviving feasible sets is a global minimum. -/
theorem main :
    (∀ (n : ℕ) (E : Finset (Edge n)), E ⊆ complete n →
      entries E = 2 * E.card ∧
      ∀ d D : ℕ, (∀ v, (row E v).card = D) →
        links E d = E.card + 2 * E.card * (D - d)) ∧
    (∀ B : ℝ, 0 < B → ∃ c : Edge 9 → ℝ,
      (∀ e ∈ complete 9, 1 ≤ c e) ∧
      (∃ x, Relax (complete 9) 2 x ∧ value (complete 9) c x = 9) ∧
      (∀ x, Relax (complete 9) 2 x → 9 ≤ value (complete 9) c x) ∧
      (∃ F, Factor (complete 9) 2 F ∧ ∑ e ∈ F, c e = 9 + B) ∧
      (∀ F, Factor (complete 9) 2 F → 9 + B ≤ ∑ e ∈ F, c e)) ∧
    (∀ (n d : ℕ) (E : Finset (Edge n)), E ⊆ complete n →
      ∀ (c : Edge n → ℝ) (y : Fin n → ℝ) (U : ℝ),
        (∀ x, Relax E d x → lower E d c y ≤ value E c x) ∧
        (candidates E d c y U).card ≤ 2 ^ (freeEdges E d c y U).card ∧
        (∀ F, Factor E d F → (∑ e ∈ F, c e) ≤ U → F ∈ candidates E d c y U) ∧
        ((∃ F, Factor E d F ∧ (∑ e ∈ F, c e) ≤ U) →
          ∃ F ∈ candidates E d c y U, Factor E d F ∧
            ∀ G, Factor E d G → (∑ e ∈ F, c e) ≤ ∑ e ∈ G, c e)) := by
  sorry

end OMA.S_mo_338121
