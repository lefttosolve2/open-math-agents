import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Weighted graph embedding by disjoint host sets

Source: https://mathoverflow.net/questions/337619

Each host vertex is unused or assigned to one virtual vertex. The weight
of a virtual vertex is supplied by the sum of its assigned host vertex
weights. A directed virtual link is supplied by the sum of host link
weights between its two assigned sets. With symmetric link weights,
each undirected virtual link is imposed in just one orientation, and
absent host links have weight zero.

The theorem gives an exact mixed-integer linear formulation, verifies
upper bounds for branches restricting the candidate host assignments,
and reduces 3-Partition to feasibility with only vertex requirements.
Weights and demands in the linear formulation are real. Strict
inequalities hold precisely when a common positive slack can be added
to all demands. An integer strict demand larger than B-1 is encoded as
a weak demand of B.

For the bilinear envelope, see McCormick (1976),
https://doi.org/10.1007/BF01580665.
-/

namespace OMA.S_mo_337619

open scoped BigOperators

noncomputable def vertexLoad {H V : Type*} [Fintype H] [DecidableEq V]
    (capacity : H → ℝ) (a : H → Option V) (v : V) : ℝ :=
  ∑ h, if a h = some v then capacity h else 0

noncomputable def linkLoad {H V : Type*} [Fintype H] [DecidableEq V]
    (capacity : H → H → ℝ) (a : H → Option V) (u v : V) : ℝ :=
  ∑ h, ∑ k, if a h = some u ∧ a k = some v then capacity h k else 0

def feasible {H V : Type*} [Fintype H] [DecidableEq V]
    (vertexCap : H → ℝ) (linkCap : H → H → ℝ)
    (vertexDemand : V → ℝ) (linkDemand : V → V → ℝ)
    (links : Finset (V × V)) (a : H → Option V) : Prop :=
  (∀ v, vertexDemand v ≤ vertexLoad vertexCap a v) ∧
  (∀ u v, (u,v) ∈ links → linkDemand u v ≤ linkLoad linkCap a u v)

def strictFeasible {H V : Type*} [Fintype H] [DecidableEq V]
    (vertexCap : H → ℝ) (linkCap : H → H → ℝ)
    (vertexDemand : V → ℝ) (linkDemand : V → V → ℝ)
    (links : Finset (V × V)) (a : H → Option V) : Prop :=
  (∀ v, vertexDemand v < vertexLoad vertexCap a v) ∧
  (∀ u v, (u,v) ∈ links → linkDemand u v < linkLoad linkCap a u v)

def assignmentRows {H V : Type*} [Fintype V] (x : H → V → ℝ) : Prop :=
  (∀ h v, x h v = 0 ∨ x h v = 1) ∧ (∀ h, ∑ v, x h v ≤ 1)

def envelope (x y z : ℝ) : Prop :=
  0 ≤ z ∧ z ≤ x ∧ z ≤ y ∧ x + y - 1 ≤ z

def linearFeasible {H V : Type*} [Fintype H] [Fintype V]
    (vertexCap : H → ℝ) (linkCap : H → H → ℝ)
    (vertexDemand : V → ℝ) (linkDemand : V → V → ℝ)
    (links : Finset (V × V)) (x : H → V → ℝ) (z : H → H → V → V → ℝ) : Prop :=
  assignmentRows x ∧
  (∀ h k u v, (u,v) ∈ links → envelope (x h u) (x k v) (z h k u v)) ∧
  (∀ v, vertexDemand v ≤ ∑ h, vertexCap h * x h v) ∧
  (∀ u v, (u,v) ∈ links → linkDemand u v ≤ ∑ h, ∑ k, linkCap h k * z h k u v)

noncomputable def vertexUpper {H V : Type*} [Fintype H] [DecidableEq V]
    (vertexCap : H → ℝ) (menu : H → Finset V) (v : V) : ℝ :=
  ∑ h, if v ∈ menu h then vertexCap h else 0

noncomputable def linkUpper {H V : Type*} [Fintype H] [DecidableEq V]
    (linkCap : H → H → ℝ) (menu : H → Finset V) (u v : V) : ℝ :=
  ∑ h, ∑ k, if u ∈ menu h ∧ v ∈ menu k then linkCap h k else 0

noncomputable def groupUpper {H V : Type*} [Fintype H] [DecidableEq V]
    (vertexCap : H → ℝ) (menu : H → Finset V) (S : Finset V) : ℝ :=
  ∑ h, if (S ∩ menu h).Nonempty then vertexCap h else 0

def binItems {H V : Type*} [Fintype H] [DecidableEq V]
    (a : H → Option V) (v : V) : Finset H :=
  Finset.univ.filter (fun h => a h = some v)

def binLoad {H V : Type*} [Fintype H] [DecidableEq V]
    (w : H → ℕ) (a : H → Option V) (v : V) : ℕ :=
  ∑ h ∈ binItems a v, w h

theorem main :
    (∀ {H V : Type*} [Fintype H] [Fintype V] [DecidableEq V]
      (vc : H → ℝ) (lc : H → H → ℝ) (vd : V → ℝ) (ld : V → V → ℝ)
      (links : Finset (V × V)),
      (∃ a, feasible vc lc vd ld links a) ↔
      ∃ x z, linearFeasible vc lc vd ld links x z) ∧
    (∀ {H V : Type*} [Fintype H] [Fintype V] [DecidableEq V]
      (vc : H → ℝ) (lc : H → H → ℝ) (vd : V → ℝ) (ld : V → V → ℝ)
      (links : Finset (V × V)),
      (∃ a, strictFeasible vc lc vd ld links a) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∃ x z,
        linearFeasible vc lc (fun v => vd v + ε) (fun u v => ld u v + ε) links x z) ∧
    (∀ {H V : Type*} [Fintype H] [DecidableEq V]
      (vc : H → ℝ) (lc : H → H → ℝ) (vd : V → ℝ) (ld : V → V → ℝ)
      (links : Finset (V × V)) (menu : H → Finset V) (a : H → Option V),
      (∀ h, 0 ≤ vc h) → (∀ h k, 0 ≤ lc h k) →
      (∀ h v, a h = some v → v ∈ menu h) → feasible vc lc vd ld links a →
      (∀ v, vd v ≤ vertexUpper vc menu v) ∧
      (∀ u v, (u,v) ∈ links → ld u v ≤ linkUpper lc menu u v) ∧
      (∀ S : Finset V, (∑ v ∈ S, vd v) ≤ groupUpper vc menu S)) ∧
    (∀ {H V : Type*} [Fintype H] [Fintype V] [DecidableEq V] (w : H → ℕ) (B : ℕ),
      0 < B → (∑ h, w h) = Fintype.card V * B →
      (∀ h, B < 4 * w h ∧ 2 * w h < B) →
      ((∃ a : H → Option V,
          feasible (fun h => (w h : ℝ)) (fun _ _ => 0) (fun _ => (B : ℝ))
            (fun _ _ => 0) ∅ a) ↔
       ∃ a : H → V, ∀ v, (binItems (some ∘ a) v).card = 3 ∧
         binLoad w (some ∘ a) v = B)) := by
  sorry

end OMA.S_mo_337619
