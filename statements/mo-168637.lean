import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Mixing time for dimers on the square-octagon graph

Source: https://mathoverflow.net/questions/168637

The question explicitly asks for an exponential mixing-time lower bound for
the fortress graphs or for some family of subgraphs of the square-octagon
lattice. The statement expresses the existence of such a family of
subgraphs. It uses unweighted perfect matchings and the discrete-time
chain that chooses a bounded face of the subgraph uniformly and rotates
its alternating dimers whenever possible.

The lattice is the truncated square grid. Each grid point is replaced by
a square, and successive grid points are joined by an edge between their
facing vertices. Its tiles are the replacement squares and the octagons
between them. A finite plane subgraph is specified by the partition of
these tiles into its faces, including the exterior. Each part must be
connected across tile sides, and precisely the edges separating distinct
parts belong to the subgraph.

The graphs have order linear in the parameter. The conclusion gives an
exponential lower bound through the usual total variation test on
events, with tolerance one quarter. Reachability and a holding
transition ensure that the chain mixes to the uniform distribution.
-/

namespace OMA.S_mo_168637

abbrev Vertex := ℤ × ℤ × Fin 4

inductive Tile
  | square (x y : ℤ)
  | octagon (x y : ℤ)
  deriving DecidableEq

abbrev LatticeEdge := ℤ × ℤ × Fin 6

/-- Directions at a replacement square are east, north, west and south. -/
def endpoints (a : LatticeEdge) : Vertex × Vertex :=
  let (x, y, d) := a
  if h : d.val < 4 then ((x, y, ⟨d.val, h⟩), (x, y, ⟨(d.val + 1) % 4, by omega⟩))
  else if d.val = 4 then ((x, y, 0), (x + 1, y, 2))
  else ((x, y, 1), (x, y + 1, 3))

def sides (a : LatticeEdge) : Tile × Tile :=
  let (x, y, d) := a
  match d.val with
  | 0 => (.square x y, .octagon x y)
  | 1 => (.square x y, .octagon (x - 1) y)
  | 2 => (.square x y, .octagon (x - 1) (y - 1))
  | 3 => (.square x y, .octagon x (y - 1))
  | 4 => (.octagon x (y - 1), .octagon x y)
  | _ => (.octagon (x - 1) y, .octagon x y)

structure Patch (V E F : Type) where
  place : V → Vertex
  latticeEdge : E → LatticeEdge
  src : E → V
  dst : E → V
  region : Tile → Option F

def TileStep {F : Type} (region : Tile → Option F) (s t : Tile) : Prop :=
  region s = region t ∧ ∃ a, sides a = (s, t) ∨ sides a = (t, s)

def Patch.Valid {V E F : Type} (P : Patch V E F) : Prop :=
  Function.Injective P.place ∧ Function.Injective P.latticeEdge ∧
  (∀ e, endpoints (P.latticeEdge e) = (P.place (P.src e), P.place (P.dst e)) ∨
        endpoints (P.latticeEdge e) = (P.place (P.dst e), P.place (P.src e))) ∧
  (∀ a, P.region (sides a).1 ≠ P.region (sides a).2 ↔ ∃ e, P.latticeEdge e = a) ∧
  (∀ f : Option F, ∃ u, P.region u = f) ∧
  (∀ s t, P.region s = P.region t → Relation.ReflTransGen (TileStep P.region) s t) ∧
  (∀ f : F, {u | P.region u = some f}.Finite) ∧
  (∀ v, ∃ e, P.src e = v ∨ P.dst e = v)

def Patch.OnFace {V E F : Type} (P : Patch V E F) (f : F) (e : E) : Prop :=
  P.region (sides (P.latticeEdge e)).1 = some f ∨
  P.region (sides (P.latticeEdge e)).2 = some f

def nextVertex {l : ℕ} (j : Fin l) : Fin l :=
  ⟨(j.val + 1) % l, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

/-- All bounded faces have simple even boundary cycles. -/
def Patch.CyclicFaces {V E F : Type} (P : Patch V E F) : Prop :=
  ∀ f : F, ∃ l : ℕ, 4 ≤ l ∧ Even l ∧
    ∃ v : Fin l → V, ∃ e : Fin l → E,
      Function.Injective v ∧ Function.Injective e ∧
      (∀ j, (P.src (e j) = v j ∧ P.dst (e j) = v (nextVertex j)) ∨
            (P.dst (e j) = v j ∧ P.src (e j) = v (nextVertex j))) ∧
      ∀ a, P.OnFace f a ↔ ∃ j, e j = a

def Patch.IsMatching {V E F : Type} (P : Patch V E F) (m : E → Bool) : Prop :=
  ∀ v, ∃! e, (P.src e = v ∨ P.dst e = v) ∧ m e = true

abbrev Matching {V E F : Type} (P : Patch V E F) := { m : E → Bool // P.IsMatching m }

noncomputable instance {V E F : Type} [Fintype E] (P : Patch V E F) :
    Fintype (Matching P) := Fintype.ofFinite _

noncomputable def Patch.toggle {V E F : Type} (P : Patch V E F) (f : F)
    (m : E → Bool) : E → Bool := by
  classical
  exact fun e => if P.OnFace f e then !(m e) else m e

noncomputable def Patch.flip {V E F : Type} (P : Patch V E F)
    (f : F) (m : Matching P) : Matching P := by
  classical
  exact if h : P.IsMatching (P.toggle f m.val) then ⟨P.toggle f m.val, h⟩ else m

noncomputable def Patch.run {V E F : Type} (P : Patch V E F)
    (m : Matching P) (w : List F) : Matching P :=
  w.foldl (fun s f => P.flip f s) m

noncomputable def Patch.hits {V E F : Type} [Fintype F] (P : Patch V E F)
    (t : ℕ) (m : Matching P) (A : Finset (Matching P)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w : Fin t → F => P.run m (List.ofFn w) ∈ A)).card

/-- Existence of unweighted square-octagon subgraphs with exponentially slow face-rotation mixing. -/
theorem main :
    ∃ C : ℕ, ∀ n : ℕ, 3 ≤ n →
      ∃ (V E F : Type) (_ : Fintype V) (_ : Fintype E) (_ : Fintype F) (P : Patch V E F),
        n ≤ Fintype.card V ∧ Fintype.card V ≤ C * n ∧ 0 < Fintype.card F ∧
        P.Valid ∧ P.CyclicFaces ∧
        (∀ x y : Matching P, ∃ w, P.run x w = y) ∧
        (∃ (x : Matching P) (a : F), P.flip a x = x) ∧
        ∀ t : ℕ, 8 * t ≤ 2 ^ n →
          ∃ (x : Matching P) (A : Finset (Matching P)),
            (1 / 4 : ℚ) <
              (P.hits t x A : ℚ) / (Fintype.card F : ℚ) ^ t -
              (A.card : ℚ) / Fintype.card (Matching P) := by
  sorry

end OMA.S_mo_168637
