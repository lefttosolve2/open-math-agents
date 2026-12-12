import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.List.Nodup

/-!
# What do the positive-index Elser numbers count?
Source: https://mathoverflow.net/questions/143710
Credit: @siddsg7

We answer the counting question, beyond the known sign result of
Dorpalen-Barry et al. (arXiv:1905.11330). Represent an undirected graph
by a list with each edge once, choosing either order for its endpoints.
Connectivity uses the cut characterization. Vertices are connected
exactly when every two-coloring constant along edges agrees on them.

We index connected subgraphs with a distinguished vertex by their root r
and edge set F. The vertices are the component of r in F. If it meets
every ambient edge, all edges of F lie in it, since no F-edge crosses
a component cut. This includes the single-vertex core when applicable.
Each core is counted once per choice of r, so the remaining k marks
give the (k+1)-st power of its size. This is the original signed sum
at every positive index, including index one when k = 0.

For each root and ordered tuple of k other marks (repetitions allowed),
count accepting paths in a binary edge decision tree. Initially no edges
are kept. Discard a branch if the current edge already joins connected
vertices among the kept edges. If deleting it leaves a connected graph,
try both keeping and deleting. Otherwise discard the branch if all marks
can still reach the root without it, and keep the edge if they cannot.
Count one at the end of the list. Every accepting path selects a spanning
tree. The rule involves no signs or subtraction.
-/

namespace OMA.S_mo_143710
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}

def Flat (F : Finset (V × V)) (b : V → Bool) : Prop :=
  ∀ e ∈ F, b e.1 = b e.2

def Linked (F : Finset (V × V)) (x y : V) : Prop :=
  ∀ b, Flat F b → b x = b y

def Connected (F : Finset (V × V)) : Prop :=
  ∀ x y, Linked F x y

noncomputable def component (F : Finset (V × V)) (r : V) : Finset V :=
  univ.filter (Linked F r)

def Covers (E : Finset (V × V)) (U : Finset V) : Prop :=
  ∀ e ∈ E, e.1 ∈ U ∨ e.2 ∈ U

noncomputable def elser (E : Finset (V × V)) (k : ℕ) : ℤ :=
  ∑ r : V, ∑ F ∈ E.powerset, if Covers E (component F r) then
    (-1 : ℤ) ^ (Fintype.card V + 1 + F.card) * ((component F r).card : ℤ)^k else 0

def Joined (F : Finset (V × V)) (r : V) (t : Fin k → V) : Prop :=
  ∀ i, Linked F r (t i)

noncomputable def paths (r : V) (t : Fin k → V) (I : Finset (V × V)) :
    List (V × V) → ℕ
  | [] => 1
  | e :: L =>
    if Linked I e.1 e.2 then 0
    else if Connected (I ∪ L.toFinset) then
      paths r t I L + paths r t (insert e I) L
    else if Joined (I ∪ L.toFinset) r t then 0
    else paths r t (insert e I) L

def Claim : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (L : List (V × V)), L.Nodup →
    Connected L.toFinset → ∀ k : ℕ,
      elser L.toFinset k =
        (↑(∑ r : V, ∑ t : Fin k → V, paths r t ∅ L) : ℤ)

theorem main : Claim := by
  sorry

end OMA.S_mo_143710
