import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Topology.MetricSpace.Isometry

/-!
# What can an abstract subdivision pattern force in Euclidean TSP?

Source: https://mathoverflow.net/questions/508381
Credit: Manfred Weis (question), @siddsg7 (uniform placement argument).
Background: Itai, Papadimitriou and Szwarcfiter, Hamilton Paths in
Grid Graphs, SIAM J. Comput. 11 (1982), doi:10.1137/0211056.

We use Euclidean TSP on the resulting cities, not shortest-path
distances on a graph. Each entry in edges requests one new city
strictly inside the segment between its endpoints. Repeat an edge
to request any prescribed number of internal vertices, then read
those vertices along the segment in geometric order. New cities
must all be distinct and avoid the original cities. No assumption
of equal spacing or of a crossing-free drawing is made.

For EVERY pattern, the placements include arbitrary gap-TSP inputs:
for any η > 0 we can make all optimal costs change by at most η.
In particular the threshold |S| + 1/4 for the subdivided instance
detects a Hamilton cycle of unit steps on the ORIGINAL cities whenever
their distinct distances are 1 or at least 4/3, as on the integer grid.
This unit-distance graph need not have any relation to the prescribed
pattern. The theorem also gives the opposite extreme: on a line the
answer is twice the span, regardless of the pattern.

The construction has a polynomial implementation for grid inputs.
For h requests take δ = 1/(8(h+1)). At each step try parameters
t = j/(8(h+1)(|S|+h+1)D), j=1,...,|S|+h+1, where the integer D≥1
bounds every edge length (e.g. the sum of coordinate spans plus one).
At most |S|+h candidates are occupied. Each detour costs at most 2δ.
Thus any polynomial-size computable pattern on n labeled cities can
be superimposed on the grid Hamilton cycle reduction, or on an easy
collinear instance. This answers the structural question for free
placements. It makes no running-time claim for a particular solver.

We allow walks covering the cities, the usual equivalent metric
formulation. The proof includes shortcutting to a simple tour.
-/

namespace OMA.S_mo_508381
open Finset Set
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def walk (b : E) : E → List E → ℝ
  | a, [] => dist a b
  | a, x::r => dist a x + walk b x r

def Can (S : Finset E) (a : E) (R : ℝ) : Prop :=
  ∃ l : List E, (∀ x ∈ S, x ∈ a::l) ∧ walk a a l ≤ R

def inside (e : E × E) (z : E) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ z = e.1 + t • (e.2-e.1)

def UnitSteps (b : E) : E → List E → Prop
  | a, [] => dist a b = 1
  | a, x::r => dist a x = 1 ∧ UnitSteps b x r

def GridLike (S : Finset E) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = 1 ∨ 4/3 ≤ dist x y

def UnitCycle (S : Finset E) (a : E) : Prop :=
  ∃ l : List E, (a::l).Nodup ∧ (∀ x, x ∈ a::l ↔ x ∈ S) ∧ UnitSteps a a l

open scoped Classical in
def Claim : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
  (∀ (S : Finset E) (a : E), a ∈ S → ∀ edges : List (E × E),
    (∀ e ∈ edges, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2) →
    ∀ η : ℝ, 0 < η → ∃ Z : List E,
      Z.Nodup ∧ (∀ z ∈ Z, z ∉ S) ∧ List.Forall₂ inside edges Z ∧
      (∀ R : ℝ, (Can S a R → Can (S ∪ Z.toFinset) a (R+η)) ∧
        (Can (S ∪ Z.toFinset) a R → Can S a R)) ∧
      (GridLike S → 3 ≤ S.card → η ≤ 1/4 →
        (Can (S ∪ Z.toFinset) a (S.card + (1:ℝ)/4) ↔ UnitCycle S a))) ∧
  ∀ (S : Finset E) (f : ℝ → E), Isometry f → ∀ a b : ℝ, a ≤ b →
    f a ∈ S → f b ∈ S → (∀ x ∈ S, ∃ s ∈ Icc a b, f s = x) →
    ∀ R : ℝ, Can S (f a) R ↔ 2*(b-a) ≤ R

theorem main : Claim := by
  sorry
end
end OMA.S_mo_508381
