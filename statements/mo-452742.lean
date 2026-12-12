import Mathlib

/-!
# A finite approximation with a uniform area error for turning an octant

Source: https://mathoverflow.net/questions/452742 (Tommy Williams)
Credit: @asternberg

The question asks also for methods to approach the optimum. We give
two-sided bounds to any precision. A full turn means the nontrivial
loop in SO(3), with quaternion lift going from 1 to −1. We normalize
by the largest absolute coordinate, so the lift runs on the boundary
of a 4-cube. The three rows below are the standard quaternion rotation
matrix before dividing by the squared norm. Either rotation convention
sweeps the same family of motions. Fixing the initial frame loses no area.

Areas are in cone-volume units. Divide by the volume of the Euclidean
unit ball for the normalized spherical measure in the question. The
norm used for the grid is the sup norm. The solid octant includes all
radii from zero to one.

Use a finite cover of the eight cube faces by small closed boxes, and
a spatial grid of small closed boxes covering the ball. Select orientation
cells that connect the two ends in their intersection graph. Charge the
union of all spatial boxes that meet any corresponding solid octant.
The minimum charge is an upper bound. Subtract the explicit error to
obtain a lower bound, independent of time parametrization and path length.

For rational boxes all incidence tests are existential real polynomial
tests and costs are volumes of finite unions of boxes. This may be a
very large search. The theorem also works for more general compact cells.
A separate fixed coarse net D enters only the error estimate.
-/

namespace OMA.S_mo_452742
open Set Metric MeasureTheory
noncomputable section
open scoped Classical

abbrev Q := Fin 4 → ℝ
abbrev X := Fin 3 → ℝ
def start : Q := ![1,0,0,0]
def shell := sphere (0:Q) 1
def form (q : Q) : Fin 3 → X :=
  let a := q 0
  let b := q 1
  let c := q 2
  let d := q 3
  ![![a^2+b^2-c^2-d^2,2*(b*c-a*d),2*(b*d+a*c)],
    ![2*(b*c+a*d),a^2-b^2+c^2-d^2,2*(c*d-a*b)],
    ![2*(b*d-a*c),2*(c*d+a*b),a^2-b^2-c^2+d^2]]

def dot (x y : X) := x 0 * y 0 + x 1 * y 1 + x 2 * y 2
def solid : Set X := {x | dot x x ≤ 1}
def oct (q : Q) : Set X := {x | x ∈ solid ∧ ∀ i, 0 ≤ dot (form q i) x}

def turn (p : Path start (-start)) := ∀ t, p t ∈ shell
def swept (p : Path start (-start)) : Set X := {x | ∃ t, x ∈ oct (p t)}
def area (p : Path start (-start)) := volume.real (swept p)

def small {Y : Type} [PseudoMetricSpace Y] (h : ℝ) (A : Set Y) :=
  ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ h

def atlas (h : ℝ) (K : Finset (Set Q)) :=
  (∀ q ∈ shell, ∃ C ∈ K, q ∈ C) ∧
  ∀ C ∈ K, IsCompact C ∧ Convex ℝ C ∧ C ⊆ shell ∧ small h C

def pixels (h : ℝ) (V : Finset (Set X)) :=
  (∀ x ∈ solid, ∃ B ∈ V, x ∈ B) ∧
  ∀ B ∈ V, IsCompact B ∧ B ⊆ closedBall 0 2 ∧ small h B

def coarse (D : Finset X) :=
  ∀ x ∈ closedBall (0:X) 1, ∃ z ∈ D, dist x z ≤ 1/1024

/-- Reachability by intersecting cells, expressed by all cuts of a finite graph. -/
def connects (S : Finset (Set Q)) : Prop :=
  ∀ U ⊆ S, (∀ C ∈ S, start ∈ C → C ∈ U) →
    (∀ C ∈ U, ∀ E ∈ S, (C ∩ E).Nonempty → E ∈ U) →
    ∃ C ∈ U, -start ∈ C

def paint (V : Finset (Set X)) (C : Set Q) : Set X :=
  ⋃ B ∈ V.filter (fun B => ∃ q ∈ C, (B ∩ oct q).Nonempty), B

def ink (V : Finset (Set X)) (S : Finset (Set Q)) : Set X :=
  ⋃ C ∈ S, paint V C
def cost (V : Finset (Set X)) (S : Finset (Set Q)) := volume.real (ink V S)
def error (D : Finset X) (h : ℝ) :=
  (D.card:ℝ) * (3*(1024*h)*volume.real (closedBall (0:X) 2))

theorem main :
    (∃ D, coarse D) ∧
    (∀ h : ℝ, 0 < h → (∃ K, atlas h K) ∧ (∃ V, pixels h V)) ∧
    (∀ D, Filter.Tendsto (error D) (nhds 0) (nhds 0)) ∧
    ∀ D, coarse D → ∀ h : ℝ, 0 < h → h ≤ 1/2048 →
      ∀ K V, atlas h K → pixels h V →
        ∃ S ⊆ K, connects S ∧
          (∀ U ⊆ K, connects U → cost V S ≤ cost V U) ∧
          (∃ p, turn p ∧ swept p ⊆ ink V S ∧ area p ≤ cost V S) ∧
          (∀ p, turn p → cost V S - error D h ≤ area p) := by
  sorry

end
end OMA.S_mo_452742
