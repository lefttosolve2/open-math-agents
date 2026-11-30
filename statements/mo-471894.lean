import Mathlib

/-!
# Congruent convex dissections with a prescribed number of tile shapes

Source: https://mathoverflow.net/questions/471894

The source asks for either a convex polygon with exactly three tile shapes
for dissections into three congruent convex pieces or one with exactly four
tile shapes for dissections into four congruent convex pieces. A shape is
counted up to Euclidean congruence, including reflections.
-/

namespace OMA.S_mo_471894

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A filled convex polygon with nonempty interior. -/
def IsConvexPolygon (P : Set Plane) : Prop :=
  (interior P).Nonempty ∧ ∃ V : Finset Plane, P = convexHull ℝ (V : Set Plane)

def Congruent (A B : Set Plane) : Prop :=
  ∃ e : Plane ≃ᵢ Plane, e '' A = B

/-- Closed convex pieces can meet along their boundaries. -/
def IsTileShape (P : Set Plane) (m : ℕ) (Q : Set Plane) : Prop :=
  ∃ pieces : Fin m → Set Plane,
    (⋃ i, pieces i) = P ∧
    (∀ i, IsClosed (pieces i) ∧ Convex ℝ (pieces i) ∧
      (interior (pieces i)).Nonempty ∧ Congruent Q (pieces i)) ∧
    (∀ i j, i ≠ j → Disjoint (interior (pieces i)) (interior (pieces j)))

/-- A polygon realizes the pair when its m-piece dissections give exactly
n pairwise noncongruent tile shapes. -/
def Realizes (m n : ℕ) : Prop :=
  ∃ P : Set Plane, IsConvexPolygon P ∧
    ∃ shapes : Fin n → Set Plane,
      (∀ i, IsTileShape P m (shapes i)) ∧
      (∀ i j, i ≠ j → ¬ Congruent (shapes i) (shapes j)) ∧
      (∀ Q, IsTileShape P m Q → ∃ i, Congruent Q (shapes i))

theorem main : Realizes 3 3 ∨ Realizes 4 4 := by
  sorry

end OMA.S_mo_471894
