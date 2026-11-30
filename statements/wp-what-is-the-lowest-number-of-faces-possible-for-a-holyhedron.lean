import Mathlib

/-!
# What is the lowest number of faces possible for a holyhedron?

Source: https://en.wikipedia.org/wiki/Holyhedron
Credit: @crapimge

The source records the following as an unsolved problem in geometry: what is the lowest number
of faces possible for a holyhedron? A holyhedron, as the source defines it, is a polyhedron in
Euclidean three-dimensional space with only finitely many plane faces, each of which is a closed
connected subset of its plane whose relative interior in that plane is multiply connected; thus
every face contains at least one polygon-shaped hole.

The source records the known examples. None was known until Vinson gave one in 1999 with
78,585,627 faces; Hatch then gave one with 492 faces; the smallest known construction, due to
Jaff, has 476 faces. Whether a holyhedron with fewer faces exists is not known.

The question is stated here as the affirmative assertion that the lowest possible number of
faces is 476, that is, that a 476-face holyhedron exists and that every holyhedron has at least
476 faces. This is the expected answer; it is open. The lower bound is the open half: 476 faces
is only the smallest count attained by a known example.

Conventions:
* A point of space is an element of `Fin 3 → ℝ`.
* A face lies in a plane, here a level set of a nonzero linear functional on space. It is a
  closed connected subset of that plane, and its relative interior in that plane is not simply
  connected. A closed triangular face, whose relative interior in its plane is an open triangle,
  is not a holyhedron face, as intended.
* The relative interior of a face in its plane is required to be nonempty, so that degenerate
  faces, such as single points or segments, are not faces.
* The faces are the planar pieces of the boundary: their relative interiors are pairwise
  disjoint, and their union is the boundary of the body, which is compact, connected and has
  nonempty interior. The body is the three-dimensional solid bounded by the faces.
-/

open Set

namespace OMA.S_wp_what_is_the_lowest_number_of_faces_possible_for_a_holyhedron

/-- Points of Euclidean three-dimensional space. -/
abbrev Point : Type := Fin 3 → ℝ

/-- A subset of space is a plane if it is a level set of a nonzero linear functional. -/
def IsPlane (P : Set Point) : Prop :=
  ∃ L : Point →ₗ[ℝ] ℝ, L ≠ 0 ∧ ∃ c : ℝ, P = {x | L x = c}

/-- The relative interior of a subset `F` of a set `P`, taken inside `P`: the points of `F`
that have a neighbourhood in `P` contained in `F`. For a face lying in a plane `P` this is
its relative interior in that plane. -/
def relInterior (F P : Set Point) : Set Point :=
  {x | x ∈ F ∧ ∃ U : Set Point, IsOpen U ∧ x ∈ U ∧ U ∩ P ⊆ F}

/-- A holyhedron, in the sense of the source: a compact solid body in three-dimensional space
whose boundary is a finite union of closed connected plane faces, each of which has a multiply
connected relative interior in its plane, so each face contains at least one hole. -/
structure Holyhedron where
  /-- The number of faces. -/
  numFaces : ℕ
  /-- The faces of the body. -/
  face : Fin numFaces → Set Point
  /-- The plane carrying each face. -/
  plane : Fin numFaces → Set Point
  /-- Each carrying set is a plane. -/
  isPlane_plane : ∀ i, IsPlane (plane i)
  /-- Each face lies in its plane. -/
  face_subset_plane : ∀ i, face i ⊆ plane i
  /-- Each face is closed. -/
  face_closed : ∀ i, IsClosed (face i)
  /-- Each face is connected. -/
  face_connected : ∀ i, IsConnected (face i)
  /-- A face has nonempty relative interior in its plane. -/
  face_relInterior_nonempty : ∀ i, (relInterior (face i) (plane i)).Nonempty
  /-- The relative interior of a face in its plane is multiply connected, so the face has a hole. -/
  face_holed : ∀ i, ¬ IsSimplyConnected (relInterior (face i) (plane i))
  /-- Distinct faces are distinct pieces of the boundary. -/
  face_relInterior_disjoint :
    ∀ i j : Fin numFaces, i ≠ j →
      Disjoint (relInterior (face i) (plane i)) (relInterior (face j) (plane j))
  /-- The solid body bounded by the faces. -/
  body : Set Point
  /-- The body is connected. -/
  body_connected : IsConnected body
  /-- The body is compact, so it has finitely many faces. -/
  body_compact : IsCompact body
  /-- The body is three-dimensional. -/
  body_interior_nonempty : (interior body).Nonempty
  /-- The faces cover exactly the boundary of the body. -/
  face_iUnion_eq_frontier : frontier body = ⋃ i, face i

/-- The set of numbers of faces of holyhedra. -/
def FaceCounts : Set ℕ := {n : ℕ | ∃ H : Holyhedron, H.numFaces = n}

/-- The lowest number of faces of a holyhedron is 476: a 476-face holyhedron exists, and every
holyhedron has at least 476 faces. -/
theorem main : IsLeast FaceCounts 476 := by
  sorry

end OMA.S_wp_what_is_the_lowest_number_of_faces_possible_for_a_holyhedron
