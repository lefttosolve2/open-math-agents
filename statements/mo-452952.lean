import Mathlib

/-!
# Circular sequence of equilateral right triangular prisms that intersect nicely

Source: https://mathoverflow.net/questions/452952 (Daniel Asimov)
Credit: @stevedean-ai

Let `P` be the compact 3D right prism in `ℝ³` given by the Cartesian product of a 2D closed
equilateral triangle of side length `1` and the closed unit interval `[0, 1]`.
Two congruent copies `P'`, `P''` of `P` in `ℝ³` intersect nicely if:
(a) their intersection `P' ∩ P''` is a common square face of both prisms, and
(b) they are rotated 90 degrees with respect to one another (equivalently, their prism axes
    along the unit-interval factor are orthogonal).

Primary question: does there exist a positive integer `n` and a family of congruent copies
`{P_j | j ∈ ZMod n}` such that for every `j`, `P_j` and `P_{j+1}` intersect nicely, and for
all `j, k ∈ ZMod n` at cyclic distance at least `4` (`4 ≤ (j - k).val` and `4 ≤ (k - j).val`),
`P_j ∩ P_k = ∅`?
-/

namespace OMA.S_mo_452952

/-- Ambient Euclidean 3-space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The standard compact right prism in `ℝ³`: the Cartesian product of the closed equilateral
triangle with vertices `(0, 0)`, `(1, 0)`, `(1/2, √3/2)` and the closed unit interval `[0, 1]`. -/
def standardPrism : Set E3 :=
  {x | ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧
    x 0 = v + w / 2 ∧ x 1 = Real.sqrt 3 / 2 * w ∧ 0 ≤ x 2 ∧ x 2 ≤ 1}

/-- The three unit square faces of `standardPrism`, indexed by `Fin 3`. -/
def squareFace (k : Fin 3) : Set E3 :=
  match k with
  | ⟨0, _⟩ => {x | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x 0 = t ∧ x 1 = 0 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1}
  | ⟨1, _⟩ => {x | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      x 0 = 1 - t / 2 ∧ x 1 = Real.sqrt 3 / 2 * t ∧ 0 ≤ x 2 ∧ x 2 ≤ 1}
  | ⟨2, _⟩ => {x | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      x 0 = t / 2 ∧ x 1 = Real.sqrt 3 / 2 * t ∧ 0 ≤ x 2 ∧ x 2 ≤ 1}

/-- The unit direction vector along the prism axis of a congruent copy `g '' standardPrism`. -/
noncomputable def prismAxis (g : E3 ≃ᵢ E3) : E3 :=
  g (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) - g 0

/-- Two congruent copies of `standardPrism` (represented by rigid motions `g₁, g₂ : E3 ≃ᵢ E3`)
intersect nicely if their intersection is a common square face and their prism axes are
orthogonal (rotated 90 degrees with respect to one another). -/
def IntersectNicely (g₁ g₂ : E3 ≃ᵢ E3) : Prop :=
  (∃ k₁ k₂ : Fin 3,
    g₁ '' standardPrism ∩ g₂ '' standardPrism = g₁ '' squareFace k₁ ∧
    g₁ '' squareFace k₁ = g₂ '' squareFace k₂) ∧
  inner ℝ (prismAxis g₁) (prismAxis g₂) = 0

/-- Existence of a circular sequence of `n > 0` congruent equilateral right triangular prisms
in `ℝ³` such that consecutive prisms (mod `n`) intersect nicely and any two prisms at cyclic
distance at least `4` are disjoint. -/
theorem main :
    ∃ (n : ℕ) (_ : 0 < n) (g : ZMod n → (E3 ≃ᵢ E3)),
      (∀ j : ZMod n, IntersectNicely (g j) (g (j + 1))) ∧
      (∀ j k : ZMod n, 4 ≤ (j - k).val → 4 ≤ (k - j).val →
        g j '' standardPrism ∩ g k '' standardPrism = ∅) := by
  sorry

end OMA.S_mo_452952

