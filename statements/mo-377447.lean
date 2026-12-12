import Mathlib

/-!
# Finding the nearest Apollonian gasket

Source: https://mathoverflow.net/questions/377447 (Manfred Weis)
Credit: @jangsa

The question asks for a minimum-sum displacement for an arbitrary finite set of
points. We state existence of such a minimizer, a prerequisite for returning one.
The variable `x` lists the new centers, so the displacement at index `i` is
`x i - p i`. Different points may be moved by the same vector.

We use the geometric conditions after *i.e.* in the question. Circles have
positive radii. The disks have disjoint interiors and their union covers every
closed edge. The choice of Delaunay triangulation in a tie is existential.
We triangulate in the affine hull of the sites, so a collinear set gives the
path in order along the line. The question imposes no general-position condition.
See also https://doc.cgal.org/latest/Triangulation_2/index.html on dimensions
below two.
-/

namespace OMA.S_mo_377447

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Each undirected edge is recorded once, in increasing order of labels.
Its relative interior contains no site. -/
def Clear {n : ℕ} (x : Fin n → Plane) (i j : Fin n) : Prop :=
  i < j ∧ ∀ k, x k ∉ openSegment ℝ (x i) (x j)

/-- A maximal straight-line triangulation with the empty-circle property.
Distinct edges have disjoint relative interiors, and every remaining clear
segment meets the relative interior of an edge in its own relative interior.
The circle through the endpoints of an edge may contain other sites on its
boundary, which allows a choice of diagonals in cocircular cells. -/
def IsDelaunay {n : ℕ} (x : Fin n → Plane) (E : Fin n → Fin n → Prop) : Prop :=
  (∀ i j, E i j → Clear x i j) ∧
  (∀ i j a b, E i j → E a b → (i ≠ a ∨ j ≠ b) →
    Disjoint (openSegment ℝ (x i) (x j)) (openSegment ℝ (x a) (x b))) ∧
  (∀ i j, Clear x i j → ¬ E i j →
    ∃ a b, E a b ∧ ¬ Disjoint (openSegment ℝ (x i) (x j)) (openSegment ℝ (x a) (x b))) ∧
  ∀ i j, E i j → ∃ c : Plane, dist (x i) c = dist (x j) c ∧ ∀ k, dist (x i) c ≤ dist (x k) c

/-- Coverage is by all disks together, including any disk at a third site. -/
def Feasible {n : ℕ} (x : Fin n → Plane) : Prop :=
  ∃ (r : Fin n → ℝ) (E : Fin n → Fin n → Prop),
    (∀ i, 0 < r i) ∧
    (∀ i j, i ≠ j → r i + r j ≤ dist (x i) (x j)) ∧
    IsDelaunay x E ∧
    ∀ i j, E i j → ∀ z ∈ segment ℝ (x i) (x j), ∃ k, dist z (x k) ≤ r k

noncomputable def cost {n : ℕ} (p x : Fin n → Plane) : ℝ :=
  ∑ i, dist (p i) (x i)

/-- Does every input admit a displacement of minimum total length? -/
theorem main : ∀ (n : ℕ) (p : Fin n → Plane), Function.Injective p →
    ∃ x, Feasible x ∧ ∀ y, Feasible y → cost p x ≤ cost p y := by
  sorry

end OMA.S_mo_377447
