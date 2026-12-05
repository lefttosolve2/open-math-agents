import FormalConjectures.ErdosProblems.«97»

-- Reduction Erdos97.erdos_97.R3 of Erdős Problem 97
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Minimum-Order & Two-Circle Codegree-`≤ 2` Reduction of Erdős Problem 97

Extracts the exact circle-incidence structure from any nonempty finite set `A : Finset ℝ²`
satisfying `Erdos97.HasNEquidistantProperty 4 A`:

1. `H1`: **5-Point Lower Bound & Two-Circle Codegree-`≤ 2` Bridge** — for every nonempty
   `A : Finset ℝ²` with `Erdos97.HasNEquidistantProperty 4 A`, we have `5 ≤ A.card` and there
   exists a radius assignment `r : ℝ² → ℝ` such that every `p ∈ A` has `0 < r p`, at least `4`
   points of `A` on the circle `C(p, r p)`, and any two distinct centers `p ≠ q ∈ A` share at
   most `2` points in `C(p, r p) ∩ C(q, r q) ∩ A` (the planar two-circle intersection theorem
   for arbitrary positive radii).
2. `H2`: **Codegree-`≤ 2` Circle-Incidence Convex-Polygon Core** — no convex-independent set
   `A : Finset ℝ²` of size `≥ 5` admits such a radius assignment `r : ℝ² → ℝ`.
-/

namespace OMA.R_Erdos97_erdos_97_R3

open EuclideanGeometry Finset
open scoped Classical

/-- 5-point lower bound and planar two-circle codegree-`≤ 2` bridge for any nonempty finite set
with the 4-equidistant property. -/
def H1 : Prop :=
  ∀ A : Finset ℝ², A.Nonempty → Erdos97.HasNEquidistantProperty 4 A →
    5 ≤ A.card ∧ ∃ r : ℝ² → ℝ,
      (∀ p ∈ A, 0 < r p ∧ 4 ≤ (A.filter fun q => dist p q = r p).card) ∧
      (∀ p ∈ A, ∀ q ∈ A, p ≠ q →
        ((A.filter fun x => dist p x = r p) ∩ (A.filter fun x => dist q x = r q)).card ≤ 2)

/-- Codegree-`≤ 2` circle-incidence convex-polygon core: no convex-independent set of at least
5 points in `ℝ²` admits positive radii `r p` with `≥ 4` equidistant points per center and
pairwise circle codegree `≤ 2`. -/
def H2 : Prop :=
  ∀ A : Finset ℝ², 5 ≤ A.card → ConvexIndep (A : Set ℝ²) →
    ¬ ∃ r : ℝ² → ℝ,
      (∀ p ∈ A, 0 < r p ∧ 4 ≤ (A.filter fun q => dist p q = r p).card) ∧
      (∀ p ∈ A, ∀ q ∈ A, p ≠ q →
        ((A.filter fun x => dist p x = r p) ∩ (A.filter fun x => dist q x = r q)).card ≤ 2)

theorem main : H1 → H2 → type_of% @Erdos97.erdos_97 := by
  intro h1 h2 A hne hconv heq
  obtain ⟨h5, hr⟩ := h1 A hne heq
  exact h2 A h5 hconv hr

end OMA.R_Erdos97_erdos_97_R3
