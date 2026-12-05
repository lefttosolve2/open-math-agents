import FormalConjectures.ErdosProblems.«97»

-- Reduction Erdos97.erdos_97.variants.k_equidistant.R3 of Erdős Problem 97 (`k`-equidistant)
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Minimum-Order & Two-Circle Codegree-`≤ 2` Reduction of Erdős Problem 97 (`k`-Equidistant)

Reduces the general `k`-equidistant convex-polygon conjecture
(`∃ k, ∀ A : Finset ℝ², A.Nonempty → ConvexIndep A → ¬ HasNEquidistantProperty k A`)
to a circle-incidence system with explicit size bound `k + 1 ≤ A.card` and pairwise circle
codegree `≤ 2`:

1. `H1`: **Order Bound & Two-Circle Codegree-`≤ 2` Bridge** — for every `k ≥ 1` and every
   nonempty `A : Finset ℝ²` with `HasNEquidistantProperty k A`, we have `k + 1 ≤ A.card` and
   a radius assignment `r : ℝ² → ℝ` with `0 < r p`, at least `k` points on each circle `C(p, r p)`,
   and pairwise circle intersection `|C(p, r p) ∩ C(q, r q) ∩ A| ≤ 2` for all `p ≠ q ∈ A`.
2. `H2`: **Uniform-`k` Codegree-`≤ 2` Convex Circle-Incidence Core** — there exists `k ≥ 1`
   such that no convex-independent `A : Finset ℝ²` with `k + 1 ≤ A.card` admits such a radius
   assignment.
-/

namespace OMA.R_Erdos97_erdos_97_variants_k_equidistant_R3

open EuclideanGeometry Finset
open scoped Classical

/-- Order bound (`k + 1 ≤ |A|`) and planar two-circle codegree-`≤ 2` bridge for any `k ≥ 1`
and nonempty finite set with the `k`-equidistant property. -/
def H1 : Prop :=
  ∀ (k : ℕ) (A : Finset ℝ²), 1 ≤ k → A.Nonempty → Erdos97.HasNEquidistantProperty k A →
    k + 1 ≤ A.card ∧ ∃ r : ℝ² → ℝ,
      (∀ p ∈ A, 0 < r p ∧ k ≤ (A.filter fun q => dist p q = r p).card) ∧
      (∀ p ∈ A, ∀ q ∈ A, p ≠ q →
        ((A.filter fun x => dist p x = r p) ∩ (A.filter fun x => dist q x = r q)).card ≤ 2)

/-- Uniform-`k` codegree-`≤ 2` convex circle-incidence core. -/
def H2 : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ∀ A : Finset ℝ², k + 1 ≤ A.card → ConvexIndep (A : Set ℝ²) →
    ¬ ∃ r : ℝ² → ℝ,
      (∀ p ∈ A, 0 < r p ∧ k ≤ (A.filter fun q => dist p q = r p).card) ∧
      (∀ p ∈ A, ∀ q ∈ A, p ≠ q →
        ((A.filter fun x => dist p x = r p) ∩ (A.filter fun x => dist q x = r q)).card ≤ 2)

theorem main : H1 → H2 → type_of% @Erdos97.erdos_97.variants.k_equidistant := by
  rintro h1 ⟨k, hk1, h2⟩
  refine ⟨k, fun A hne hconv heq => ?_⟩
  obtain ⟨hkcard, hr⟩ := h1 k A hk1 hne heq
  exact h2 A hkcard hconv hr

end OMA.R_Erdos97_erdos_97_variants_k_equidistant_R3
