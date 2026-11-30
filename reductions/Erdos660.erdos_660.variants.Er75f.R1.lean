import FormalConjectures.ErdosProblems.«660»

namespace OMA.R_Erdos660_erdos_660_variants_Er75f_R1

open scoped EuclideanGeometry Classical

/--
Reduces Erdős Problem 660 (`variants.Er75f`: convex polyhedron vertices in `ℝ³` determine `≫ n`
distinct distances) to a pure-`ℕ` squared-distance counting inequality `n ≤ K * Dsq.card` for all
`n ≥ N₀` over `Fin n`-indexed vertices, eliminating `c : ℝ`, `Filter.atTop`, and `distinctDistances`.
-/
def H1 : Prop :=
  (∃ K N₀ : ℕ, 1 ≤ K ∧ ∀ n ≥ N₀, ∀ P : Finset ℝ³,
    P.card = n → Erdos660.IsPolyhedronVertices P →
    ∀ e : Fin n ≃ P,
      n ≤ K * ((Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).image
        (fun p => ((e p.1).1.ofLp 0 - (e p.2).1.ofLp 0) ^ 2 +
          ((e p.1).1.ofLp 1 - (e p.2).1.ofLp 1) ^ 2 +
          ((e p.1).1.ofLp 2 - (e p.2).1.ofLp 2) ^ 2)).card) →
  ∃ c > (0 : ℝ), ∀ᶠ n in Filter.atTop, ∀ P : Finset ℝ³,
    P.card = n → Erdos660.IsPolyhedronVertices P →
    c * (n : ℝ) ≤ (distinctDistances P : ℝ)

def H2 : Prop :=
  ∃ K N₀ : ℕ, 1 ≤ K ∧ ∀ n ≥ N₀, ∀ P : Finset ℝ³,
    P.card = n → Erdos660.IsPolyhedronVertices P →
    ∀ e : Fin n ≃ P,
      n ≤ K * ((Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).image
        (fun p => ((e p.1).1.ofLp 0 - (e p.2).1.ofLp 0) ^ 2 +
          ((e p.1).1.ofLp 1 - (e p.2).1.ofLp 1) ^ 2 +
          ((e p.1).1.ofLp 2 - (e p.2).1.ofLp 2) ^ 2)).card

theorem main : H1 → H2 → type_of% @Erdos660.erdos_660.variants.Er75f :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos660_erdos_660_variants_Er75f_R1
