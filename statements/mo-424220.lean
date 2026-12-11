import Mathlib

/-!
# Infinite-rank surface intersection pairings cannot be perfect

Ryan Budney gives a dimension obstruction to surjectivity in
https://mathoverflow.net/questions/424220. Whenever real first homology has
infinite rank, its full algebraic dual has strictly larger rank. Thus the map
induced by any bilinear pairing on that homology, including an intersection
pairing, fails to be surjective.
-/

namespace OMA.S_mo_424220

open AlgebraicTopology Cardinal

noncomputable abbrev FirstHomology (X : TopCat.{0}) : ModuleCat ℝ :=
  ((singularHomologyFunctor (ModuleCat ℝ) 1).obj (ModuleCat.of ℝ ℝ)).obj X

theorem main :
    ∀ (X : TopCat.{0}), ℵ₀ ≤ Module.rank ℝ (FirstHomology X) →
      ∀ B : (FirstHomology X) →ₗ[ℝ] Module.Dual ℝ (FirstHomology X),
        ¬ Function.Surjective B := by
  sorry

end OMA.S_mo_424220
