import Mathlib

/-!
# MathOverflow 100612

If `U ⊆ ℝⁿ` is open and contractible, and there is a continuous function
`f : U → ℝ` with a unique minimum point and path-connected level sets, is `U`
homeomorphic to `ℝⁿ`?

Source: https://mathoverflow.net/questions/100612
-- Credit: @max-otc
-/

namespace OMA.S_mo_100612

open Set

theorem main : ∀ (n : ℕ) (U : Set (Fin n → ℝ)),
    IsOpen U → ContractibleSpace U →
    ∀ f : U → ℝ, Continuous f →
      (∃ x₀ : U, IsMinOn f Set.univ x₀ ∧ ∀ x : U, IsMinOn f Set.univ x → x = x₀) →
      (∀ a ∈ Set.range f, IsPathConnected {x : U | f x = a}) →
      Nonempty (U ≃ₜ (Fin n → ℝ)) := by
  sorry

end OMA.S_mo_100612
