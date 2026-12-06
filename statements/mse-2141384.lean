import Mathlib

/-!
# If T³ = 0, then T is singular, and T²v ≠ 0 makes v, Tv, T²v independent

The question: assume `T³(v) = 0` for all `v`. (a) Prove `T` is singular. (b) If also `T²(v) ≠ 0`, prove that `αv + βT(v) + γT²(v) = 0` forces `α = β = γ = 0`. Formalized for a linear map on a real vector space; singular is read as not injective. Added hypothesis: the space is nontrivial, since on the zero space `T` is invertible. (a) An injective `T` makes `T³ = 0` injective. (b) Apply `T²`, then `T`, to the relation.

Source: https://math.stackexchange.com/questions/2141384
-/

namespace OMA.S_mse_2141384

theorem main : ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [Nontrivial V] (T : V →ₗ[ℝ] V), (∀ v, T (T (T v)) = 0) → ¬ Function.Injective T ∧ ∀ (v : V) (a b c : ℝ), T (T v) ≠ 0 → a • v + b • T v + c • T (T v) = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
  sorry

end OMA.S_mse_2141384
