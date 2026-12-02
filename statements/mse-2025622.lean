import Mathlib

/-!
# A proper subspace of ℂⁿ is killed by a nonzero linear functional

The question asks for a proof that if `M` is a proper subspace of `ℂ^n`, there is a nonzero linear functional `f` with `f(M) = 0`.
Formalized here: for a subspace `M ≠ ⊤` of `Fin n → ℂ`, some nonzero `ℂ`-linear map `f : (Fin n → ℂ) → ℂ` vanishes on `M`.

Source: https://math.stackexchange.com/questions/2025622
-/

namespace OMA.S_mse_2025622

theorem main : ∀ (n : ℕ) (M : Submodule ℂ (Fin n → ℂ)), M ≠ ⊤ → ∃ f : (Fin n → ℂ) →ₗ[ℂ] ℂ, f ≠ 0 ∧ ∀ x ∈ M, f x = 0 := by
  sorry

end OMA.S_mse_2025622
