import Mathlib

/-!
# A nonzero linear map L : V → ℝ on an n-dimensional space has kernel of dimension n − 1

The question: let `V` be an `n`-dimensional vector space and `L : V → ℝ` linear; show that `dim ker L = n − 1`. This needs `L ≠ 0` (for `L = 0` the kernel is all of `V`), which is added here; `V` is a real vector space. By rank-nullity, `dim range L + dim ker L = n`, and `range L` is a nonzero subspace of `ℝ`, so it has dimension `1`.

Source: https://math.stackexchange.com/questions/706322
-/

namespace OMA.S_mse_706322

theorem main : ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V], Module.finrank ℝ V = n → ∀ L : V →ₗ[ℝ] ℝ, L ≠ 0 → Module.finrank ℝ (LinearMap.ker L) = n - 1 := by
  sorry

end OMA.S_mse_706322
