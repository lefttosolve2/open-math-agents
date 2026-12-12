import Mathlib

/-!
# For self-adjoint T and S, TS is self-adjoint iff TS = ST

The question: `T` and `S` are self-adjoint operators on an inner product space `V`; show that `TS` is self-adjoint iff `TS = ST`. Real or complex scalars (`RCLike`); self-adjoint is read as symmetric, `⟨Tx, y⟩ = ⟨x, Ty⟩`, since `V` need not be finite-dimensional. Always `⟨TSx, y⟩ = ⟨x, STy⟩`.

Source: https://math.stackexchange.com/questions/4437713
-/

namespace OMA.S_mse_4437713

theorem main : ∀ (𝕜 V : Type) [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] (T S : V →ₗ[𝕜] V), T.IsSymmetric → S.IsSymmetric → ((T ∘ₗ S).IsSymmetric ↔ T ∘ₗ S = S ∘ₗ T) := by
  sorry

end OMA.S_mse_4437713
