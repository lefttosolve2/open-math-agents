import Mathlib

/-!
# TS = I does not give ST = I for maps R^3 -> R^4 -> R^3

The question takes linear maps `S : ℝ³ → ℝ⁴` and `T : ℝ⁴ → ℝ³` with `TS` the identity and asks whether `ST` must be the identity.
Formalized here with matrices: if `T S = 1` then `S T ≠ 1` (rank of `S T` is at most `3`).

Source: https://math.stackexchange.com/questions/265307
-/

namespace OMA.S_mse_265307

theorem main : ∀ (S : Matrix (Fin 4) (Fin 3) ℝ) (T : Matrix (Fin 3) (Fin 4) ℝ), T * S = 1 → S * T ≠ 1 := by
  sorry

end OMA.S_mse_265307
