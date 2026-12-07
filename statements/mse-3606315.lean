import Mathlib

/-!
# If U is unitary and U + iI is Hermitian, then U = −iI

The question: `U` is an `n × n` unitary matrix and `U + iI` is Hermitian; prove `U = −iI`. From `(U + iI)ᴴ = U + iI` one gets `Uᴴ = U + 2iI`, so `UᴴU = I` gives `(U + iI)² = 0`. A Hermitian `H` with `HᴴH = H² = 0` is `0`.

Source: https://math.stackexchange.com/questions/3606315
-/

namespace OMA.S_mse_3606315

theorem main : ∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ), U ∈ Matrix.unitaryGroup (Fin n) ℂ → (U + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)).IsHermitian → U = (-Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  sorry

end OMA.S_mse_3606315
