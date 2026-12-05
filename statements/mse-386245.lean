import Mathlib

/-!
# If AB = I_m for A an m×n and B an n×m matrix then n ≥ m

The question asks, for `A ∈ M_{m×n}(F)` and `B ∈ M_{n×m}(F)` with `AB = I_m`, how to see that `n ≥ m`.
Formalized here: for matrices over a field, `A * B = 1` implies `m ≤ n`.

Source: https://math.stackexchange.com/questions/386245
-/

namespace OMA.S_mse_386245

theorem main : ∀ (F : Type) [Field F] (m n : ℕ) (A : Matrix (Fin m) (Fin n) F) (B : Matrix (Fin n) (Fin m) F),
    A * B = 1 → m ≤ n := by
  sorry

end OMA.S_mse_386245
