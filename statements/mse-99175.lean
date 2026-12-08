import Mathlib

/-!
# AB − BA = I has no solution in characteristic zero, but has one over ZMod 2

The question: `AB − BA = I` has no solution among `n × n` real or complex matrices; is there a field over which it has one? Stated: over every field of characteristic zero (so over `ℝ` and `ℂ`) there is no solution for `n ≥ 1`, since the trace of `AB − BA` is `0` and the trace of `I` is `n ≠ 0`; and over the field `ZMod 2` the `2 × 2` matrices `A = [[0, 1], [0, 0]]`, `B = [[0, 0], [1, 0]]` satisfy `AB − BA = I`.

Source: https://math.stackexchange.com/questions/99175
-/

namespace OMA.S_mse_99175

theorem main : (∀ (K : Type) [Field K] [CharZero K] (n : ℕ), 0 < n → ∀ A B : Matrix (Fin n) (Fin n) K, A * B - B * A ≠ 1) ∧ ∃ A B : Matrix (Fin 2) (Fin 2) (ZMod 2), A * B - B * A = 1 := by
  sorry

end OMA.S_mse_99175
