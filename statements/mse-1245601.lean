import Mathlib

/-!
# The commutators AB − BA do not span the n × n matrices

The question: for a field `F`, let `W` be the subspace of `Mₙ(F)` spanned by all `AB − BA`; prove `dim W < n²`. Stated for `n ≥ 1` as `W ≠ Mₙ(F)`, which is equivalent in finite dimension. Every `AB − BA` has trace `0`, so `W` lies in the kernel of the trace; the matrix unit `E₀₀` has trace `1`, so it is not in `W`.

Source: https://math.stackexchange.com/questions/1245601
-/

namespace OMA.S_mse_1245601

theorem main : ∀ (F : Type) [Field F] (n : ℕ), 0 < n → Submodule.span F {M : Matrix (Fin n) (Fin n) F | ∃ A B : Matrix (Fin n) (Fin n) F, M = A * B - B * A} ≠ ⊤ := by
  sorry

end OMA.S_mse_1245601
