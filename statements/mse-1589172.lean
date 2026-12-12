import Mathlib

/-!
# abc = 1 ⟹ (1+ab)/(1+a) + (1+bc)/(1+b) + (1+ac)/(1+c) ≥ 3

The question: let `a, b, c` be positive real numbers such that `abc = 1`. Prove that `(1 + ab)/(1 + a) + (1 + bc)/(1 + b) + (1 + ac)/(1 + c) ≥ 3`.

Source: https://math.stackexchange.com/questions/1589172
-/

namespace OMA.S_mse_1589172

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a * b * c = 1 → (1 + a * b) / (1 + a) + (1 + b * c) / (1 + b) + (1 + a * c) / (1 + c) ≥ 3 := by
  sorry

end OMA.S_mse_1589172
