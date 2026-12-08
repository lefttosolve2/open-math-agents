import Mathlib

/-!
# A commutative binary operation need not be associative

The question: does commutativity of a binary operation imply associativity, and are there commutative non-associative structures? No: on `ℤ`, `a ∗ b = −(a + b)` is commutative, but `(1 ∗ 0) ∗ 0 = 1` while `1 ∗ (0 ∗ 0) = −1`.

Source: https://math.stackexchange.com/questions/160945
-/

namespace OMA.S_mse_160945

theorem main : ¬ ∀ (α : Type) (op : α → α → α), (∀ a b, op a b = op b a) → ∀ a b c, op (op a b) c = op a (op b c) := by
  sorry

end OMA.S_mse_160945
