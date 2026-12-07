import Mathlib

/-!
# For an associative commutative operation, the idempotents are closed under it

The question: `*` is an associative and commutative binary operation on `S` and `H = {a ∈ S : a * a = a}`; show that `H` is closed under `*`. `(ab)(ab) = a(b(ab)) = a((ab)b) = a(a(bb)) = (aa)(bb) = ab`.

Source: https://math.stackexchange.com/questions/106737
-/

namespace OMA.S_mse_106737

theorem main : ∀ (S : Type) (op : S → S → S), (∀ a b c : S, op (op a b) c = op a (op b c)) → (∀ a b : S, op a b = op b a) → ∀ a b : S, op a a = a → op b b = b → op (op a b) (op a b) = op a b := by
  sorry

end OMA.S_mse_106737
