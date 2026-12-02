import Mathlib

/-!
# Number of triples A < B < C in 1..10

The question asks for the number of ways to choose integers `A < B < C` between `1` and `10`.
Formalized here: the number of triples `(A, B, C)` in `{1,…,10}³` with `A < B < C` is `120`.

Source: https://math.stackexchange.com/questions/1481637
-/

namespace OMA.S_mse_1481637

theorem main : (Finset.filter (fun x : ℕ × ℕ × ℕ => x.1 < x.2.1 ∧ x.2.1 < x.2.2) (Finset.Icc 1 10 ×ˢ Finset.Icc 1 10 ×ˢ Finset.Icc 1 10)).card = 120 := by
  sorry

end OMA.S_mse_1481637
