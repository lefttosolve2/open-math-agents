import Mathlib

/-!
# {{a}, b} = {{c}, d} iff a = c and b = d is false

The question asks to prove or disprove `{{a}, b} = {{c}, d} ⟺ a = c ∧ b = d`.
Formalized here in the typed setting (`a, c : ℕ`, `b, d : Set ℕ`): the equivalence does not hold for all choices (take `a = 0`, `c = 1`, `b = {1}`, `d = {0}`).

Source: https://math.stackexchange.com/questions/1077939
-/

namespace OMA.S_mse_1077939

theorem main : ¬ ∀ (a c : ℕ) (b d : Set ℕ), ({{a}, b} : Set (Set ℕ)) = {{c}, d} ↔ (a = c ∧ b = d) := by
  sorry

end OMA.S_mse_1077939
