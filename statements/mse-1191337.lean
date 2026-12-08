import Mathlib

/-!
# Five consecutive positive integers none of which is squarefree

The question: is there a run of `5` consecutive positive integers none of which is squarefree? Yes: `844 = 2² · 211`, `845 = 13² · 5`, `846 = 3² · 94`, `847 = 11² · 7`, `848 = 2² · 212`.

Source: https://math.stackexchange.com/questions/1191337
-/

namespace OMA.S_mse_1191337

theorem main : ∃ n : ℕ, 0 < n ∧ ∀ i < 5, ¬ Squarefree (n + i) := by
  sorry

end OMA.S_mse_1191337
