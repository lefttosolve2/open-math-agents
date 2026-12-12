import Mathlib

/-!
# Naturals with exactly one digit 7 form a countably infinite set

The question asks to prove that the set of natural numbers whose base-10 representation has exactly one digit equal to 7 is countably infinite.

Source: https://math.stackexchange.com/questions/2522600
-/

namespace OMA.S_mse_2522600

theorem main : Set.Infinite {n : ℕ | (Nat.digits 10 n).count 7 = 1} ∧ Set.Countable {n : ℕ | (Nat.digits 10 n).count 7 = 1} := by
  sorry

end OMA.S_mse_2522600
