import Mathlib

/-!
# Sum of the squares of 6 consecutive naturals has remainder 7 mod 12

The question asks to prove by induction that `a_n = Σ_{i=0}^{5} (n+i)²` leaves remainder `7` modulo `12` for every natural `n`.
Formalized here: `(Σ i in range 6, (n + i)^2) % 12 = 7` for every natural number `n`.

Source: https://math.stackexchange.com/questions/755454
-/

namespace OMA.S_mse_755454

theorem main : ∀ n : ℕ, (∑ i ∈ Finset.range 6, (n + i) ^ 2) % 12 = 7 := by
  sorry

end OMA.S_mse_755454
