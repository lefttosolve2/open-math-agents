import Mathlib

/-!
# Sum of all four-digit numbers with distinct digits from 1 to 5

Find the sum of all distinct four-digit numbers formed from the digits `1, 2, 3, 4, 5`, each digit
used at most once. Numbers are coded as injective functions `Fin 4 → Fin 5` (digit `f i + 1` in place
`10^i`). The sum is `399960`.

Source: https://math.stackexchange.com/questions/2119648
-/

namespace OMA.S_mse_2119648

theorem main : (∑ f ∈ (Finset.univ : Finset (Fin 4 → Fin 5)).filter Function.Injective,
    ∑ i : Fin 4, ((f i : ℕ) + 1) * 10 ^ (i : ℕ)) = 399960 := by
  sorry

end OMA.S_mse_2119648
