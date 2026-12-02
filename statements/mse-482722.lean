import Mathlib

/-!
# Pigeonhole: 100 whole numbers contain 15 with all pairwise differences divisible by 7

The question asks how to prove with the pigeonhole principle that among `100` whole numbers one can choose
`15` of them so that the difference of any two is divisible by `7`.
Formalized here: for any `f : Fin 100 → ℤ` there is a set `S` of at least `15` indices such that `7`
divides `f i - f j` for all `i, j ∈ S`.

Source: https://math.stackexchange.com/questions/482722
-/

namespace OMA.S_mse_482722

theorem main : ∀ f : Fin 100 → ℤ, ∃ S : Finset (Fin 100), 15 ≤ S.card ∧
    ∀ i ∈ S, ∀ j ∈ S, (7 : ℤ) ∣ f i - f j := by
  sorry

end OMA.S_mse_482722
