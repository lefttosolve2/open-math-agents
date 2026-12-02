import Mathlib

/-!
# Among any nine integers, five have a sum divisible by 5

The question asks for a proof that among any nine numbers there are five whose sum is divisible by
`5`. Formalized here for nine integers, as an instance of the Erdős-Ginzburg-Ziv theorem.

Source: https://math.stackexchange.com/questions/1678557
-/

namespace OMA.S_mse_1678557

theorem main : ∀ a : Fin 9 → ℤ, ∃ t : Finset (Fin 9), t.card = 5 ∧ (5 : ℤ) ∣ ∑ i ∈ t, a i := by
  sorry

end OMA.S_mse_1678557
