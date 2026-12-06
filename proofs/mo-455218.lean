import OMAStatements.S_mo_455218
import Mathlib

/-!
# Proof of mo-455218

Certifies that the explicit 30-bit prefix `exampleBits` contains every `n`-bit
word in its initial `2^(n+1)` bits for `n = 1, 2, 3` by case splitting on `n`
and deciding the finite search directly.
-/

namespace OMA.P_mo_455218

open OMA.S_mo_455218

theorem main_proof : ∀ n : ℕ, 1 ≤ n → n ≤ 3 → ∀ w : Fin n → Fin 2,
    ∃ i ∈ Finset.range (2 ^ (n + 1) - n + 1),
      ∀ j : Fin n, exampleBits.getD (i + j) 0 = (w j : ℕ) := by
  intro n hn1 hn3
  interval_cases n <;> decide +kernel

end OMA.P_mo_455218

theorem OMA.solution : type_of% @OMA.S_mo_455218.main := OMA.P_mo_455218.main_proof
