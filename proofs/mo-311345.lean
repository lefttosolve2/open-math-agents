import OMAStatements.S_mo_311345
import Mathlib

/-!
# Proof of mo-311345

Evaluates `P 0` through `P 6` directly from the defining binomial sum via
explicit expansion of `Finset.range` sums and polynomial ring arithmetic.
-/

namespace OMA.P_mo_311345

open OMA.S_mo_311345 Polynomial

theorem main_proof :
    P 0 = 1 ∧ P 1 = X ∧ P 2 = X ^ 2 + 2 ∧ P 3 = X ^ 3 + 3 * X ∧
    P 4 = X ^ 4 + 4 * X ^ 2 + 6 ∧ P 5 = X ^ 5 + 5 * X ^ 3 + 10 * X ∧
    P 6 = X ^ 6 + 6 * X ^ 4 + 15 * X ^ 2 + 20 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · dsimp only [P]
    norm_num only
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [Nat.choose]

end OMA.P_mo_311345

theorem OMA.solution : type_of% @OMA.S_mo_311345.main := OMA.P_mo_311345.main_proof
