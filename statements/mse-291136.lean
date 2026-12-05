import Mathlib

/-!
# ⌊a²/2⌋ is even for every integer a

The question: prove that `⌊a²/2⌋` is even for all `a ∈ ℤ`. In Lean, integer division `a ^ 2 / 2` by the positive number `2` rounds down, so it is `⌊a²/2⌋`.

Source: https://math.stackexchange.com/questions/291136
-/

namespace OMA.S_mse_291136

theorem main : ∀ a : ℤ, Even (a ^ 2 / 2) := by
  sorry

end OMA.S_mse_291136
