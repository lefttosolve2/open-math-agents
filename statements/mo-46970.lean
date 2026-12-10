import Mathlib

namespace OMA.S_mo_46970

/-!
MathOverflow 46970: Proofs of the uncountability of the reals
https://mathoverflow.net/questions/46970

The set of real numbers `ℝ` is uncountable: there is no surjective function `ℕ → ℝ`.
-/

theorem main :
    ¬ ∃ f : ℕ → ℝ, Function.Surjective f := by
  sorry

end OMA.S_mo_46970
