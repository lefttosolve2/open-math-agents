import Mathlib

/-!
# If a is algebraic over F then a^2 is algebraic over F

The question asks for a proof that if `α` is algebraic over `F` then `α^2` is algebraic over `F`.
Formalized here: that statement for a field extension `K / F`.

Source: https://math.stackexchange.com/questions/2134468
-/

namespace OMA.S_mse_2134468

theorem main : ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (a : K), IsAlgebraic F a → IsAlgebraic F (a ^ 2) := by
  sorry

end OMA.S_mse_2134468
