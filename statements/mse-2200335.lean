import Mathlib

/-!
# The image of an ideal under a ring homomorphism need not be an ideal

The question: for a ring homomorphism `f : A → B` and an ideal `J` of `A`, is `f(J)` an ideal of `B`? Stated as the answer no, by the counterexample `f : ℤ → ℚ`, `J = 2ℤ`: no ideal of `ℚ` has the image `f(J)` as its underlying set. Such an ideal would contain `2`, hence `1 = (1/2)·2`, but `1` is not the image of an even integer.

Source: https://math.stackexchange.com/questions/2200335
-/

namespace OMA.S_mse_2200335

theorem main : ¬ ∃ I : Ideal ℚ, (I : Set ℚ) = (Int.castRingHom ℚ) '' ((Ideal.span {(2 : ℤ)} : Ideal ℤ) : Set ℤ) := by
  sorry

end OMA.S_mse_2200335
