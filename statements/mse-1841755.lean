import Mathlib

/-!
# a * b = a^2 - ab + b^2 is not associative

The question asks how to prove that `a * b = a^2 - ab + b^2` is associative. It is not.
Formalized here: the associativity law `(a*b)*c = a*(b*c)` fails for some reals (counterexample `2, 1, 0`).

Source: https://math.stackexchange.com/questions/1841755
-/

namespace OMA.S_mse_1841755

theorem main : ¬ ∀ a b c : ℝ, (a ^ 2 - a * b + b ^ 2) ^ 2 - (a ^ 2 - a * b + b ^ 2) * c + c ^ 2 = a ^ 2 - a * (b ^ 2 - b * c + c ^ 2) + (b ^ 2 - b * c + c ^ 2) ^ 2 := by
  sorry

end OMA.S_mse_1841755
