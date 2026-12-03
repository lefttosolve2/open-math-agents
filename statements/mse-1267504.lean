import Mathlib

/-!
# A cyclic identity: the quotient equals ab + bc + ca

The question asks for a proof that `(a^2 (b-c)^3 + b^2 (c-a)^3 + c^2 (a-b)^3) / ((a-b)(b-c)(c-a)) = ab + bc + ca`.
Formalized here: for reals with `a, b, c` pairwise distinct.

Source: https://math.stackexchange.com/questions/1267504
-/

namespace OMA.S_mse_1267504

theorem main : ∀ a b c : ℝ, a ≠ b → b ≠ c → c ≠ a → (a ^ 2 * (b - c) ^ 3 + b ^ 2 * (c - a) ^ 3 + c ^ 2 * (a - b) ^ 3) / ((a - b) * (b - c) * (c - a)) = a * b + b * c + c * a := by
  sorry

end OMA.S_mse_1267504
