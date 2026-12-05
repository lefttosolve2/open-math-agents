import Mathlib

/-!
# (a − b)x² + (b − c)x + (c − a) = 0 with equal roots ⟹ 2a = b + c

The question: if both roots of the equation `(a − b)x² + (b − c)x + (c − a) = 0` are equal, prove that `2a = b + c`. Equal roots of the quadratic means its discriminant `(b − c)² − 4(a − b)(c − a)` is zero, which is how it is formalized; the discriminant equals `(b + c − 2a)²`.

Source: https://math.stackexchange.com/questions/270344
-/

namespace OMA.S_mse_270344

theorem main : ∀ a b c : ℝ, discrim (a - b) (b - c) (c - a) = 0 → 2 * a = b + c := by
  sorry

end OMA.S_mse_270344
