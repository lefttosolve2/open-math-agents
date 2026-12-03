import Mathlib

/-!
# Triangle inequality for the max metric on R²

The question asks for the triangle inequality of the Cartesian product with the max function.
Formalized here: `max(|x1-z1|, |x2-z2|) ≤ max(|x1-y1|, |x2-y2|) + max(|y1-z1|, |y2-z2|)`.

Source: https://math.stackexchange.com/questions/1723370
-/

namespace OMA.S_mse_1723370

theorem main : ∀ x1 x2 y1 y2 z1 z2 : ℝ, max |x1 - z1| |x2 - z2| ≤ max |x1 - y1| |x2 - y2| + max |y1 - z1| |y2 - z2| := by
  sorry

end OMA.S_mse_1723370
