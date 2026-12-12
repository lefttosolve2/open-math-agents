import Mathlib

/-!
# Any two open intervals are equinumerous

The question (Lay, Exercise 8.4.b): prove that any two open intervals are equinumerous. The statement takes bounded intervals `(a, b)` and `(c, d)` with `a < b`, `c < d`. The affine map `x ↦ c + (x − a)(d − c)/(b − a)` is a bijection, with inverse `y ↦ a + (y − c)(b − a)/(d − c)`.

Source: https://math.stackexchange.com/questions/3112675
-/

namespace OMA.S_mse_3112675

theorem main : ∀ a b c d : ℝ, a < b → c < d → Nonempty (Set.Ioo a b ≃ Set.Ioo c d) := by
  sorry

end OMA.S_mse_3112675
