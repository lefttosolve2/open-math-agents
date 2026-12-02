import Mathlib

/-!
# A car worth 21,000 euro losing 5% a year, after 6 years

The question asks what a car costing `21000` euro costs after `6` years if it loses `5%` of its value each year.
Formalized here: `21000 * (1 - 5/100)^6 = 15436929703125 / 1000000000` (that is `15436.929703125`).

Source: https://math.stackexchange.com/questions/2029642
-/

namespace OMA.S_mse_2029642

theorem main : (21000 : ℚ) * (1 - 5 / 100) ^ 6 = 15436929703125 / 1000000000 := by
  sorry

end OMA.S_mse_2029642
