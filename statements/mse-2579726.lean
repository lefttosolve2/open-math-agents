import Mathlib

/-!
# Grass and cows: the group has 40 cows

The question: grass grows at a constant rate; 17 cows eat the field in 30 days, 19 cows in 24 days; a group of cows eats for 6 days, then 4 are sold and the rest finish in 2 more days. How many cows were in the group? Stated with real unknowns: initial grass `i`, daily growth `g`, daily eating per cow `c > 0`, group size `n`; given the two field equations, the third holds if and only if `n = 40`. The first two give `g = 9c` and `i = 240c`.

Source: https://math.stackexchange.com/questions/2579726
-/

namespace OMA.S_mse_2579726

theorem main : ∀ i g c n : ℝ, 0 < c → i + 30 * g = 17 * 30 * c → i + 24 * g = 19 * 24 * c → (i + 8 * g = 6 * n * c + 2 * (n - 4) * c ↔ n = 40) := by
  sorry

end OMA.S_mse_2579726
