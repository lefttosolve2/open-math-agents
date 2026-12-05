import Mathlib

/-!
# Infinitely many repunits divisible by 31

There are infinitely many numbers of the form `111…1` that are divisible by `31`. Formalized with
the repunit with `n` ones written as `∑_{i<n} 10^i`.

Source: https://math.stackexchange.com/questions/1323907
-/

namespace OMA.S_mse_1323907

theorem main : Set.Infinite {n : ℕ | 31 ∣ ∑ i ∈ Finset.range n, 10 ^ i} := by
  sorry

end OMA.S_mse_1323907
