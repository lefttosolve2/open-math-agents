import Mathlib

/-!
# The cube roots of i are −i and ±√3/2 + i/2

The question: find the three complex `z` with `z³ = i`. Stated over `ℂ`: `z³ = i` if and only if `z = −i`, `z = √3/2 + i/2` or `z = −√3/2 + i/2`. Here `z³ − i = (z + i)(z² − iz − 1)` and `z² − iz − 1 = (z − (√3 + i)/2)(z − (−√3 + i)/2)`.

Source: https://math.stackexchange.com/questions/674621
-/

namespace OMA.S_mse_674621

theorem main : ∀ z : ℂ, z ^ 3 = Complex.I ↔ z = -Complex.I ∨ z = (Real.sqrt 3 : ℂ) / 2 + Complex.I / 2 ∨ z = -(Real.sqrt 3 : ℂ) / 2 + Complex.I / 2 := by
  sorry

end OMA.S_mse_674621
