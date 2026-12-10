import Mathlib

namespace OMA.S_mo_95711

/-- The Basel problem: the series `∑_{n=1}^∞ 1 / n^2` converges to `π^2 / 6`
(in Lean's `ℕ`-indexed sum, the `n = 0` term is `1 / 0^2 = 0`). -/
theorem main :
    HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
  sorry

end OMA.S_mo_95711
