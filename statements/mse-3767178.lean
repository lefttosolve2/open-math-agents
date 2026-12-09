import Mathlib

/-!
# (12ˣ − 4ˣ)/(9ˣ − 3ˣ) → 1 as x → 0

The question: compute `lim_{x→0} (12ˣ − 4ˣ)/(9ˣ − 3ˣ)`. The limit is `1`: for `x ≠ 0`, `12ˣ − 4ˣ = 4ˣ(3ˣ − 1)` and `9ˣ − 3ˣ = 3ˣ(3ˣ − 1)` with `3ˣ ≠ 1`, so the quotient is `4ˣ/3ˣ → 1`. The powers are real powers (`rpow`), and the limit is taken over `x ≠ 0`.

Source: https://math.stackexchange.com/questions/3767178
-/

namespace OMA.S_mse_3767178

theorem main : Filter.Tendsto (fun x : ℝ => ((12 : ℝ) ^ x - (4 : ℝ) ^ x) / ((9 : ℝ) ^ x - (3 : ℝ) ^ x)) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
  sorry

end OMA.S_mse_3767178
