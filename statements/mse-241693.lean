import Mathlib

/-!
# (tan x − sin x)/sin³x → 1/2 as x → 0

The question: find `lim_{x→0} (tan x − sin x)/sin³x` without series or l'Hôpital. The limit is `1/2`: for small `x ≠ 0`, `tan x − sin x = sin x (1 − cos x)/cos x` and `sin²x = (1 − cos x)(1 + cos x)`, so the quotient equals `1/(cos x (1 + cos x)) → 1/2`. The limit is taken over `x ≠ 0`.

Source: https://math.stackexchange.com/questions/241693
-/

namespace OMA.S_mse_241693

theorem main : Filter.Tendsto (fun x : ℝ => (Real.tan x - Real.sin x) / Real.sin x ^ 3) (nhdsWithin 0 {0}ᶜ) (nhds (1 / 2)) := by
  sorry

end OMA.S_mse_241693
