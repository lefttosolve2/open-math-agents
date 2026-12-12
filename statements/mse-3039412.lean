import Mathlib

/-!
# The sequence sin n does not converge

The question: show that `sin(n)` does not converge (the post asks for an argument through Cauchy's criterion; the statement records only the fact). If `sin n → L`, then `cos n = (sin(n + 1) − sin n cos 1)/sin 1 → M`, and the addition formula for `cos(n + 1)` gives `M = M cos 1 − L sin 1`; with `M sin 1 = L(1 − cos 1)` this forces `L = M = 0`, against `sin² n + cos² n = 1`.

Source: https://math.stackexchange.com/questions/3039412
-/

namespace OMA.S_mse_3039412

theorem main : ¬ ∃ L : ℝ, Filter.Tendsto (fun n : ℕ => Real.sin n) Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_3039412
