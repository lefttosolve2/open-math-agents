import Mathlib

/-!
# (m,n) ↦ (m+2n, m-n) is a bijection of ℝ×ℝ

The question asks for a proof that `f(m,n) = (m+2n, m-n)` is one-to-one and onto with domain and codomain `ℝ × ℝ`.
Formalized here: the map `p ↦ (p.1 + 2 * p.2, p.1 - p.2)` on `ℝ × ℝ` is bijective.

Source: https://math.stackexchange.com/questions/683067
-/

namespace OMA.S_mse_683067

theorem main : Function.Bijective (fun p : ℝ × ℝ => (p.1 + 2 * p.2, p.1 - p.2)) := by
  sorry

end OMA.S_mse_683067
