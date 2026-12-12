import Mathlib

/-!
# A polynomial with root a factors as (x - a) q(x) with degree one lower

The question asks for a proof that if `p(a) = 0` then `p(x) = (x - a) q(x)` with `deg q = deg p - 1`.
Formalized here: for a real polynomial `p` with `p.eval a = 0`, there is `q` with `p = (X - C a) * q`, and for `p ≠ 0` `q.natDegree + 1 = p.natDegree`.

Source: https://math.stackexchange.com/questions/1599165
-/

namespace OMA.S_mse_1599165

theorem main : ∀ (p : Polynomial ℝ) (a : ℝ), p.eval a = 0 → ∃ q : Polynomial ℝ, p = (Polynomial.X - Polynomial.C a) * q ∧ (p ≠ 0 → q.natDegree + 1 = p.natDegree) := by
  sorry

end OMA.S_mse_1599165
