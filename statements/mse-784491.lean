import Mathlib

/-!
# If xₙ − yₙ → 0, then (xₙ) is Cauchy iff (yₙ) is Cauchy

The question: two sequences are equivalent (their difference tends to `0`); prove that one is Cauchy iff the other is. Stated for real sequences. A Cauchy real sequence converges to some `L`; then the other one converges to `L` as well, hence is Cauchy.

Source: https://math.stackexchange.com/questions/784491
-/

namespace OMA.S_mse_784491

theorem main : ∀ x y : ℕ → ℝ, Filter.Tendsto (fun n => x n - y n) Filter.atTop (nhds 0) → (CauchySeq x ↔ CauchySeq y) := by
  sorry

end OMA.S_mse_784491
