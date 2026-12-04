import Mathlib

/-!
# Σ_{i=1}^{n} i/(i+1)! = 1 − 1/(n+1)!

The question asks to prove by induction that `Σ_{i=1}^{n} i/(i+1)! = 1 − 1/(n+1)!`.
Formalized here over the rationals for every natural `n`, with the sum written over `i ∈ range n` of `(i+1)/(i+2)!`.

Source: https://math.stackexchange.com/questions/521861
-/

namespace OMA.S_mse_521861

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.range n, ((i : ℚ) + 1) / (Nat.factorial (i + 2) : ℚ) = 1 - 1 / (Nat.factorial (n + 1) : ℚ) := by
  sorry

end OMA.S_mse_521861
