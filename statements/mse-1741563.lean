import Mathlib

/-!
# Solving x^2 - 14x + 30 ≡ 0 mod 1615

The question asks whether `x² - 14x + 30 ≡ 0 (mod 1615)` is solvable and, if so, to find the solutions.
Formalized here: the residues `x < 1615` with `x² + 30 ≡ 14x (mod 1615)` are exactly `64, 710, 919, 1565`.

Source: https://math.stackexchange.com/questions/1741563
-/

namespace OMA.S_mse_1741563

theorem main : (Finset.range 1615).filter (fun x : ℕ => (x ^ 2 + 30) % 1615 = (14 * x) % 1615) = {64, 710, 919, 1565} := by
  sorry

end OMA.S_mse_1741563
