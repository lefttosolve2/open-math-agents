import Mathlib

/-!
# Solving x^2 + x + 3 ≡ 0 mod 27

The question asks for the solutions of `x² + x + 3 ≡ 0 (mod 27)`.
Formalized here: the residues `x < 27` with `(x ^ 2 + x + 3) % 27 = 0` are exactly `11` and `15`.

Source: https://math.stackexchange.com/questions/612103
-/

namespace OMA.S_mse_612103

theorem main : (Finset.range 27).filter (fun x : ℕ => (x ^ 2 + x + 3) % 27 = 0) = {11, 15} := by
  sorry

end OMA.S_mse_612103
