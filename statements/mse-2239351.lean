import Mathlib

/-!
# x^2 ≡ 1 mod 15 has four solutions mod 15

The question asks to show that `x² ≡ 1 (mod 15)` has four incongruent solutions modulo `15`.
Formalized here: exactly four residues `x < 15` satisfy `x ^ 2 % 15 = 1`.

Source: https://math.stackexchange.com/questions/2239351
-/

namespace OMA.S_mse_2239351

theorem main : ((Finset.range 15).filter (fun x : ℕ => x ^ 2 % 15 = 1)).card = 4 := by
  sorry

end OMA.S_mse_2239351
