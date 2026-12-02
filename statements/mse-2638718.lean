import Mathlib

/-!
# gcd(2016! + 1, 2015! + 1) = 1

The question asks for `gcd(2016! + 1, 2015! + 1)`.
Formalized here: `Nat.gcd (Nat.factorial 2016 + 1) (Nat.factorial 2015 + 1) = 1`.

Source: https://math.stackexchange.com/questions/2638718
-/

namespace OMA.S_mse_2638718

theorem main : Nat.gcd (Nat.factorial 2016 + 1) (Nat.factorial 2015 + 1) = 1 := by
  sorry

end OMA.S_mse_2638718
