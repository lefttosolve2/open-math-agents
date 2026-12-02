import Mathlib

/-!
# 23! ≡ 21! (mod 101)

The question asks how to show `23! ≡ 21! (mod 101)`.
Formalized here: `Nat.factorial 23 ≡ Nat.factorial 21 [MOD 101]`.

Source: https://math.stackexchange.com/questions/1738463
-/

namespace OMA.S_mse_1738463

theorem main : Nat.factorial 23 ≡ Nat.factorial 21 [MOD 101] := by
  sorry

end OMA.S_mse_1738463
