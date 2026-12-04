import Mathlib

/-!
# If m ≡ 5 (mod 10) then 1991 ∣ 12^m + 9^m + 8^m + 6^m

The question asks to prove that `1991 ∣ 12^m + 9^m + 8^m + 6^m` whenever `m ≡ 5 (mod 10)`.
Formalized here for naturals `m` with `m % 10 = 5`.

Source: https://math.stackexchange.com/questions/3466565
-/

namespace OMA.S_mse_3466565

theorem main : ∀ m : ℕ, m % 10 = 5 → 1991 ∣ 12 ^ m + 9 ^ m + 8 ^ m + 6 ^ m := by
  sorry

end OMA.S_mse_3466565
