import Mathlib

/-!
# x^1728 ≡ 1 (mod 1729) for every unit x mod 1729

The question asks to prove that every `x ∈ (ℤ/1729ℤ)^×` satisfies `x^1728 ≡ 1 (mod 1729)`.
Formalized here for naturals `x` coprime to `1729` (exactly the representatives of the units).

Source: https://math.stackexchange.com/questions/2824358
-/

namespace OMA.S_mse_2824358

theorem main : ∀ x : ℕ, Nat.Coprime x 1729 → x ^ 1728 ≡ 1 [MOD 1729] := by
  sorry

end OMA.S_mse_2824358
