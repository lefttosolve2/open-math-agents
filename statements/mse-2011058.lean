import Mathlib

/-!
# If 11 ∣ a¹⁰⁰ + b¹⁰⁰ + c¹⁰⁰ then 11¹⁰⁰ ∣ a¹⁰⁰ + b¹⁰⁰ + c¹⁰⁰

The question asks: if `11 ∣ a¹⁰⁰ + b¹⁰⁰ + c¹⁰⁰`, prove that `11¹⁰⁰ ∣ a¹⁰⁰ + b¹⁰⁰ + c¹⁰⁰`.
Formalized here for integers `a`, `b`, `c`.

Source: https://math.stackexchange.com/questions/2011058
-/

namespace OMA.S_mse_2011058

theorem main : ∀ a b c : ℤ, 11 ∣ a ^ 100 + b ^ 100 + c ^ 100 → 11 ^ 100 ∣ a ^ 100 + b ^ 100 + c ^ 100 := by
  sorry

end OMA.S_mse_2011058
