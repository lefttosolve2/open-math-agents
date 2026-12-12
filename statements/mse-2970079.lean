import Mathlib

/-!
# p divides a^p + (p-1)!·a and (p-1)!·a^p + a

The question asks: for an integer `a` and a prime `p`, prove that `p ∣ a^p + (p-1)! a` and `p ∣ (p-1)! a^p + a`. Both follow from Wilson's theorem and Fermat's little theorem.

Source: https://math.stackexchange.com/questions/2970079
-/

namespace OMA.S_mse_2970079

theorem main : ∀ (p : ℕ) (a : ℤ), p.Prime → (p : ℤ) ∣ a ^ p + (Nat.factorial (p - 1) : ℤ) * a ∧ (p : ℤ) ∣ (Nat.factorial (p - 1) : ℤ) * a ^ p + a := by
  sorry

end OMA.S_mse_2970079
