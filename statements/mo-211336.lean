import Mathlib

namespace OMA.S_mo_211336

/-!
MathOverflow 211336: Prove that expression is integer
https://mathoverflow.net/questions/211336

For all integers m ≥ 1 and -m ≤ k ≤ m, the expression
`C(2m, m + k) * (3m - 1 - 2k²) / (2m - 1)` is an integer; equivalently,
`(2m - 1) ∣ (Nat.choose (2 * m) (m + k).toNat : ℤ) * (3 * m - 1 - 2 * k ^ 2)`.
-/

theorem main :
    ∀ (m : ℕ) (k : ℤ), 1 ≤ m → -(m : ℤ) ≤ k → k ≤ m →
      ((2 * (m : ℤ) - 1) : ℤ) ∣
        ((Nat.choose (2 * m) ((m : ℤ) + k).toNat : ℤ) * (3 * (m : ℤ) - 1 - 2 * k ^ 2)) := by
  sorry

end OMA.S_mo_211336
