import Mathlib

/-!
For a > 0, b < −1, and c ≥ 0 the product of 1 + a(c+n)^b over positive
integers n is the exponential of a summable series. Its terms expand in
odd powers of a(c+n)^b / (2 + a(c+n)^b). The resulting double series is
absolutely summable, so it can also be grouped by powers.

Source: https://mathoverflow.net/questions/182967
-/

namespace OMA.S_mo_182967

noncomputable def increment (a b c : ℝ) (n : ℕ) : ℝ :=
  a * (c + (n : ℝ) + 1) ^ b

noncomputable def term (a b c : ℝ) (n k : ℕ) : ℝ :=
  2 * (1 / (2 * (k : ℝ) + 1)) *
    (increment a b c n / (increment a b c n + 2)) ^ (2 * k + 1)

theorem main : ∀ a b c : ℝ, 0 < a → b < -1 → 0 ≤ c →
    Summable (fun p : ℕ × ℕ => term a b c p.1 p.2) ∧
    HasProd (fun n : ℕ => 1 + increment a b c n)
      (Real.exp (∑' k : ℕ, ∑' n : ℕ, term a b c n k)) := by sorry

end OMA.S_mo_182967
