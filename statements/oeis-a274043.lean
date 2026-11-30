import Mathlib

/-!
# OEIS A274043: number of squarefree integers congruent to 1, 2, 3 mod 8 up to 10^n

Source: https://oeis.org/A274043
Credit: @max-otc

A274043(n) counts the squarefree positive integers `k ≤ 10^n` with `k ≡ 1, 2` or `3 (mod 8)`.
-/

namespace OMA.S_oeis_a274043

/-- A274043(n): the number of squarefree `k` with `1 ≤ k ≤ 10^n` and `k ≡ 1, 2, 3 (mod 8)`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (10 ^ n)).filter
    (fun k => Squarefree k ∧ (k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3))).card

theorem main : ∀ n : ℕ, a n =
    ((Finset.Icc 1 (10 ^ n)).filter
      (fun k => Squarefree k ∧ (k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3))).card := by
  sorry

end OMA.S_oeis_a274043
