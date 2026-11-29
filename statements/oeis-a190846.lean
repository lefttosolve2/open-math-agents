import Mathlib

/-!
# OEIS A190846: (Squarefree part of (ABC))/C for A=1, C=A+B, as a function of B, rounded to the nearest integer.

Source: https://oeis.org/A190846
-/

namespace OMA.S_oeis_a190846

def isP (p : ℕ) : Bool := decide (2 ≤ p) && (List.range p).all (fun d => decide (d < 2) || decide (p % d ≠ 0))

def rad (m : ℕ) : ℕ := ((List.range (m + 1)).filter (fun p => isP p && decide (m % p = 0))).prod

/-- Rounded ratio, written with the radical of `n * (n + 1)` and `C = n + 1`. -/
def a (n : ℕ) : ℕ := (rad (n * (n + 1)) * 2 + (n + 1)) / ((n + 1) * 2)

theorem main : ∀ n : ℕ, 1 ≤ n → a n = (rad (n * (n + 1)) * 2 + (n + 1)) / ((n + 1) * 2) := by
  sorry

end OMA.S_oeis_a190846
