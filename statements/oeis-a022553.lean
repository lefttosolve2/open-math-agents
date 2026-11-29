import Mathlib

/-
# OEIS A022553

Number of binary Lyndon words containing n letters of each type; periodic binary
sequences of period 2n with n zeros and n ones in each period. Offset 0.

Conjecture: a(n) = (1/(2n)) * Sum_{d | n} mu(d) * binomial(2n/d, n/d) for n >= 1,
a(0) = 1; the sequence begins 1, 1, 1, 3, 8, 25, 75, 245, 800, 2700.
-/

namespace OMA.S_oeis_a022553

def muGo : ℕ → ℕ → ℕ → ℤ
  | 0, _, m => if m = 1 then 1 else 0
  | fuel + 1, p, m =>
    if m ≤ 1 then 1
    else if m % p = 0 then (if (m / p) % p = 0 then 0 else - muGo fuel (p + 1) (m / p))
    else muGo fuel (p + 1) m

def mu (n : ℕ) : ℤ := muGo (n + 1) 2 n

def a (n : ℕ) : ℤ :=
  if n = 0 then 1 else
    (((List.range (n + 1)).map fun d =>
      if n % d = 0 ∧ 0 < d then mu d * ((Nat.choose (2 * (n / d)) (n / d) : ℕ) : ℤ) else 0).sum)
      / (2 * (n : ℤ))

theorem main : a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 1 ∧ a 3 = 3 ∧ a 4 = 8 ∧ a 5 = 25 ∧
    a 6 = 75 ∧ a 7 = 245 ∧ a 8 = 800 ∧ a 9 = 2700 := by
  sorry

end OMA.S_oeis_a022553
