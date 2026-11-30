import Mathlib

/-!
# OEIS A089677: Exponential convolution of A000670(n), with A000670(0)=0, with the sequence of all ones alternating in sign.

Source: https://oeis.org/A089677
First terms: 0, 1, 1, 7, 37, 271, 2341, 23647, ...
-/

namespace OMA.S_oeis_a089677

/-- Fubini numbers via fuel-based structural recursion. -/
def fubFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n = 0 then 1 else
      ((List.range n).map (fun k => n.choose k * fubFuel f k)).sum

/-- A000670 with value `0` at `0`. -/
def b (n : ℕ) : ℕ := if n = 0 then 0 else fubFuel (n + 1) n

/-- A089677: `a(n) = sum_k (-1)^(n-k) * C(n,k) * b(k)`. -/
def a (n : ℕ) : ℤ :=
  ((List.range (n + 1)).map
    (fun k => (if (n - k) % 2 = 0 then (1 : ℤ) else -1) * (n.choose k : ℤ) * (b k : ℤ))).sum

theorem main : a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 1 ∧ a 3 = 7 ∧ a 4 = 37 := by
  sorry

end OMA.S_oeis_a089677
