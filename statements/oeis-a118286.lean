import Mathlib

/-!
# OEIS A118286: Numbers n such that n == 0 (mod 4) or n == 2 (mod 12).

Source: https://oeis.org/A118286

OEIS: Except for n=2, conjectured n such that A118278(n)=-1 and A118282(n)=-1; n such that there is an infinite set of numbers not representable as the sum of three n-gonal numbers or three generalized n-gonal numbers.
-/

namespace OMA.S_oeis_a118286

/-- The k-th term of A118286 (offset 1). -/
def a (k : ℕ) : ℕ :=
  12 * ((k - 1) / 4) +
    (if (k - 1) % 4 = 0 then 2 else if (k - 1) % 4 = 1 then 4 else if (k - 1) % 4 = 2 then 8 else 12)

theorem main : ∀ k : ℕ, 1 ≤ k → (a k % 4 = 0 ∨ a k % 12 = 2) := by
  sorry

end OMA.S_oeis_a118286
