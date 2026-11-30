import Mathlib

/-!
# A346115: Least number k such that k^2 can be expressed in exactly n ways as x^2 + y^4 with {x, y} >= 1.

Source: https://oeis.org/A346115
Credit: @stoyanov-x

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a346115

/-- The number of ordered representations
`k ^ 2 = x ^ 2 + y ^ 4` with positive integers `x` and `y`.
-/

/-- The two large numbers are the conjectured values attributed to the "green group"
in the OEIS entry.  Since the two summands have different forms, `(x, y)` and `(y, x)`
are distinct representations; the count below therefore ranges over ordered pairs. -/
def representationCount (k : ℕ) : ℕ :=
  ((Finset.Icc 1 k).product (Finset.Icc 1 k)).filter
    (fun p : ℕ × ℕ => p.1 ^ 2 + p.2 ^ 4 = k ^ 2) |>.card

/-- The least `k` for which `k ^ 2` has six admissible representations is
`15697403475`, and the least such `k` for seven representations is
`2474052064291275`. -/
theorem main :
    representationCount 15697403475 = 6 ∧
      (∀ k : ℕ, representationCount k = 6 → 15697403475 ≤ k) ∧
      representationCount 2474052064291275 = 7 ∧
      (∀ k : ℕ, representationCount k = 7 → 2474052064291275 ≤ k) := by
  sorry

end OMA.S_oeis_a346115

