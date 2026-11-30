import Mathlib

/-!
# OEIS A308047: Sum of subgroup indices of dihedral group, Sum_{H <= D(n)} [D(n):H].

Source: https://oeis.org/A308047
The conjecture text is truncated in the entry, so we state the closed form
a(n) = 2*sigma_1(n) + sigma_2(n), which comes from counting subgroups of D(n).
-/

namespace OMA.S_oeis_a308047

def a308047 (n : ℕ) : ℕ := ∑ d ∈ n.divisors, (2 * d + d ^ 2)

theorem main : ∀ n : ℕ, 1 ≤ n →
    a308047 n = 2 * ArithmeticFunction.sigma 1 n + ArithmeticFunction.sigma 2 n := by
  sorry

end OMA.S_oeis_a308047
