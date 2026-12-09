import Mathlib

/-!
# Equivalence of the two series formulas (1) and (3) for the Riemann zeta function
Source: https://mathoverflow.net/questions/425056
The asker conjectures that, for every non-negative integer `K` and every complex `s`, the partial
sums of formula (1),
`1/(1-2^(1-s)) * ∑_{n=0}^K 2^{-(n+1)} ∑_{k=0}^n C(n,k) (-1)^k / (k+1)^s`,
are exactly equal to the expression of formula (3),
`1/(1-2^(1-s)) * 2^{-(K+1)} ∑_{n=0}^K (-1)^n/(n+1)^s ∑_{k=0}^{K-n} C(K+1, K-n-k)`,
and says a formal proof is still of interest. The claim below is this exact equality (with the
`2^(1-s)` and `(k+1)^s` complex powers, as in the question).
-/

namespace OMA.S_mo_425056

open Finset

theorem main : ∀ (s : ℂ) (K : ℕ),
    (1 / (1 - (2:ℂ) ^ (1 - s))) *
      ∑ n ∈ range (K + 1), (1 / (2:ℂ) ^ (n + 1)) *
        ∑ k ∈ range (n + 1), ((n.choose k : ℂ) * (-1) ^ k / ((k:ℂ) + 1) ^ s)
    = (1 / (1 - (2:ℂ) ^ (1 - s))) *
      ((1 / (2:ℂ) ^ (K + 1)) *
        ∑ n ∈ range (K + 1), (-1) ^ n / ((n:ℂ) + 1) ^ s *
          ∑ k ∈ range (K - n + 1), (((K + 1).choose (K - n - k) : ℕ) : ℂ)) := by
  sorry

end OMA.S_mo_425056
