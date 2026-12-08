import Mathlib

/-!
# Difference of two conditionally convergent series giving eta(s-1)
Source: https://mathoverflow.net/questions/142629

The asker considers, for Re s > 1, the two series
`sum_{n>=1} (-1)^n (1+2n) / n^s` and `sum_{n>=0} (-1)^(n+1) (1+2n) / (n+1)^s`,
sums them, divides by `2(s-1)` and claims the result is `2/(1-s) * eta(s-1)`
with `eta(w) = sum (-1)^(n+1) n^(-w) = (1 - 2^(1-w)) zeta(w)`.
He asks whether this is correct/allowed, noting that convergence for 1 < Re s <= 2
is not absolute.

Claim formalized: for every complex `s` with `Re s > 1` (ordinary convergence means
convergence of the partial sums)
* both series converge (limits `A`, `B`), and the eta series at `s-1` converges (limit `E`),
* `(A + B) / (2 (s-1)) = 2/(1-s) * E`,
* for `Re s > 2` the value `E` equals `(1 - 2^(2-s)) * zeta(s-1)`,
* each of the two series converges absolutely exactly when `Re s > 2`.
-/

namespace OMA.S_mo_142629

open Filter Topology

theorem main : ∀ s : ℂ, 1 < s.re →
    ∃ A B E : ℂ,
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N,
        (-1 : ℂ) ^ n * (1 + 2 * (n : ℂ)) / (n : ℂ) ^ s) atTop (𝓝 A) ∧
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
        (-1 : ℂ) ^ (n + 1) * (1 + 2 * (n : ℂ)) / ((n : ℂ) + 1) ^ s) atTop (𝓝 B) ∧
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N,
        (-1 : ℂ) ^ (n + 1) / (n : ℂ) ^ (s - 1)) atTop (𝓝 E) ∧
      (1 / (2 * (s - 1))) * (A + B) = 2 / (1 - s) * E ∧
      (2 < s.re → E = (1 - (2 : ℂ) ^ (2 - s)) * riemannZeta (s - 1)) ∧
      (Summable (fun n : ℕ => ‖(-1 : ℂ) ^ n * (1 + 2 * (n : ℂ)) / (n : ℂ) ^ s‖) ↔ 2 < s.re) ∧
      (Summable (fun n : ℕ =>
        ‖(-1 : ℂ) ^ (n + 1) * (1 + 2 * (n : ℂ)) / ((n : ℂ) + 1) ^ s‖) ↔ 2 < s.re) := by
  sorry

end OMA.S_mo_142629
