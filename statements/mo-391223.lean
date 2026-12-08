import Mathlib

/-!
# Discrete logarithm modulo prime powers via the p-adic logarithm
Source: https://mathoverflow.net/questions/391223

The asker takes `A = g^n mod p^D` and asks whether `log(A) / log(g)`, with the p-adic
logarithms computed to precision `D`, is congruent to `n` modulo `p^(D-1)`.

Here `plog p x` is the (Iwasawa) p-adic logarithm of a p-adic number, defined for units by the
classical limit `log x = lim_k (x^((p-1) p^k) - 1) / ((p-1) p^k)` (for `x` congruent to `1`
mod `p` this agrees with the series `sum (-1)^(j+1) (x-1)^j / j`; for other units it is the
normalisation used by PARI/GP, `log x = log (x^(p-1)) / (p-1)`).

Claim: for an odd prime `p`, an integer `g` prime to `p` with `v_p (g^(p-1) - 1) = 1`
(equivalently `v_p (log g) = 1`, the generic case; for the other `g` the quotient loses more
precision and the statement fails), and any integer `A` with `A = g^n mod p^D` (`D >= 1`),
the exact p-adic quotient `log A / log g` differs from `n` by a p-adic number of absolute value
at most `p^-(D-1)`, i.e. `log A / log g = n (mod p^(D-1))`.
-/

namespace OMA.S_mo_391223

/-- The p-adic logarithm, as the limit of `(x^((p-1) p^k) - 1) / ((p-1) p^k)`. -/
noncomputable def plog (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) : ℚ_[p] :=
  Filter.limUnder Filter.atTop
    (fun k : ℕ => (x ^ ((p - 1) * p ^ k) - 1) / (((p : ℚ_[p]) - 1) * (p : ℚ_[p]) ^ k))

theorem main : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (D : ℕ), 1 ≤ D → ∀ (g : ℤ) (n : ℕ) (A : ℤ),
    ¬ (p : ℤ) ∣ g → ¬ (p : ℤ) ^ 2 ∣ g ^ (p - 1) - 1 → (p : ℤ) ^ D ∣ A - g ^ n →
    ‖plog p (A : ℚ_[p]) / plog p (g : ℚ_[p]) - (n : ℚ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ (D - 1) := by
  sorry

end OMA.S_mo_391223
