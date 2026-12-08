import Mathlib

/-!
# Closed form for the deformed binomial coefficients P_{n,k}
Source: https://mathoverflow.net/questions/83962
The asker gives a recurrence for polynomials P_{n,k} in q, q^{-1} (0 <= k <= n/2) with
P_{n,k}(1) = binom n k and asks whether they have a name / are known.
We define P by exactly that recurrence (over any field of characteristic zero, at any
nonzero value q, so in particular over the field of rational functions with q = X) and prove
an explicit closed form in terms of ballot numbers b(n,j) = binom n j - binom n (j-1):
for 2k < n, P_{n,k} = (1+q)/2 * q^{-(n-k)} * sum_{j<=k} b(n,j) q^j, and for 2k = n,
P_{n,k} = q^{-k} * sum_{j<=k} b(n,j) q^j.
-/

namespace OMA.S_mo_83962

/-- The recurrence of the question (index k an integer; k < 0 gives zero). -/
noncomputable def P {K : Type} [Field K] (q : K) : ℕ → ℤ → K
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k =>
    if k < 0 then 0
    else if 2 * k + 2 ≤ (n : ℤ) + 1 then q * P q n (k - 1) + q⁻¹ * P q n k
    else if 2 * k + 1 = (n : ℤ) + 1 then
      q * P q n (k - 1) + (1 / 2) * (1 + q⁻¹) * P q n k
    else if 2 * k = (n : ℤ) + 1 then 2 * P q n (k - 1)
    else 0

/-- Ballot numbers binom n j - binom n (j-1). -/
def ballot (n j : ℕ) : ℤ :=
  (n.choose j : ℤ) - (if j = 0 then 0 else (n.choose (j - 1) : ℤ))

theorem main : ∀ (K : Type) [Field K] [CharZero K] (q : K), q ≠ 0 →
    ∀ n k : ℕ, 2 * k ≤ n →
      P q n (k : ℤ) = (if 2 * k = n then 1 else (1 + q) / 2) * (q⁻¹) ^ (n - k) *
        ∑ j ∈ Finset.range (k + 1), (ballot n j : K) * q ^ j := by
  sorry

end OMA.S_mo_83962
