import Mathlib

/-!
# Sharp upper bound for Delta over 3 x 3 probability matrices with fixed marginals
Source: https://mathoverflow.net/questions/234889

The asker considers probability matrices `P = (p_{kl})` (entries in `[0,1]`, total sum `1`) with
prescribed row sums `p_{k+}` and column sums `p_{+l}`, and the functional
`Delta = sum_{k>l} p_{kl} - sum_{k<l} p_{kl}`.  For `J = 3` he reports that simulations suggest the
sharp upper bound
`Delta_U = min { p_{+0} - p_{0+} + min(p_{2+}, p_{+1}), p_{2+} - p_{+2} + min(p_{1+}, p_{+0}) }`
but gives no proof.

The theorem below proves this conjecture for `J = 3`: for every pair of marginals (nonnegative,
each summing to `1`), the set of values of `Delta` over all nonnegative matrices with these
marginals has `Delta_U` as its greatest element, i.e. `Delta_U` is an upper bound for every such
matrix and it is attained (so the bound is sharp).
-/

namespace OMA.S_mo_234889

/-- `Delta(P) = sum_{k > l} P k l - sum_{k < l} P k l` on a `3 x 3` array. -/
def Delta (P : Fin 3 → Fin 3 → ℝ) : ℝ :=
  (∑ k : Fin 3, ∑ l ∈ Finset.univ.filter (fun l : Fin 3 => l < k), P k l) -
    ∑ k : Fin 3, ∑ l ∈ Finset.univ.filter (fun l : Fin 3 => k < l), P k l

theorem main : ∀ r c : Fin 3 → ℝ, (∀ i, 0 ≤ r i) → (∀ j, 0 ≤ c j) →
    ∑ i, r i = 1 → ∑ j, c j = 1 →
    IsGreatest
      {x : ℝ | ∃ P : Fin 3 → Fin 3 → ℝ, (∀ k l, 0 ≤ P k l) ∧ (∀ k, ∑ l, P k l = r k) ∧
        (∀ l, ∑ k, P k l = c l) ∧ x = Delta P}
      (min (c 0 - r 0 + min (r 2) (c 1)) (r 2 - c 2 + min (r 1) (c 0))) := by
  sorry

end OMA.S_mo_234889
