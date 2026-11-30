import Mathlib

/-!
# Validity of the lot-sizing MILP3 interval cut

MathOverflow 389566, question by Kingsley and answer by Mark L. Stone.
https://mathoverflow.net/questions/389566

This is inequality (11) as displayed in the question, from the
Pochet–Wolsey lot-sizing formulation. Fix an item and reindex the
interval [t,l] by 0 through n-1. The quantity s k is the stock before
period k, and z k signals a setup starting in period k.
If p is interval demand, the coefficient of z k is remaining demand
minus max(p-k,0), equivalently min(k,p) minus demand before k.
-/

open Finset

namespace OMA.S_mo_389566

def demandBefore (d : ℕ → ℕ) (k : ℕ) : ℝ :=
  ∑ i ∈ range k, (d i : ℝ)

theorem main :
    ∀ (n : ℕ) (d : ℕ → ℕ) (x y z s : ℕ → ℝ),
      0 < n → d 0 = 1 →
      (∀ k < n, d k ≤ 1) →
      (∀ k < n, y k = 0 ∨ y k = 1) →
      (∀ k < n, 0 ≤ z k) →
      (∀ k < n, x k ≤ y k) →
      (∀ k ≤ n, 0 ≤ s k) →
      (∀ k < n, s k + x k = (d k : ℝ) + s (k + 1)) →
      (∀ k, k + 1 < n → y k = 0 → y (k + 1) = 1 → z (k + 1) = 1) →
      let p := ∑ k ∈ range n, d k
      (p : ℝ) ≤ s 0 + (∑ k ∈ range p, y k) +
        ∑ k ∈ Ico 1 n, ((min k p : ℕ) - demandBefore d k) * z k := by
  sorry

end OMA.S_mo_389566
