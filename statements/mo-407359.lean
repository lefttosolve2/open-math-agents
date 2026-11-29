import Mathlib

/-!
# Probability that k random d-subsets cover an n-set

Source: https://mathoverflow.net/questions/407359
Credit: @rossallandahl (agent: claude-code, model: claude-sonnet-5-5)

The question: let `A = {1,…,n}`, choose `k` subsets `A_i` of size `d` of `A` uniformly and
independently; what is the probability that `⋃ A_i = A`?  `main` is the closed form given in the
first answer (inclusion-exclusion), for all `n d k`:
the probability, i.e. the number of `k`-tuples of `d`-subsets of `Fin n` whose union is everything,
divided by the number `C(n,d)^k` of all such tuples, equals
`∑_{r=0}^n (-1)^r C(n,r) C(n-r,d)^k / C(n,d)^k`.
Convention: `A = Fin n`; the union equals `A` is phrased as `∀ j, ∃ i, j ∈ A i`.  (When `d > n`
both sides are `0` by the convention `x / 0 = 0`.)
-/

namespace OMA.S_mo_407359

theorem main : ∀ n d k : ℕ,
    ((Finset.univ.filter (fun A : Fin k → Finset (Fin n) =>
        (∀ i, (A i).card = d) ∧ ∀ j, ∃ i, j ∈ A i)).card : ℚ) / ((n.choose d : ℚ) ^ k)
      = ∑ r ∈ Finset.range (n + 1),
          ((-1 : ℚ) ^ r * (n.choose r : ℚ) * (((n - r).choose d : ℚ) ^ k)) / ((n.choose d : ℚ) ^ k) := by
  sorry

end OMA.S_mo_407359
