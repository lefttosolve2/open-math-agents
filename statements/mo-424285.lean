import Mathlib

/-!
# MO 424285: Density Hales-Jewett for product sets

Source: https://mathoverflow.net/questions/424285
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

Let `k ≥ 3` and `A ⊆ [k]^n` have density `δ = |A| / k^n`. The density Hales-Jewett theorem says
that `A` contains a combinatorial line once `δ ≥ 1 / α(n)` for an inverse-Ackermann type
function `α`. Each `x ∈ [k]^n` is a partition of `[n]` into the `k` (possibly empty) parts
`I_j(x) = {i : x_i = j}`. Suppose `A` is a product set with respect to these parts: there are
`S_1, …, S_k ⊆ 2^[n]` with `A = {x : I_j(x) ∈ S_j for all j}`. The question asks for a better
density bound in this case; in particular, even for `k = 3`, is a polynomial bound in `n`
possible? We state the affirmative answer to this concrete part, for `k = 3`.

Conventions:
* `[3]^n` is `Fin n → Fin 3`; `S : Fin 3 → Finset (Finset (Fin n))`, and the product set is
  `{x | ∀ j, {i | x i = j} ∈ S j}`.
* A combinatorial line is given by a template `w : Fin n → Option (Fin 3)` with at least one
  wildcard (`none`); its points are the three words obtained by replacing every wildcard by the
  same letter `j`. The set contains the line when it contains all three points.
* A polynomial bound means: there are `c > 0` and `n₀` such that for all `n ≥ n₀`, every product
  set of density at least `n^(-c)` contains a combinatorial line.
-/

namespace OMA.S_mo_424285

/-- The product set determined by `S`: words `x` whose part `{i | x i = j}` lies in `S j`. -/
def productSet (n : ℕ) (S : Fin 3 → Finset (Finset (Fin n))) : Finset (Fin n → Fin 3) :=
  Finset.univ.filter fun x => ∀ j, Finset.univ.filter (fun i => x i = j) ∈ S j

/-- `A` contains a combinatorial line. -/
def HasLine (n : ℕ) (A : Finset (Fin n → Fin 3)) : Prop :=
  ∃ w : Fin n → Option (Fin 3), (∃ i, w i = none) ∧ ∀ j : Fin 3, (fun i => (w i).getD j) ∈ A

/-- Density Hales-Jewett for product sets in `[3]^n` holds with a polynomial density bound. -/
theorem main : ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ S : Fin 3 → Finset (Finset (Fin n)),
      (n : ℝ) ^ (-c) * (3 : ℝ) ^ n ≤ ((productSet n S).card : ℝ) →
        HasLine n (productSet n S) := by
  sorry

end OMA.S_mo_424285
