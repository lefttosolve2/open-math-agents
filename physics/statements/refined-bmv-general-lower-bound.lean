import Mathlib

/-!
Formal statement of the physics problem refined-bmv-general-lower-bound: General Lower Bound of the
Refined Bessis–Moussa–Villani Conjecture
https://lefttosolve.com/physics/p/refined-bmv-general-lower-bound
State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @theopavlove.

The problem. Let `d`, `n`, `m` be positive integers and let `H`, `K` be Hermitian `d × d` complex
matrices. Put `A = e ^ H` and `B = e ^ K`, the matrix exponentials. Let `W n m A B` be the set of
formal words in `A` and `B` with exactly `n` copies of `A` and `m` copies of `B`, each distinct
ordering counted once. Define

  `A n m A B = (1 / (n + m choose n)) * sum over W of Re Tr W`.

Claim (the lower half of Hägele's refinement of the Bessis–Moussa–Villani conjecture):
`A n m (e ^ H) (e ^ K) >= Re Tr (e ^ (n • H + m • K))`, for every dimension `d`, all positive
`n`, `m`, and all Hermitian `H`, `K`.

Conventions used below.
* A word with `n` copies of `A` and `m` copies of `B` is determined by the set `S` of the `n`
  positions holding `A`, among the positions `0, …, n + m - 1`; the product is read left to right,
  so it is `List.prod` of the list of the `n + m` factors in that order.
* `W` runs over the `n`-element subsets of `Fin (n + m)`, exactly `n + m choose n` words, each
  distinct ordering once.
* `e ^ H` is Mathlib's matrix exponential `NormedSpace.exp H` on `Matrix (Fin d) (Fin d) ℂ`, and
  `Re Tr` is `(Matrix.trace ·).re`.
* `n • H + m • K` is the natural-number scalar multiplication of matrices, i.e. `n` copies of `H`
  plus `m` copies of `K`.
-/

namespace OMA.Physics.refined_bmv_general_lower_bound

open scoped Matrix

open NormedSpace

/-- The product, read left to right, of the word with `n` copies of `A` and `m` copies of `B` whose
copies of `A` occupy exactly the positions in `S`. -/
noncomputable def wordProd {d n m : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (S : Finset (Fin (n + m))) : Matrix (Fin d) (Fin d) ℂ :=
  (List.ofFn (fun i : Fin (n + m) => if i ∈ S then A else B)).prod

/-- The average, over the `n + m choose n` words with `n` copies of `A` and `m` copies of `B`, of
the real part of the trace. -/
noncomputable def avgTrace {d : ℕ} (n m : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (1 / (Nat.choose (n + m) n : ℝ)) *
    ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin (n + m)) => S.card = n),
      (Matrix.trace (wordProd A B S)).re

theorem main :
    ∀ (d n m : ℕ), 0 < d → 0 < n → 0 < m → ∀ (H K : Matrix (Fin d) (Fin d) ℂ),
      H.IsHermitian → K.IsHermitian →
        avgTrace n m (exp H) (exp K) ≥
          (Matrix.trace (exp (n • H + m • K))).re := by
  sorry

end OMA.Physics.refined_bmv_general_lower_bound
