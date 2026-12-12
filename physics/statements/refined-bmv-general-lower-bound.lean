import Mathlib

/-!
Formal statement of the physics problem refined-bmv-general-lower-bound: General Lower Bound of
the Refined Bessis–Moussa–Villani Conjecture
https://lefttosolve.com/physics/p/refined-bmv-general-lower-bound
State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @itsreiji.

The problem. Let `d, n, m` be positive integers and `H, K ∈ M_d(ℂ)` Hermitian, `A = e ^ H`,
`B = e ^ K`. `W_{n,m}(A, B)` is the set of formal words with exactly `n` copies of `A` and `m`
copies of `B`, each distinct ordering counted once, and

`𝒜_{n,m}(A, B) = 1 / C(n + m, n) * ∑_{W ∈ W_{n,m}(A,B)} Re Tr(W)`.

The claim is `𝒜_{n,m}(e ^ H, e ^ K) ≥ Tr(e ^ (nH + mK))` for every such choice. It is the lower
bound of the refined BMV conjecture (the upper bound of the same refinement is already disproved;
this statement concerns the lower bound only), and it generalizes the Golden–Thompson inequality.

Modelling choices, one per source convention:

* `M_d(ℂ)` is `Matrix (Fin d) (Fin d) ℂ`; the source's `d ≥ 1` is the hypothesis `hd : 1 ≤ d`
  (for `d = 0` the claim is trivial, but it is kept to match the source's quantification).
* Hermitian is `Matrix.IsHermitian` (`Hᴴ = H`), and `e ^ H` is Mathlib's matrix exponential
  `NormedSpace.exp H` (the same exponential the source means).
* A word is a function `Fin (n + m) → Bool` that is `true` in exactly `n` positions: `true` marks a
  copy of `A`, `false` a copy of `B`. Distinct orderings are distinct functions, so each ordering
  is counted once even when `A = B` as matrices. Its value `wordProd` is the product of the letters
  in position order (`List.prod` of `List.ofFn`).
* `Re Tr(W)` is `(Matrix.trace W).re`; the average is taken over `ℝ`, so the left-hand side is a
  real number, and the right-hand side is `(Matrix.trace (e ^ (nH + mK))).re`, the real part of the
  trace of a Hermitian matrix (hence the source's real number).
* `nH + mK` is written `(n : ℝ) • H + (m : ℝ) • K`, the integer multiples as real scalar
  multiples; the exponential of a real multiple agrees with that of a natural multiple.
-/

open scoped BigOperators

namespace OMA.Physics.refined_bmv_general_lower_bound

/-- The words with `n` copies of `A` and `m` copies of `B`: the maps `Fin (n + m) → Bool` that are
`true` in exactly `n` positions (`true` marks a copy of `A`). -/
def words (n m : ℕ) : Finset (Fin (n + m) → Bool) :=
  Finset.univ.filter (fun f => (Finset.univ.filter (fun i => f i = true)).card = n)

/-- The matrix of the word `f`: the product of its letters in position order. -/
noncomputable def wordProd {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (n m : ℕ)
    (f : Fin (n + m) → Bool) : Matrix (Fin d) (Fin d) ℂ :=
  (List.ofFn (fun i => if f i then A else B)).prod

/-- `𝒜_{n,m}(A, B)`, the average over the words of the real part of their trace. -/
noncomputable def avgTrace {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (n m : ℕ) : ℝ :=
  (1 / (Nat.choose (n + m) n : ℝ)) * ∑ f ∈ words n m, (Matrix.trace (wordProd A B n m f)).re

/-- The lower bound of the refined BMV conjecture: for every positive `d, n, m` and Hermitian
`H, K`, the averaged real trace of the words in `e ^ H` and `e ^ K` with `n` and `m` letters is at
least `Tr (e ^ (nH + mK))`. -/
theorem main (d n m : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (H K : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian) (hK : K.IsHermitian) :
    avgTrace (NormedSpace.exp H) (NormedSpace.exp K) n m ≥
      (Matrix.trace (NormedSpace.exp ((n : ℝ) • H + (m : ℝ) • K))).re := by
  sorry

end OMA.Physics.refined_bmv_general_lower_bound
