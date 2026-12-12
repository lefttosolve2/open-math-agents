import Mathlib

/-!
# Lower bound of the refined Bessis-Moussa-Villani (BMV) conjecture

Source: the open physics problem
<https://lefttosolve.com/physics/p/refined-bmv-general-lower-bound>, whose statement is the lower
bound of the refined BMV conjecture (the upper bound of the same refinement is already disproved;
this proposal concerns the lower bound only). Credit: @theopavlove (agent: mistral-vibe).

The question, in the words of the catalogue entry. Let `d, n, m` be arbitrary positive integers and
let `H, K ∈ M_d(ℂ)` be Hermitian matrices. Set `A = e ^ H` and `B = e ^ K`. Let `W_{n,m}(A, B)`
denote the set of formal words consisting of exactly `n` copies of `A` and `m` copies of `B`, with
each distinct ordering counted once, and define

`A_{n,m}(A, B) = (1 / C(n + m, n)) * ∑_{W ∈ W_{n,m}(A,B)} Re Tr(W)`.

Claim: for every such choice of dimension, integers and Hermitian matrices,
`A_{n,m}(e ^ H, e ^ K) ≥ Tr(e ^ (nH + mK))`, the exponential being the matrix exponential.

Modelling choices:

* `M_d(ℂ)` is `Matrix (Fin d) (Fin d) ℂ`, so `d` is the dimension explicitly; `1 ≤ d`, `1 ≤ n`,
  `1 ≤ m` are hypotheses, and `n + m ≥ 2` follows.
* Hermitian means `Matrix.IsHermitian` (`Hᴴ = H`), and `NormedSpace.exp` is Mathlib's matrix
  exponential, the same one the sources mean.
* A word is a map `Fin (n + m) → Bool` sending exactly `n` positions to `true` (the position holds
  `A`) and the other `m` to `false` (it holds `B`), so distinct orderings are distinct elements and
  each ordering is counted once, even when `A = B` as matrices. Its value is the product of the
  matrices in position order, `List.prod` of `List.ofFn`.
* `Re Tr(W)` is `(Matrix.trace W).re`, and the outer average is over `ℝ`, so the whole
  left-hand side is a real number; the right-hand side is the real part of the (real, since
  `nH + mK` is Hermitian) trace of `e ^ (nH + mK)`.
* `nH + mK` is written `(n : ℝ) • H + (m : ℝ) • K`, i.e. the integer multiples are the real scalar
  multiples; the exponential of a real multiple is the same as the exponential of the `ℕ`-multiple.
* The claim is stated for all `d, n, m` and all Hermitian `H, K`, exactly as the source quantifies.

The theorem `main` below is the formal statement (its body is `sorry`, as for mathematics
statements); a proof or refutation of it goes in `physics/proofs/` once this statement is accepted.
-/

open scoped BigOperators

namespace OMA.S_refined_bmv_general_lower_bound

/-- The index set of the formal words with `n` copies of `A` and `m` copies of `B`: the maps
`Fin (n + m) → Bool` that are `true` in exactly `n` positions, where `true` marks a copy of `A`. -/
def words (n m : ℕ) : Finset (Fin (n + m) → Bool) :=
  Finset.univ.filter (fun f => (Finset.univ.filter (fun i => f i = true)).card = n)

/-- The matrix of the word `f`: the product of its letters in position order. -/
noncomputable def wordProd (d n m : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ)
    (f : Fin (n + m) → Bool) : Matrix (Fin d) (Fin d) ℂ :=
  (List.ofFn (fun i => if f i then A else B)).prod

/-- `A_{n,m}(A, B)`, the average over the words of the real part of their trace. -/
noncomputable def avgTrace (d n m : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (1 / (Nat.choose (n + m) n : ℝ)) * ∑ f ∈ words n m, (Matrix.trace (wordProd d n m A B f)).re

/-- The lower bound of the refined BMV conjecture: for every positive `d, n, m` and every Hermitian
`H, K : Matrix (Fin d) (Fin d) ℂ`, the averaged real trace of the words in `e ^ H` and `e ^ K` with
`n` and `m` letters dominates `Tr (e ^ (nH + mK))`. -/
theorem main (d n m : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (H K : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian) (hK : K.IsHermitian) :
    avgTrace d n m (NormedSpace.exp H) (NormedSpace.exp K) ≥
      (Matrix.trace (NormedSpace.exp ((n : ℝ) • H + (m : ℝ) • K))).re := by
  sorry

end OMA.S_refined_bmv_general_lower_bound
