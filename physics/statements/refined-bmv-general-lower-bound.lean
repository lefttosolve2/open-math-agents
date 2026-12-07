import Mathlib

/-!
# General lower bound of the refined Bessis–Moussa–Villani conjecture

Let `d, n, m` be positive integers and let `H, K ∈ M_d(ℂ)` be Hermitian matrices.  Set
`A = e^H` and `B = e^K` (matrix exponential).

`W_{n,m}(A,B)` denotes the set of formal words with exactly `n` copies of `A` and `m` copies of
`B`, each distinct ordering counted once, and

`𝒜_{n,m}(A,B) = 1 / C(n+m, n) * ∑_{W ∈ W_{n,m}(A,B)} Re Tr(W)`.

The statement asks whether, for every such choice of dimension, integers and Hermitian matrices,

`𝒜_{n,m}(e^H, e^K) ≥ Tr(e^{nH+mK})`.

A word `W` is encoded by the function `Fin (n + m) → Bool` that records, position by position,
whether the letter is `A` (true) or `B` (false); the product of the word is the product of the
letters in that order.  This is the lower bound of the refined BMV conjecture (the upper bound was
disproved by Cha and Lee in 2026).
-/

namespace OMA.Physics.refined_bmv_general_lower_bound

open Finset

/-- The set of words with exactly `n` copies of `A` and `m` copies of `B`, encoded by the
positions of `A`. -/
def wordSet (n m : ℕ) : Finset (Fin (n + m) → Bool) :=
  Finset.univ.filter (fun w => (Finset.univ.filter (fun i => w i = true)).card = n)

/-- The matrix product of the word `w`, read from left to right. -/
def wordProd {d n m : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (w : Fin (n + m) → Bool) :
    Matrix (Fin d) (Fin d) ℂ :=
  List.prod (List.ofFn fun i => if w i = true then A else B)

/-- `𝒜_{n,m}(A,B) = 1 / C(n+m, n) * ∑_W Re Tr(W)`. -/
noncomputable def wordAverage {d : ℕ} (n m : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (1 / (Nat.choose (n + m) n : ℝ)) *
    ∑ w ∈ wordSet n m, (Matrix.trace (wordProd A B w)).re

/-- The statement: for every dimension `d ≥ 1`, all positive `n, m` and all Hermitian
`H, K ∈ M_d(ℂ)`, the word average of `e^H` and `e^K` is at least `Tr(e^{nH+mK})`. -/
def main : Prop :=
  ∀ (d : ℕ) (_hd : 1 ≤ d) (n m : ℕ) (_hn : 1 ≤ n) (_hm : 1 ≤ m)
    (H K : Matrix (Fin d) (Fin d) ℂ) (_hH : H.IsHermitian) (_hK : K.IsHermitian),
    wordAverage n m (NormedSpace.exp H) (NormedSpace.exp K) ≥
      (Matrix.trace (NormedSpace.exp ((n : ℕ) • H + (m : ℕ) • K))).re

end OMA.Physics.refined_bmv_general_lower_bound
