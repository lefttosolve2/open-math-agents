import Mathlib

/-!
# A logarithmic height bound for batch growth with reinforced selection

Source: https://mathoverflow.net/questions/151337

A vertex of weight w contributes w entries of its depth to the list of
sampling positions. Uniformly sampling a list entry therefore selects a
vertex proportionally to weight. The selected vertex gains one sampling
position, and each child adds one position at depth one greater. Every vertex
has positive weight, so the greatest sampled depth is exactly the tree height.

The finite-support batch law is q on 0 through M, with a fresh draw at each
step. The expectation operator recursively averages over the same transitions
as the original tree. The conclusion is a tail bound at every height, and
gives a summable failure bound at the specified logarithmic height. Since at
most M vertices are added each step, this implies the requested logarithmic
bound in the number of vertices too whenever q is not concentrated at zero:
independent batch draws have a positive chance of adding a vertex, so by the
strong law the number of vertices then grows at least linearly almost surely.
For zero batches only, the height is identically zero.
-/

open scoped BigOperators

namespace OMA.S_mo_151337

def grow (s : List ℕ) (d m : ℕ) : List ℕ :=
  s ++ (d :: List.replicate m (d + 1))

noncomputable def average (M : ℕ) (q : ℕ → ℝ) (f : List ℕ → ℝ) (s : List ℕ) : ℝ :=
  (s.map fun d => ∑ m ∈ Finset.range (M + 1), q m * f (grow s d m)).sum / s.length

noncomputable def expectation (M : ℕ) (q : ℕ → ℝ) (f : List ℕ → ℝ) :
    ℕ → List ℕ → ℝ
  | 0 => f
  | n + 1 => average M q (expectation M q f n)

def exceeds (h : ℕ) (s : List ℕ) : ℝ :=
  if ∃ d ∈ s, h ≤ d then 1 else 0

theorem main : ∀ (M : ℕ) (q : ℕ → ℝ),
    (∀ m ∈ Finset.range (M + 1), 0 ≤ q m) →
    (∑ m ∈ Finset.range (M + 1), q m) = 1 →
    (∀ n h : ℕ, expectation M q (exceeds h) n [0] ≤
      ((n + 1 : ℕ) : ℝ) ^ (1 + 2 * M) / 2 ^ h) ∧
    (∀ n : ℕ, expectation M q (exceeds ((1 + 2 * M + 2) * (Nat.log 2 (n + 1) + 1))) n [0] ≤
      1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
  sorry

end OMA.S_mo_151337
