import Mathlib

/-!
# Lines on Fano complete intersections

Source: https://mathoverflow.net/questions/147229
Credit: @SirMacke

Let `X ⊂ ℙⁿ` be a non-singular complete intersection of `s` hypersurfaces of degrees
`d₁, …, d_s` over an algebraically closed field `k` of characteristic zero, `d = d₁ + ⋯ + d_s`,
and suppose `X` is Fano, i.e. `d < n + 1`. Let `F₁(X)` be the Fano variety of lines in `X`.
For general `X`, `dim F₁(X) = 2n - d - s - 2` (*) whenever this number is non-negative; the
Debarre–de Jong conjecture asserts (*) for every such `X` when `s = 1`.
The question: does (*) still hold for all such `X` (not necessarily general) when `s > 1`?
(The formula is the corrected one, `2n - d - s - 2`, as in the source after the edit
following Jason Starr's comment.) We state the affirmative answer.

Encoding.
* `X` is cut out by homogeneous `f i ∈ k[x₀, …, xₙ]` of degree `d i ≥ 1` (`i : Fin s`).
  "Non-singular complete intersection" is the Jacobian criterion: at every nonzero common zero
  `x` of the `f i` the gradients `(∂ f i / ∂ x_j (x))_j`, `i : Fin s`, are linearly independent.
* A line in `X` is a 2-dimensional subspace `W ⊆ kⁿ⁺¹` on which every `f i` vanishes. We use the
  variety `S ⊆ k^(2 × (n+1))` of linearly independent pairs `(u, v)` with every `f i` vanishing
  on `span {u, v}`. The map `S → F₁(X)`, `(u, v) ↦ span {u, v}` is a principal `GL₂`-bundle
  (Zariski locally trivial), so `dim S = dim F₁(X) + 4`. `S` is locally closed, so its dimension
  is that of its Zariski closure, i.e. the Krull dimension of `k[S̄] = k[y] ⧸ I(S)`.
  Hence (*) reads `ringKrullDim (k[y] ⧸ I(S)) = 2n - d - s + 2`.
-/

namespace OMA.S_mo_147229

open MvPolynomial

/-- The set of pairs `(u, v)` (written as a point `p : Fin 2 × Fin (n+1) → k`, `u = p (0, ·)`,
`v = p (1, ·)`) of linearly independent vectors spanning a line contained in `{f i = 0}`. -/
def linePairs (k : Type) [Field k] (n s : ℕ) (f : Fin s → MvPolynomial (Fin (n + 1)) k) :
    Set (Fin 2 × Fin (n + 1) → k) :=
  {p | LinearIndependent k (fun a : Fin 2 => fun j : Fin (n + 1) => p (a, j)) ∧
    ∀ i : Fin s, ∀ a b : k,
      eval (fun j => a * p (0, j) + b * p (1, j)) (f i) = 0}

theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
      (n s : ℕ) (deg : Fin s → ℕ) (f : Fin s → MvPolynomial (Fin (n + 1)) k),
      1 < s →
      (∀ i, 1 ≤ deg i) →
      (∀ i, (f i).IsHomogeneous (deg i)) →
      -- non-singular complete intersection (Jacobian criterion)
      (∀ x : Fin (n + 1) → k, x ≠ 0 → (∀ i, eval x (f i) = 0) →
        LinearIndependent k (fun i : Fin s => fun j : Fin (n + 1) => eval x (pderiv j (f i)))) →
      -- Fano: d < n + 1
      (∑ i, deg i) < n + 1 →
      -- the expected dimension 2n - d - s - 2 is non-negative
      (0 : ℤ) ≤ 2 * (n : ℤ) - ((∑ i, deg i : ℕ) : ℤ) - (s : ℤ) - 2 →
      -- dim F₁(X) = 2n - d - s - 2, i.e. dim S = 2n - d - s + 2
      ringKrullDim (MvPolynomial (Fin 2 × Fin (n + 1)) k ⧸
          vanishingIdeal k (linePairs k n s f)) =
        ((2 * n + 2 - s - ∑ i, deg i : ℕ) : WithBot ℕ∞) := by
  sorry

end OMA.S_mo_147229
