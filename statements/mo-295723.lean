import Mathlib

/-!
# A bilinear zero on every matching of a decomposition of K_{m,n} into m + n - 2 matchings

Source: https://mathoverflow.net/questions/295723
Credit: @MBMMurad

Let J be the m × n all-ones matrix and J = A₁ + ⋯ + A_K a decomposition into 0/1 matrices with at
most one 1 in every row and column. The question: if K = m + n - 2, must there be a nonzero x ∈ ℂⁿ
such that A₁x, ..., A_Kx all lie in a proper subspace of ℂᵐ? The asker notes this is equivalent to
nonzero x ∈ ℂⁿ, y ∈ ℂᵐ with yᵀA₁x = ⋯ = yᵀA_Kx = 0, and restates it for the complete bipartite
graph as a disjoint union of m + n - 2 matchings, with nonzero f : U → ℂ, g : V → ℂ such that
∑_{(u,v) ∈ M} f(u)g(v) = 0 for each matching M. We state the positive answer in this form.

Conventions: the parts are `Fin m` and `Fin n` with m, n > 0. The decomposition is a coloring
`c` of the edges with `m + n - 2` colors in which each color class is a matching; a color may be
unused (a zero matrix Aᵢ). The products are bilinear (no complex conjugation). When
min(m, n) = 1 no such coloring exists, since some vertex has max(m, n) > m + n - 2 edges.
-/

namespace OMA.S_mo_295723

/-- Each color class of `c` is a matching: no color repeats in a row or in a column. -/
def IsMatchingColoring {m n K : ℕ} (c : Fin m → Fin n → Fin K) : Prop :=
  (∀ i j j', c i j = c i j' → j = j') ∧ (∀ i i' j, c i j = c i' j → i = i')

/-- `∑_{(i,j) : c i j = k} f i * g j`, the bilinear sum over the matching of color `k`. -/
def matchingSum {m n K : ℕ} {R : Type*} [Semiring R]
    (c : Fin m → Fin n → Fin K) (f : Fin m → R) (g : Fin n → R) (k : Fin K) : R :=
  ∑ i : Fin m, ∑ j : Fin n, if c i j = k then f i * g j else 0

/-- `f` and `g` are nonzero and the bilinear sum vanishes on every matching. -/
def Annihilates {m n K : ℕ} {R : Type*} [Semiring R]
    (c : Fin m → Fin n → Fin K) (f : Fin m → R) (g : Fin n → R) : Prop :=
  (∃ i, f i ≠ 0) ∧ (∃ j, g j ≠ 0) ∧ ∀ k, matchingSum c f g k = 0

/-- Every decomposition of K_{m,n} into m + n - 2 matchings admits such f and g. -/
theorem main : ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ c : Fin m → Fin n → Fin (m + n - 2),
      IsMatchingColoring c → ∃ (f : Fin m → ℂ) (g : Fin n → ℂ), Annihilates c f g := by
  sorry

end OMA.S_mo_295723
