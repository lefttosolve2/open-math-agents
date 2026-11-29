import Mathlib

/-!
# Minimum degree and size conditions for the proper connection number (case k = 2, δ ≥ 3)

Source: https://arxiv.org/abs/1806.09452
Credit: Sudharsan Rajendiran

The paper (arXiv:1806.09452) proves: for a connected graph G of order n, minimum degree δ and
k ≥ 3, if |E(G)| ≥ C(n - m - (k+1-m)(δ+1), 2) + (k+1-m) C(δ+1, 2) + k + 2 then pc(G) ≤ k, with
m = ⌊k/(δ-1)⌋ for δ ≥ 2. It also treats k = 2, δ = 2. For k = 2 and δ ≥ 3 the authors conjecture
pc(G) ≤ 2 under the same size assumption, where m = 1 if δ = 3 and m = 0 if δ ≥ 4.

With k = 2 the assumption reads |E(G)| ≥ C(n - m - (3-m)(δ+1), 2) + (3-m) C(δ+1, 2) + 4.

Conventions: G is a simple graph on `Fin n`, connected, with minimum degree exactly δ.
pc(G) ≤ 2 means: there is a colouring of the edges with 2 colours (a map on `Sym2 (Fin n)`,
only its values on edges matter) such that every two vertices are joined by a proper path,
i.e. a path in which any two consecutive edges get different colours. We add the hypothesis
n ≥ m + (3-m)(δ+1), so that the top entry of the first binomial coefficient is a genuine
natural number (as implicit in the formula); this avoids truncated subtraction.
-/

namespace OMA.S_arxiv_1806_09452

/-- The parameter m of the conjecture: 1 if δ = 3 and 0 if δ ≥ 4. -/
def mPar (δ : ℕ) : ℕ := if δ = 3 then 1 else 0

/-- A walk is proper for the colouring `c` if any two consecutive edges have distinct colours.
The i-th edge of `p` joins `p.getVert i` and `p.getVert (i+1)`. -/
def IsProperWalk {n : ℕ} {G : SimpleGraph (Fin n)} (c : Sym2 (Fin n) → Fin 2) {u v : Fin n}
    (p : G.Walk u v) : Prop :=
  ∀ i : ℕ, i + 1 < p.length →
    c (s(p.getVert i, p.getVert (i + 1))) ≠
      c (s(p.getVert (i + 1), p.getVert (i + 2)))

/-- `G` has proper connection number at most 2: some 2-colouring of the edges makes every two
vertices joined by a proper path. -/
def PcLeTwo {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ c : Sym2 (Fin n) → Fin 2, ∀ u v : Fin n, ∃ p : G.Walk u v, p.IsPath ∧ IsProperWalk c p

theorem main :
    ∀ (n δ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected → 3 ≤ δ → G.minDegree = δ →
      mPar δ + (3 - mPar δ) * (δ + 1) ≤ n →
      (n - mPar δ - (3 - mPar δ) * (δ + 1)).choose 2 + (3 - mPar δ) * (δ + 1).choose 2 + 4
        ≤ G.edgeFinset.card →
      PcLeTwo G := by
  sorry

end OMA.S_arxiv_1806_09452
