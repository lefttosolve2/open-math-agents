import Mathlib

/-!
# Making a graph well-covered without changing its Shannon capacity

Source: https://mathoverflow.net/questions/109489
Credit: @petepp2

For every finite simple graph `G`, is there a finite simple graph `G'` containing `G` as an induced
subgraph, such that `G'` is well-covered (all maximal independent sets have the same size),
`α(G') = α(G)` and `Θ(G') = Θ(G)`? Here `Θ` is the Shannon capacity
`Θ(H) = sup_k α(H^{⊠k})^{1/k}` with `⊠` the strong product.

Induced subgraphs are given by graph embeddings. The strong power `H^{⊠k}` lives on `Fin k → V`:
two distinct tuples are adjacent if they are equal or adjacent in every coordinate. We state the
positive answer.
-/

namespace OMA.S_mo_109489

/-- The `k`-th strong power. -/
def strongPow {V : Type} (G : SimpleGraph V) (k : ℕ) : SimpleGraph (Fin k → V) :=
  SimpleGraph.fromRel fun x y => ∀ i, x i = y i ∨ G.Adj (x i) (y i)

/-- The Shannon capacity. -/
noncomputable def shannon {V : Type} (G : SimpleGraph V) : ℝ :=
  ⨆ k : ℕ, ((strongPow G (k + 1)).indepNum : ℝ) ^ ((1 : ℝ) / (k + 1))

/-- `G` is well-covered: all maximal independent sets have the same size. -/
def WellCovered {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ s t : Set V, G.IsIndepSet s → (∀ v ∉ s, ¬ G.IsIndepSet (insert v s)) →
    G.IsIndepSet t → (∀ v ∉ t, ¬ G.IsIndepSet (insert v t)) → s.ncard = t.ncard

/-- MathOverflow 109489: every finite graph is an induced subgraph of a well-covered graph with the
same independence number and Shannon capacity. -/
theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ∃ (m : ℕ) (G' : SimpleGraph (Fin m))
    (_ : G ↪g G'), WellCovered G' ∧ G'.indepNum = G.indepNum ∧ shannon G' = shannon G := by
  sorry

end OMA.S_mo_109489
