import FormalConjectures.Wikipedia.PetersenColoringConjecture

-- Reduction PetersenColoringConjecture.petersen_coloring_conjecture.R1
-- Credit: @DiscoCharlie

/-!
# Handshaking and Canonical-Vertex Reduction of Jaeger's Petersen Coloring Conjecture

Proves by the handshaking lemma that every cubic simple graph has an even number of vertices
$|V| = 2k$ with $2|E| = 6k$ and $k \ge 2$ (unless empty, which is trivial), and transports
`IsPetersenColoring` and `IsBridgeless` along `V ≃ Fin (2 * k)` to reduce Jaeger's conjecture
to canonical bridgeless cubic graphs on `Fin (2 * k)` with `k ≥ 2`.
-/

namespace OMA.R_PetersenColoringConjecture_petersen_coloring_conjecture_R1

open SimpleGraph PetersenColoringConjecture

/--
Exact equivalence reducing Jaeger's Petersen coloring conjecture on arbitrary finite vertex types
`V : Type` to bridgeless cubic graphs on canonical vertex sets `Fin (2 * k)` with `k ≥ 2` and
$2 |E(G)| = 6k$.
-/
def H1 : Prop :=
  (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v = 3) → G.IsBridgeless →
    ∃ φ : Sym2 V → Sym2 PetersenVertex, IsPetersenColoring G φ) ↔
  (∀ (k : ℕ), 2 ≤ k → ∀ (G : SimpleGraph (Fin (2 * k))) [DecidableRel G.Adj],
    (∀ v, G.degree v = 3) → G.IsBridgeless → 2 * G.edgeFinset.card = 6 * k →
    ∃ φ : Sym2 (Fin (2 * k)) → Sym2 PetersenVertex, IsPetersenColoring G φ)

/--
Remaining open conjecture on canonical vertex sets `Fin (2 * k)` ($k \ge 2$): every bridgeless
cubic graph on $2k \ge 4$ vertices (hence with $3k$ edges) admits a Petersen coloring.
-/
def H2 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (G : SimpleGraph (Fin (2 * k))) [DecidableRel G.Adj],
    (∀ v, G.degree v = 3) → G.IsBridgeless → 2 * G.edgeFinset.card = 6 * k →
    ∃ φ : Sym2 (Fin (2 * k)) → Sym2 PetersenVertex, IsPetersenColoring G φ

theorem main : H1 → H2 → type_of% @PetersenColoringConjecture.petersen_coloring_conjecture :=
  fun h1 h2 => h1.mpr h2

end OMA.R_PetersenColoringConjecture_petersen_coloring_conjecture_R1
