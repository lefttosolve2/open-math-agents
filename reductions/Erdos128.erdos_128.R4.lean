import FormalConjectures.ErdosProblems.«128»
import Mathlib

/-!
# Normalized `Fin n`, non-bipartite, and subset-averaging reduction for Erdős Problem 128

Reduces Erdős Problem 128 (every triangle-free graph on `n` vertices has an induced
subgraph on `≥ (n - 1) / 2` vertices spanning at most `n² / 50` edges) to normalized
finite graphs on `Fin n` that are simultaneously non-bipartite, have maximum degree
`< (n - 1) / 2`, have at least `4` vertices, and exceed the subset-averaging edge
threshold `2 * n² / 25`:
- `H1`: Unconditional structural obstructions on `Fin n` — any triangle-free
  counterexample `G : SimpleGraph (Fin n)` must satisfy `4 ≤ n`, `¬ G.IsBipartite`,
  `∀ v, 2 * G.degree v + 1 < n`, and `2 * n² < 25 * G.edgeFinset.card` (proved by
  bipartite color-class extraction, independent neighborhood extraction, and exact
  binomial double-counting over `⌊n / 2⌋`-element subsets). (Provable.)
- `H2`: Open non-bipartite dense core on `Fin n` (eliminating arbitrary `Type V`,
  `Set V`, `Set.ncard`, bipartite graphs, high-degree vertices, and sparse graphs
  with `25 * |E(G)| ≤ 2 * n²`).
-/

namespace OMA.R_Erdos128_erdos_128_R4

open SimpleGraph Finset
open scoped Classical

/-- Unconditional structural obstructions for any triangle-free counterexample on `Fin n`:
`4 ≤ n`, non-bipartiteness, `∀ v, 2 * deg v + 1 < n`, and `2 * n² < 25 * |E(G)|` (provable). -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 →
    (∀ S : Finset (Fin n), n ≤ 2 * S.card + 1 →
      n ^ 2 < 50 * (G.induce (S : Set (Fin n))).edgeFinset.card) →
    4 ≤ n ∧ ¬ G.IsBipartite ∧
      (∀ v : Fin n, 2 * G.degree v + 1 < n) ∧
      2 * n ^ 2 < 25 * G.edgeFinset.card

/-- Open non-bipartite dense core on `Fin n`: every triangle-free non-bipartite graph on
`Fin n` (`n ≥ 4`) with `2 * n² < 25 * |E(G)|` and `∀ v, 2 * deg v + 1 < n` admits a sparse
half `S` with `n ≤ 2 * |S| + 1` and `50 * |E(G[S])| ≤ n²`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 →
    4 ≤ n → ¬ G.IsBipartite →
    (∀ v : Fin n, 2 * G.degree v + 1 < n) →
    2 * n ^ 2 < 25 * G.edgeFinset.card →
    ∃ S : Finset (Fin n), n ≤ 2 * S.card + 1 ∧
      50 * (G.induce (S : Set (Fin n))).edgeFinset.card ≤ n ^ 2

theorem main : H1 → H2 → type_of% @Erdos128.erdos_128 := by
  intro h1 h2 V _ G hdense hcf
  let n : ℕ := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let G' : SimpleGraph (Fin n) := SimpleGraph.comap e.symm G
  have hiso : G' ≃g G := {
    toEquiv := e.symm
    map_rel_iff' := by intro a b; rfl
  }
  have hcf' : G'.CliqueFree 3 := by
    intro s hs
    have himg : G.IsNClique 3 (s.map e.symm.toEmbedding) := by
      refine ⟨?_, by rw [Finset.card_map]; exact hs.2⟩
      intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
      have hab : a ≠ b := fun h => hxy (congrArg e.symm h)
      exact hs.1 ha hb hab
    exact hcf _ himg
  have hdense' : ∀ S : Finset (Fin n), n ≤ 2 * S.card + 1 →
      n ^ 2 < 50 * (G'.induce (S : Set (Fin n))).edgeFinset.card := by
    intro S hS
    let V' : Set V := e.symm '' (S : Set (Fin n))
    have hV'card : V'.ncard = S.card := by
      rw [Set.ncard_image_of_injective _ e.symm.injective, Set.ncard_coe_finset]
    have hV'ge : 2 * V'.ncard + 1 ≥ Fintype.card V := by
      change n ≤ 2 * V'.ncard + 1
      rw [hV'card]
      exact hS
    have hgt := hdense V' hV'ge
    -- Show `(G.induce V').edgeSet.ncard = (G'.induce S).edgeFinset.card`.
    let φ : (S : Set (Fin n)) ≃ V' :=
      { toFun := fun x => ⟨e.symm x.1, Set.mem_image_of_mem e.symm x.2⟩
        invFun := fun y => ⟨e y.1, by
          obtain ⟨a, ha, hay⟩ := y.2
          have : e y.1 = a := by rw [← hay, Equiv.apply_symm_apply]
          rwa [this]⟩
        left_inv := fun ⟨a, _⟩ => Subtype.ext (e.apply_symm_apply a)
        right_inv := fun ⟨b, _⟩ => Subtype.ext (e.symm_apply_apply b) }
    have hcard_edges : (G.induce V').edgeSet.ncard = (G'.induce (S : Set (Fin n))).edgeFinset.card := by
      have hfin : (G.induce V').edgeSet.Finite := Set.toFinite _
      rw [Set.ncard_eq_toFinset_card _ hfin]
      refine Finset.card_bij (fun ed _ => Sym2.map φ.symm ed) ?_ ?_ ?_
      · intro ed hed
        rw [Set.Finite.mem_toFinset] at hed
        rw [SimpleGraph.mem_edgeFinset]
        rcases ed with ⟨x, y⟩
        change G.Adj (e.symm (φ.symm x).1) (e.symm (φ.symm y).1)
        have hx : e.symm (φ.symm x).1 = x.1 := by dsimp [φ]; exact e.symm_apply_apply x.1
        have hy : e.symm (φ.symm y).1 = y.1 := by dsimp [φ]; exact e.symm_apply_apply y.1
        rw [hx, hy]
        exact hed
      · intro ed₁ _ ed₂ _ heq
        exact Sym2.map.injective φ.symm.injective heq
      · intro ed hed
        rw [SimpleGraph.mem_edgeFinset] at hed
        refine ⟨Sym2.map φ ed, ?_, ?_⟩
        · rw [Set.Finite.mem_toFinset]
          rcases ed with ⟨x, y⟩
          exact hed
        · rcases ed with ⟨x, y⟩
          simp only [Sym2.map_pair_eq, Equiv.symm_apply_apply]
    change n ^ 2 < 50 * (G.induce V').edgeSet.ncard at hgt
    rw [← hcard_edges]
    exact hgt
  obtain ⟨hn4, hnbip, hdeg, hedge⟩ := h1 n G' hcf' hdense'
  obtain ⟨S, hS_half, hS_sparse⟩ := h2 n G' hcf' hn4 hnbip hdeg hedge
  have hgt := hdense' S hS_half
  have hle : 50 * (G'.induce (S : Set (Fin n))).edgeFinset.card ≤ n ^ 2 := by
    convert hS_sparse
  omega

end OMA.R_Erdos128_erdos_128_R4
