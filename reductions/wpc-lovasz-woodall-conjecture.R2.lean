import OMAStatements.S_wpc_lovasz_woodall_conjecture
import Mathlib

/-!
Reduction of the Lovász–Woodall conjecture (`wpc-lovasz-woodall-conjecture`) by proving the
minimum-degree bound `∀ v, k ≤ G.degree v` for every `k`-connected graph and the matching-order
bound `2k ≤ |V|`, then splitting `k = 2` (`H1`) from `k ≥ 3` (`H2`).

We prove unconditionally:
1. If `G` is `k`-vertex-connected (`k < |V|` and deleting any `< k` vertices leaves a connected
   induced subgraph), then `∀ v : V, k ≤ G.degree v`: otherwise deleting `G.neighborFinset v`
   would isolate `v` inside an induced subgraph on at least `2` vertices.
2. Any set `L` of `k` pairwise vertex-disjoint edges of `G` has `2k` distinct endpoints, so
   `2 * k ≤ Fintype.card V`.
-/

namespace OMA.R_wpc_lovasz_woodall_conjecture_R2

open OMA.S_wpc_lovasz_woodall_conjecture SimpleGraph
open scoped Classical

private lemma min_degree_of_kConnected {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hconn : IsKConnected G k) :
    ∀ v : V, k ≤ G.degree v := by
  intro v
  by_contra hlt
  have hcard : (G.neighborFinset v).card < k := by
    rw [G.card_neighborFinset_eq_degree]
    omega
  have hc := hconn.2 (G.neighborFinset v) hcard
  have hv_mem : v ∈ ((G.neighborFinset v : Set V)ᶜ) := by
    simp
  have hex_other : ∃ w : V, w ≠ v ∧ w ∉ G.neighborFinset v := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset V) ⊆ insert v (G.neighborFinset v) := by
      intro w _
      by_cases hwv : w = v
      · exact Finset.mem_insert.mpr (Or.inl hwv)
      · exact Finset.mem_insert.mpr (Or.inr (hall w hwv))
    have hle := Finset.card_le_card hsub
    have hins : (insert v (G.neighborFinset v)).card ≤ (G.neighborFinset v).card + 1 :=
      Finset.card_insert_le _ _
    rw [Finset.card_univ] at hle
    have := hconn.1
    omega
  obtain ⟨w, hwv, hwn⟩ := hex_other
  have hw_mem : w ∈ ((G.neighborFinset v : Set V)ᶜ) := hwn
  obtain ⟨p⟩ := hc.preconnected ⟨v, hv_mem⟩ ⟨w, hw_mem⟩
  cases p with
  | nil => exact hwv rfl
  | @cons _ b _ hab _ =>
    have hvb : G.Adj v b.1 := hab
    exact b.2 ((G.mem_neighborFinset v b.1).mpr hvb)

private lemma two_mul_card_le_of_matching {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (L : Finset (Sym2 V)) (hL : IsIndependentEdges G L) :
    2 * L.card ≤ Fintype.card V := by
  let U : Finset V := L.biUnion (fun e => Finset.univ.filter (fun v => v ∈ e))
  have hU_card : U.card = 2 * L.card := by
    rw [Finset.card_biUnion]
    · have heach : ∀ e ∈ L, (Finset.univ.filter (fun v : V => v ∈ e)).card = 2 := by
        intro e he
        have heG : e ∈ G.edgeSet := hL.1 he
        induction e using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a b := by simpa [SimpleGraph.mem_edgeSet] using heG
          have hset : Finset.univ.filter (fun v : V => v ∈ s(a, b)) = {a, b} := by
            ext v
            simp [Sym2.mem_iff]
          rw [hset, Finset.card_pair (G.ne_of_adj hab)]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro e he f hf hef
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hve hvf
      exact hL.2 e he f hf hef v (Finset.mem_filter.mp hve).2 (Finset.mem_filter.mp hvf).2
  have hle : U.card ≤ Fintype.card V := by
    simpa [Finset.card_univ] using Finset.card_le_univ U
  omega

/-- The `k = 2` case: in any `2`-connected graph on at least `4` vertices with minimum degree
`≥ 2`, any two independent edges lie on a common cycle. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    4 ≤ Fintype.card V → (∀ v : V, 2 ≤ G.degree v) → IsKConnected G 2 →
    ∀ L : Finset (Sym2 V), IsIndependentEdges G L → L.card = 2 →
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ ∀ e ∈ L, e ∈ p.edges

/-- The `k ≥ 3` case: in any `k`-connected graph on at least `2k` vertices with minimum degree
`≥ k`, any `k` independent edges `L` (with `k` even or `G - L` connected) lie on a common cycle. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
    3 ≤ k → 2 * k ≤ Fintype.card V → (∀ v : V, k ≤ G.degree v) → IsKConnected G k →
    ∀ L : Finset (Sym2 V), IsIndependentEdges G L → L.card = k →
    (Even k ∨ (G.deleteEdges (L : Set (Sym2 V))).Connected) →
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ ∀ e ∈ L, e ∈ p.edges

theorem main : H1 → H2 → type_of% @OMA.S_wpc_lovasz_woodall_conjecture.main := by
  intro h1 h2 V _ _ G k hk hconn L hL hLcard hpar
  have hmin := min_degree_of_kConnected G k hconn
  have hord : 2 * k ≤ Fintype.card V := by
    have := two_mul_card_le_of_matching G L hL
    omega
  rcases eq_or_lt_of_le hk with rfl | hk3
  · exact h1 V G (by omega) hmin hconn L hL hLcard
  · exact h2 V G k hk3 hord hmin hconn L hL hLcard hpar

end OMA.R_wpc_lovasz_woodall_conjecture_R2
