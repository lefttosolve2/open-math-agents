import OMAStatements.S_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs
import Mathlib

/-!
Reduction of the Erdős–Gyárfás power-of-two cycle conjecture
(`wp-erdos-gyarfas-conjecture-on-cycles-with-power-of-two-lengths-in-cubic-graphs`) to connected,
`K_4`-free, edge-minimal graphs of minimum degree `3` on at least `5` vertices, split into cubic
graphs (`H1`, `Δ = 3`) and non-cubic edge-minimal graphs (`H2`, `Δ ≥ 4`).

We prove unconditionally:
1. Any `4`-clique yields an explicit `4`-cycle (`4 = 2^2`), so any counterexample is `K_4`-free
   (`G.CliqueFree 4`) and hence has at least `5` vertices.
2. Passing to a connected component preserves `3 ≤ minDegree` and strictly decreases `|V|` when
   `G` is disconnected; deleting an edge between two vertices of degree `≥ 4` preserves
   `3 ≤ minDegree` and strictly decreases `|E|`.
3. By induction on `|V|` and `|E|`, every graph with `3 ≤ G.minDegree` contains a connected,
   `K_4`-free subgraph `H` on `≥ 5` vertices with `3 ≤ H.minDegree` in which every edge has at
   least one endpoint of degree `3`.
-/

namespace OMA.R_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs_R2

open SimpleGraph
open scoped Classical

private lemma four_cycle_of_clique_four {V : Type} [Fintype V] {G : SimpleGraph V}
    (S : Finset V) (hS : G.IsNClique 4 S) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ ∃ k : ℕ, c.length = 2 ^ k := by
  have hcard : Fintype.card S = 4 := by rw [Fintype.card_coe, hS.2]
  let e : Fin 4 ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  let a : V := (e 0).1
  let b : V := (e 1).1
  let c : V := (e 2).1
  let d : V := (e 3).1
  have hne : ∀ i j : Fin 4, i ≠ j → (e i).1 ≠ (e j).1 := fun i j hij h =>
    hij (e.injective (Subtype.ext h))
  have hadj : ∀ i j : Fin 4, i ≠ j → G.Adj (e i).1 (e j).1 := fun i j hij =>
    hS.1 (e i).2 (e j).2 (hne i j hij)
  have hab : G.Adj a b := hadj 0 1 (by decide)
  have hbc : G.Adj b c := hadj 1 2 (by decide)
  have hcd : G.Adj c d := hadj 2 3 (by decide)
  have hda : G.Adj d a := hadj 3 0 (by decide)
  let cyc : G.Walk a a := Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hda Walk.nil)))
  have hnodup : cyc.support.tail.Nodup := by
    change ([b, c, d, a] : List V).Nodup
    dsimp [a, b, c, d]
    simp [hne 1 2 (by decide), hne 1 3 (by decide), hne 1 0 (by decide),
      hne 2 3 (by decide), hne 2 0 (by decide), hne 3 0 (by decide)]
  have hcycle : cyc.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨⟨?_⟩, by simp [cyc], hnodup⟩
    simp only [cyc, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, List.nodup_nil, and_true, Sym2.eq_iff]
    dsimp [a, b, c, d]
    simp [hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide),
      hne 1 0 (by decide), hne 1 2 (by decide), hne 1 3 (by decide),
      hne 2 0 (by decide), hne 2 3 (by decide),
      hne 3 0 (by decide)]
  exact ⟨a, cyc, hcycle, 2, by simp [cyc]⟩

private lemma min_degree_iff_forall {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h3 : 3 ≤ G.minDegree) :
    Nonempty V ∧ ∀ v : V, 3 ≤ G.degree v := by
  have hne : Nonempty V := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have h0 : G.minDegree = 0 := by simp [SimpleGraph.minDegree]
    omega
  exact ⟨hne, fun v => h3.trans (G.minDegree_le_degree v)⟩

private lemma card_ge_five_of_cliqueFree_four {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h3 : 3 ≤ G.minDegree) (hcf : G.CliqueFree 4) :
    5 ≤ Fintype.card V := by
  obtain ⟨⟨v₀⟩, hdeg⟩ := min_degree_iff_forall G h3
  have h4 : 4 ≤ Fintype.card V := by
    have hsub : G.neighborFinset v₀ ⊆ Finset.univ.erase v₀ := by
      intro w hw
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v₀ w).mp hw)).symm, Finset.mem_univ w⟩
    have hle := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ v₀),
      Finset.card_univ] at hle
    have := hdeg v₀
    omega
  by_contra hlt
  have hEq4 : Fintype.card V = 4 := by omega
  apply hcf Finset.univ
  refine ⟨?_, by rw [Finset.card_univ, hEq4]⟩
  intro x _ y _ hxy
  by_contra hna
  have hsub : G.neighborFinset x ⊆ (Finset.univ.erase x).erase y := by
    intro w hw
    have hxw := (G.mem_neighborFinset x w).mp hw
    refine Finset.mem_erase.mpr ⟨fun h => hna (h ▸ hxw), ?_⟩
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hxw).symm, Finset.mem_univ w⟩
  have hle := Finset.card_le_card hsub
  rw [G.card_neighborFinset_eq_degree,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩),
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hEq4] at hle
  have := hdeg x
  omega

/-- Cubic case (`Δ = 3`): every connected, `K_4`-free, `3`-regular graph on at least `5` vertices
contains a cycle whose length is a power of two. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    5 ≤ Fintype.card V → G.Connected → G.CliqueFree 4 →
    (∀ v : V, G.degree v = 3) →
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ ∃ k : ℕ, c.length = 2 ^ k

/-- Non-cubic edge-minimal case (`Δ ≥ 4`): every connected, `K_4`-free graph on at least `5`
vertices with `3 ≤ G.minDegree`, `4 ≤ G.maxDegree`, and every edge incident to a degree-`3`
vertex contains a cycle whose length is a power of two. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    5 ≤ Fintype.card V → G.Connected → G.CliqueFree 4 →
    3 ≤ G.minDegree → 4 ≤ G.maxDegree →
    (∀ u v : V, G.Adj u v → G.degree u = 3 ∨ G.degree v = 3) →
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ ∃ k : ℕ, c.length = 2 ^ k

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs.main := by
  intro h1 h2 V _ G _ hmin3
  have reduce : ∀ n : ℕ, ∀ (W : Type) [Fintype W], Fintype.card W = n →
      ∀ m : ℕ, ∀ (H : SimpleGraph W) [DecidableRel H.Adj], H.edgeFinset.card = m →
        3 ≤ H.minDegree →
        ∃ (v : W) (c : H.Walk v v), c.IsCycle ∧ ∃ k : ℕ, c.length = 2 ^ k := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ihn =>
      intro W _ hcardW m
      induction m using Nat.strong_induction_on with
      | h m ihm =>
        intro H _ hedgeH hHmin3
        by_cases hcf : H.CliqueFree 4
        · have hW5 := card_ge_five_of_cliqueFree_four H hHmin3 hcf
          obtain ⟨⟨w₀⟩, hdeg3⟩ := min_degree_iff_forall H hHmin3
          by_cases hconn : H.Connected
          · by_cases hdel : ∃ u v : W, H.Adj u v ∧ 4 ≤ H.degree u ∧ 4 ≤ H.degree v
            · obtain ⟨u, v, huv, hdu, hdv⟩ := hdel
              let H' := H.deleteEdges {s(u, v)}
              have hltE : H'.edgeFinset.card < m := by
                rw [← hedgeH]
                have hmem : s(u, v) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
                have hsub : H'.edgeFinset ⊆ H.edgeFinset.erase s(u, v) := by
                  intro e he
                  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges] at he
                  exact Finset.mem_erase.mpr ⟨he.2, SimpleGraph.mem_edgeFinset.mpr he.1⟩
                have h1 := Finset.card_le_card hsub
                have h2 := Finset.card_erase_add_one hmem
                omega
              have hminH' : 3 ≤ H'.minDegree := by
                have hne : Nonempty W := ⟨w₀⟩
                obtain ⟨z, hz⟩ := H'.exists_minimal_degree_vertex
                rw [hz]
                have hdz : 3 ≤ H'.degree z := by
                  by_cases hzu : z = u
                  · subst hzu
                    have hsub : (H.neighborFinset z).erase v ⊆ H'.neighborFinset z := by
                      intro w hw
                      have hw' := Finset.mem_erase.mp hw
                      have hzw : H.Adj z w := (H.mem_neighborFinset z w).mp hw'.2
                      rw [H'.mem_neighborFinset, SimpleGraph.deleteEdges_adj]
                      refine ⟨hzw, ?_⟩
                      intro hEq
                      rw [Set.mem_singleton_iff] at hEq
                      rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨h1, _⟩
                      · exact hw'.1 rfl
                      · exact H.ne_of_adj huv h1
                    have hle := Finset.card_le_card hsub
                    rw [H'.card_neighborFinset_eq_degree] at hle
                    have her := Finset.card_erase_add_one ((H.mem_neighborFinset z v).mpr huv)
                    rw [H.card_neighborFinset_eq_degree] at her
                    omega
                  · by_cases hzv : z = v
                    · subst hzv
                      have hsub : (H.neighborFinset z).erase u ⊆ H'.neighborFinset z := by
                        intro w hw
                        have hw' := Finset.mem_erase.mp hw
                        have hzw : H.Adj z w := (H.mem_neighborFinset z w).mp hw'.2
                        rw [H'.mem_neighborFinset, SimpleGraph.deleteEdges_adj]
                        refine ⟨hzw, ?_⟩
                        intro hEq
                        rw [Set.mem_singleton_iff] at hEq
                        rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, rfl⟩
                        · exact H.ne_of_adj huv h1.symm
                        · exact hw'.1 rfl
                      have hle := Finset.card_le_card hsub
                      rw [H'.card_neighborFinset_eq_degree] at hle
                      have her := Finset.card_erase_add_one ((H.mem_neighborFinset z u).mpr huv.symm)
                      rw [H.card_neighborFinset_eq_degree] at her
                      omega
                    · have hsub : H.neighborFinset z ⊆ H'.neighborFinset z := by
                        intro w hw
                        have hzw : H.Adj z w := (H.mem_neighborFinset z w).mp hw
                        rw [H'.mem_neighborFinset, SimpleGraph.deleteEdges_adj]
                        refine ⟨hzw, ?_⟩
                        intro hEq
                        rw [Set.mem_singleton_iff] at hEq
                        rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
                        · exact hzu h1
                        · exact hzv h1
                      have hle := Finset.card_le_card hsub
                      rw [H.card_neighborFinset_eq_degree, H'.card_neighborFinset_eq_degree] at hle
                      exact (hdeg3 z).trans hle
                exact hdz
              obtain ⟨x, c, hc, k, hk⟩ := ihm H'.edgeFinset.card hltE H' rfl hminH'
              let f : H' →g H := Hom.ofLE (SimpleGraph.deleteEdges_le _)
              exact ⟨x, c.map f, hc.map Function.injective_id, k, by simpa using hk⟩
            · push Not at hdel
              have hemin : ∀ u v : W, H.Adj u v → H.degree u = 3 ∨ H.degree v = 3 := by
                intro u v huv
                by_contra hboth
                push Not at hboth
                have hdu := hdeg3 u
                have hdv := hdeg3 v
                have hltv := hdel u v huv (by omega)
                omega
              by_cases hmax4 : 4 ≤ H.maxDegree
              · exact h2 W H hW5 hconn hcf hHmin3 hmax4 hemin
              · have hreg : ∀ v : W, H.degree v = 3 := by
                  intro v
                  have h1 := hdeg3 v
                  have h2 := H.degree_le_maxDegree v
                  omega
                exact h1 W H hW5 hconn hcf hreg
          · let C := H.connectedComponentMk w₀
            let S : Set W := {w : W | H.connectedComponentMk w = C}
            have hcardS : Fintype.card S < n := by
              rw [← hcardW]
              have hne_all : ∃ w : W, w ∉ S := by
                by_contra hall
                push Not at hall
                apply hconn
                have : Nonempty W := ⟨w₀⟩
                exact ⟨fun a b => ConnectedComponent.exact ((hall a).trans (hall b).symm)⟩
              obtain ⟨w, hw⟩ := hne_all
              have hsub : (Finset.univ.filter (fun x : W => x ∈ S)) ⊂ Finset.univ := by
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨Finset.subset_univ _, fun hEq => ?_⟩
                have : w ∈ Finset.univ.filter (fun x : W => x ∈ S) := by rw [hEq]; exact Finset.mem_univ w
                exact hw (Finset.mem_filter.mp this).2
              simpa [Fintype.card_subtype] using Finset.card_lt_card hsub
            have hminS : 3 ≤ (H.induce S).minDegree := by
              have : Nonempty S := ⟨⟨w₀, rfl⟩⟩
              obtain ⟨z, hz⟩ := (H.induce S).exists_minimal_degree_vertex
              rw [hz]
              have hsub : H.neighborFinset z.1 ⊆ ((H.induce S).neighborFinset z).image Subtype.val := by
                intro w hw
                have hzw : H.Adj z.1 w := (H.mem_neighborFinset z.1 w).mp hw
                have hwS : w ∈ S := (ConnectedComponent.sound hzw.reachable).symm.trans z.2
                exact Finset.mem_image.mpr ⟨⟨w, hwS⟩, ((H.induce S).mem_neighborFinset z ⟨w, hwS⟩).mpr hzw, rfl⟩
              have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
              rw [H.card_neighborFinset_eq_degree, (H.induce S).card_neighborFinset_eq_degree] at hle
              exact (hdeg3 z.1).trans hle
            obtain ⟨x, c, hc, k, hk⟩ :=
              ihn (Fintype.card S) hcardS S rfl (H.induce S).edgeFinset.card (H.induce S) rfl hminS
            exact ⟨x.1, c.map (Embedding.induce (G := H) S).toHom,
              hc.map (Embedding.induce (G := H) S).injective, k,
              (Walk.length_map (Embedding.induce (G := H) S).toHom c).trans hk⟩
        · unfold CliqueFree at hcf
          push Not at hcf
          obtain ⟨S, hS⟩ := hcf
          exact four_cycle_of_clique_four S hS
  exact reduce (Fintype.card V) V rfl G.edgeFinset.card G rfl hmin3

end OMA.R_wp_erdos_gyarfas_conjecture_on_cycles_with_power_of_two_lengths_in_cubic_graphs_R2
