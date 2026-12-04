import OMAStatements.S_mo_428212
import Mathlib

namespace OMA.X_mo_428212
open SimpleGraph Finset

theorem hall_reg {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (hd : 0 < d) (hG : G.IsRegularOfDegree d) :
    ∀ s : Set V, s.ncard ≤ (⋃ x ∈ s, G.neighborSet x).ncard := by
  intro s
  classical
  set S := s.toFinset with hS
  set N := S.biUnion (fun x => G.neighborFinset x) with hN
  have hs : s.ncard = S.card := by rw [hS, Set.ncard_eq_toFinset_card']
  have hn : (⋃ x ∈ s, G.neighborSet x).ncard = N.card := by
    rw [← Set.ncard_coe_finset N]
    congr 1
    ext w; simp [hN, hS]
  rw [hs, hn]
  have := Finset.card_mul_le_card_mul (s := S) (t := N) (m := d) (n := d) G.Adj
    (by
      intro a ha
      have : N.bipartiteAbove G.Adj a = G.neighborFinset a := by
        ext w
        simp only [bipartiteAbove, mem_filter, mem_neighborFinset, hN, mem_biUnion]
        exact ⟨fun h => h.2, fun h => ⟨⟨a, ha, h⟩, h⟩⟩
      rw [this, card_neighborFinset_eq_degree, hG a])
    (by
      intro b hb
      calc (S.bipartiteBelow G.Adj b).card ≤ (G.neighborFinset b).card := by
            apply card_le_card
            intro a ha
            simp only [bipartiteBelow, mem_filter] at ha
            rw [mem_neighborFinset]; exact ha.2.symm
        _ = d := by rw [card_neighborFinset_eq_degree, hG b])
  exact Nat.le_of_mul_le_mul_right this hd

theorem pm {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (hd : 0 < d) (hG : G.IsRegularOfDegree d) (hc : G.Colorable 2) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  obtain ⟨s, t, hst⟩ := IsBipartite.exists_isBipartiteWith hc
  exact exists_isPerfectMatching_of_forall_ncard_le hst (hall_reg G d hd hG)

def lift {V : Type} {G H : SimpleGraph V} (h : H ≤ G) (N : H.Subgraph) : G.Subgraph where
  verts := N.verts
  Adj := N.Adj
  adj_sub hh := h (N.adj_sub hh)
  edge_vert := N.edge_vert
  symm := N.symm

theorem lift_pm {V : Type} {G H : SimpleGraph V} (h : H ≤ G) (N : H.Subgraph)
    (hN : N.IsPerfectMatching) : (lift h N).IsPerfectMatching := hN

theorem dec {V : Type} [Fintype V] [DecidableEq V] : ∀ (d : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Colorable 2 → G.IsRegularOfDegree d →
    ∃ (k : ℕ) (M : Fin k → G.Subgraph), (∀ i, (M i).IsPerfectMatching) ∧
          ∀ u v, G.Adj u v → ∃! i, (M i).Adj u v := by
  intro d
  induction d with
  | zero =>
    intro G _ _ hG
    refine ⟨0, Fin.elim0, fun i => i.elim0, fun u v huv => ?_⟩
    exfalso
    have := hG u
    rw [← card_neighborFinset_eq_degree, card_eq_zero] at this
    have hv : v ∈ G.neighborFinset u := (mem_neighborFinset _ _ _).mpr huv
    rw [this] at hv; simp at hv
  | succ d ih =>
    intro G _ hc hG
    classical
    obtain ⟨M, hM⟩ := pm G (d + 1) (by omega) hG hc
    set G' : SimpleGraph V := G \ M.spanningCoe with hG'
    have hle : G' ≤ G := sdiff_le
    have hadj' : ∀ u v, G'.Adj u v ↔ G.Adj u v ∧ ¬ M.Adj u v := by
      intro u v; rw [hG', sdiff_adj, Subgraph.spanningCoe_adj]
    have hreg : G'.IsRegularOfDegree d := by
      intro v
      obtain ⟨w, hw, hwu⟩ := hM.1 (hM.2 v)
      have e : G'.neighborFinset v = (G.neighborFinset v).erase w := by
        ext x
        simp only [mem_neighborFinset, mem_erase, hadj']
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨fun hx => h2 (hx ▸ hw), h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, fun hx => h1 (hwu x hx)⟩
      rw [← card_neighborFinset_eq_degree, e, card_erase_of_mem, card_neighborFinset_eq_degree, hG v]
      · rfl
      · rw [mem_neighborFinset]; exact M.adj_sub hw
    obtain ⟨k, M', hM'1, hM'2⟩ := ih G' (Colorable.mono_left hle hc) hreg
    refine ⟨k + 1, Fin.cons M (fun i => lift hle (M' i)), ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hM
      · simpa using lift_pm hle _ (hM'1 j)
    · intro u v huv
      by_cases hm : M.Adj u v
      · refine ⟨0, by simpa using hm, fun i hi => ?_⟩
        revert hi
        refine Fin.cases (fun _ => rfl) (fun j hj => ?_) i
        simp only [Fin.cons_succ] at hj
        have := (M' j).adj_sub hj
        rw [hadj'] at this
        exact absurd hm this.2
      · obtain ⟨j, hj, hju⟩ := hM'2 u v ((hadj' u v).mpr ⟨huv, hm⟩)
        refine ⟨j.succ, by simpa [lift] using hj, fun i hi => ?_⟩
        revert hi
        refine Fin.cases (fun h0 => ?_) (fun j' hj' => ?_) i
        · simp only [Fin.cons_zero] at h0; exact absurd h0 hm
        · simp only [Fin.cons_succ] at hj'
          rw [hju j' hj']

theorem conv {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (M : Fin k → G.Subgraph) (hM : ∀ i, (M i).IsPerfectMatching)
    (hu : ∀ u v, G.Adj u v → ∃! i, (M i).Adj u v) : G.IsRegularOfDegree k := by
  intro v
  rw [← card_neighborFinset_eq_degree]
  have hp : ∀ i, ∃! w, (M i).Adj v w := fun i => (hM i).1 ((hM i).2 v)
  choose p hp1 hp2 using hp
  have : (univ : Finset (Fin k)).card = (G.neighborFinset v).card := by
    apply card_bij (fun i _ => p i)
    · intro i _; rw [mem_neighborFinset]; exact (M i).adj_sub (hp1 i)
    · intro i _ j _ hij
      have hi := hp1 i
      have hj := hp1 j
      rw [hij] at hi
      obtain ⟨l, _, hl⟩ := hu v (p j) ((M j).adj_sub hj)
      rw [hl i hi, hl j hj]
    · intro w hw
      rw [mem_neighborFinset] at hw
      obtain ⟨i, hi, _⟩ := hu v w hw
      exact ⟨i, mem_univ _, (hp2 i w hi).symm⟩
  rw [← this, card_univ, Fintype.card_fin]

end OMA.X_mo_428212

open OMA.X_mo_428212 in
theorem OMA.solution : type_of% @OMA.S_mo_428212.main := by
  intro V _ _ G _ hc
  constructor
  · rintro ⟨d, hd⟩
    exact dec d G hc hd
  · rintro ⟨k, M, hM, hu⟩
    exact ⟨k, conv G k M hM hu⟩
