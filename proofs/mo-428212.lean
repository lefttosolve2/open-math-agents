import OMAStatements.S_mo_428212
import Mathlib.Combinatorics.SimpleGraph.Hall

namespace OMA.Aux
open SimpleGraph Finset

theorem hall_regular {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (hd : 0 < d) (hG : G.IsRegularOfDegree d) (s : Set V) :
    s.ncard ≤ (⋃ x ∈ s, G.neighborSet x).ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card' s, Set.ncard_eq_toFinset_card' (⋃ x ∈ s, G.neighborSet x)]
  have key := Finset.card_mul_le_card_mul (s := s.toFinset)
    (t := (⋃ x ∈ s, G.neighborSet x).toFinset) (r := G.Adj) (m := d) (n := d) ?_ ?_
  · exact Nat.le_of_mul_le_mul_right key hd
  · intro a ha
    have : (⋃ x ∈ s, G.neighborSet x).toFinset.bipartiteAbove G.Adj a = G.neighborFinset a := by
      ext b
      simp only [Finset.mem_bipartiteAbove, Set.mem_toFinset, Set.mem_iUnion, mem_neighborFinset,
        mem_neighborSet]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨⟨a, by simpa using ha, h⟩, h⟩
    rw [this, card_neighborFinset_eq_degree, hG a]
  · intro b _
    calc (s.toFinset.bipartiteBelow G.Adj b).card ≤ (G.neighborFinset b).card := by
          apply Finset.card_le_card
          intro a ha
          rw [Finset.mem_bipartiteBelow] at ha
          rw [mem_neighborFinset]
          exact ha.2.symm
      _ = d := by rw [card_neighborFinset_eq_degree, hG b]

def liftSub {V : Type} {G H : SimpleGraph V} (h : H ≤ G) (M : H.Subgraph) : G.Subgraph where
  verts := M.verts
  Adj := M.Adj
  adj_sub := fun hh => h (M.adj_sub hh)
  edge_vert := M.edge_vert
  symm := M.symm

theorem liftSub_perfect {V : Type} {G H : SimpleGraph V} (h : H ≤ G) (M : H.Subgraph)
    (hM : M.IsPerfectMatching) : (liftSub h M).IsPerfectMatching :=
  Subgraph.isPerfectMatching_iff.2 (Subgraph.isPerfectMatching_iff.1 hM)

theorem decomp : ∀ (d : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.Colorable 2 → G.IsRegularOfDegree d →
    ∃ M : Fin d → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ u v, G.Adj u v → ∃! i, (M i).Adj u v := by
  intro d
  induction d with
  | zero =>
    intro V _ _ G _ _ hG
    refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
    intro u v huv
    exfalso
    have h1 : 0 < (G.neighborFinset u).card :=
      Finset.card_pos.mpr ⟨v, (mem_neighborFinset _ _ _).2 huv⟩
    rw [card_neighborFinset_eq_degree, hG u] at h1
    exact lt_irrefl 0 h1
  | succ d ih =>
    intro V _ _ G _ hc hG
    obtain ⟨p₁, p₂, hp⟩ := SimpleGraph.IsBipartite.exists_isBipartiteWith hc
    obtain ⟨M, hM⟩ := exists_isPerfectMatching_of_forall_ncard_le hp
      (hall_regular G (d+1) (Nat.succ_pos d) hG)
    classical
    let G' : SimpleGraph V := G \ M.spanningCoe
    have hle : G' ≤ G := sdiff_le
    have hadj : ∀ u v, G'.Adj u v ↔ G.Adj u v ∧ ¬ M.Adj u v := by
      intro u v; simp [G']
    have hreg : G'.IsRegularOfDegree d := by
      intro v
      obtain ⟨w, hw, -⟩ := Subgraph.isPerfectMatching_iff.1 hM v
      have : G'.neighborFinset v = (G.neighborFinset v).erase w := by
        ext x
        rw [mem_neighborFinset, Finset.mem_erase, mem_neighborFinset, hadj]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun hx => h2 (hx ▸ hw), h1⟩
        · rintro ⟨h1, h2⟩
          refine ⟨h2, fun hx => h1 ?_⟩
          exact ((Subgraph.isPerfectMatching_iff.1 hM v).unique hx hw)
      rw [← card_neighborFinset_eq_degree, this, Finset.card_erase_of_mem
        ((mem_neighborFinset _ _ _).2 (M.adj_sub hw)), card_neighborFinset_eq_degree, hG v]
      rfl
    obtain ⟨M', hM', hu'⟩ := ih V G' (hc.mono_left hle) hreg
    refine ⟨fun i => Fin.cases M (fun j => liftSub hle (M' j)) i, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hM
      | succ j => simpa using liftSub_perfect hle (M' j) (hM' j)
    · intro u v huv
      by_cases hm : M.Adj u v
      · refine ⟨0, by simpa using hm, ?_⟩
        intro j hj
        cases j using Fin.cases with
        | zero => rfl
        | succ j =>
          simp only [Fin.cases_succ] at hj
          exact absurd hm ((hadj u v).1 ((M' j).adj_sub hj)).2
      · obtain ⟨i, hi, huniq⟩ := hu' u v ((hadj u v).2 ⟨huv, hm⟩)
        refine ⟨i.succ, by simpa [liftSub] using hi, ?_⟩
        intro j hj
        cases j using Fin.cases with
        | zero => simp at hj; exact absurd hj hm
        | succ j =>
          simp only [Fin.cases_succ] at hj
          rw [huniq j hj]

theorem regular_of_decomp {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (M : Fin k → G.Subgraph) (hM : ∀ i, (M i).IsPerfectMatching)
    (hu : ∀ u v, G.Adj u v → ∃! i, (M i).Adj u v) : G.IsRegularOfDegree k := by
  intro v
  let f : Fin k → V := fun i => (Subgraph.isPerfectMatching_iff.1 (hM i) v).exists.choose
  have hf : ∀ i, (M i).Adj v (f i) := fun i =>
    (Subgraph.isPerfectMatching_iff.1 (hM i) v).exists.choose_spec
  have hinj : Function.Injective f := by
    intro i j hij
    have h1 := hf i
    have h2 := hf j
    rw [hij] at h1
    exact (hu v (f j) ((M j).adj_sub h2)).unique h1 h2
  have himg : G.neighborFinset v = Finset.univ.image f := by
    ext w
    rw [mem_neighborFinset, Finset.mem_image]
    constructor
    · intro h
      obtain ⟨i, hi, -⟩ := hu v w h
      exact ⟨i, Finset.mem_univ _, (Subgraph.isPerfectMatching_iff.1 (hM i) v).unique (hf i) hi⟩
    · rintro ⟨i, -, rfl⟩
      exact (M i).adj_sub (hf i)
  rw [← card_neighborFinset_eq_degree, himg, Finset.card_image_of_injective _ hinj]
  simp

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_428212.main := by
  intro V _ _ G _ hc
  constructor
  · rintro ⟨d, hG⟩
    exact ⟨d, OMA.Aux.decomp d V G hc hG⟩
  · rintro ⟨k, M, hM, hu⟩
    exact ⟨k, OMA.Aux.regular_of_decomp G k M hM hu⟩
