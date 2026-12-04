import OMAStatements.S_mo_428212
import Mathlib.Combinatorics.SimpleGraph.Hall

open SimpleGraph

namespace OMA.Mo428212

theorem regular_hall {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hd : 0 < d) (hreg : G.IsRegularOfDegree d) (s : Set V) :
    s.ncard ≤ (⋃ x ∈ s, G.neighborSet x).ncard := by
  classical
  let t : Set V := ⋃ x ∈ s, G.neighborSet x
  change s.ncard ≤ t.ncard
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  apply le_of_mul_le_mul_right _ hd
  change s.toFinset.card • d ≤ t.toFinset.card • d
  apply Finset.card_nsmul_le_card_nsmul G.Adj
  · intro u hu
    have h : t.toFinset.bipartiteAbove G.Adj u = G.neighborFinset u := by
      ext v
      rw [Finset.mem_bipartiteAbove, G.mem_neighborFinset]
      exact ⟨And.right, fun huv => ⟨Set.mem_toFinset.mpr
        (Set.mem_iUnion₂.mpr ⟨u, Set.mem_toFinset.mp hu, huv⟩), huv⟩⟩
    rw [h, G.card_neighborFinset_eq_degree, hreg.degree_eq]
    exact le_rfl
  · intro v _
    rw [← hreg.degree_eq v, ← G.card_neighborFinset_eq_degree]
    apply Finset.card_le_card
    intro u hu
    rw [Finset.mem_bipartiteBelow] at hu
    exact (G.mem_neighborFinset v u).mpr hu.2.symm

theorem regular_decomposition {V : Type} [Fintype V] [DecidableEq V] (d : ℕ) :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj], G.Colorable 2 → G.IsRegularOfDegree d →
      ∃ M : Fin d → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
        ∀ u v, G.Adj u v → ∃! i, (M i).Adj u v := by
  induction d with
  | zero =>
    intro G _ _ hreg
    refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
    intro u v huv
    have h := huv.degree_pos_left
    rw [hreg.degree_eq u] at h
    exact (Nat.lt_irrefl _ h).elim
  | succ d ih =>
    intro G _ hcol hreg
    classical
    obtain ⟨p, q, hpq⟩ := IsBipartite.exists_isBipartiteWith hcol
    obtain ⟨M, hM⟩ := exists_isPerfectMatching_of_forall_ncard_le hpq
      (regular_hall (Nat.succ_pos d) hreg)
    let H := G \ M.spanningCoe
    let : DecidableRel M.spanningCoe.Adj := Classical.decRel _
    let : DecidableRel H.Adj := Classical.decRel _
    have hHG : H ≤ G := sdiff_le
    have hH : H.IsRegularOfDegree d := by
      intro v
      have hsub : M.spanningCoe.neighborFinset v ⊆ G.neighborFinset v := by
        intro w hw
        exact (G.mem_neighborFinset v w).mpr
          (M.spanningCoe_le ((M.spanningCoe.mem_neighborFinset v w).mp hw))
      have hone : M.spanningCoe.degree v = 1 :=
        degree_eq_one_iff_existsUnique_adj.mpr (Subgraph.isPerfectMatching_iff.mp hM v)
      rw [← H.card_neighborFinset_eq_degree]
      change ((G \ M.spanningCoe).neighborFinset v).card = d
      rw [neighborFinset_sdiff, Finset.card_sdiff_of_subset hsub,
        G.card_neighborFinset_eq_degree, M.spanningCoe.card_neighborFinset_eq_degree,
        hreg.degree_eq, hone, Nat.succ_sub_one]
    obtain ⟨N, hN, hcover⟩ := ih H (hcol.mono_left hHG) hH
    let hLift (i : Fin d) : (N i).spanningCoe ≤ G := (N i).spanningCoe_le.trans hHG
    let liftMatching (i : Fin d) : G.Subgraph := G.toSubgraph (N i).spanningCoe (hLift i)
    let P : Fin (d + 1) → G.Subgraph := Fin.cons M liftMatching
    refine ⟨P, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa only [P, Fin.cons_zero] using hM
      | succ i =>
        simpa only [P, Fin.cons_succ] using
          (Subgraph.IsPerfectMatching.toSubgraph_iff (hLift i)).2 (hN i)
    · intro u v huv
      have hzero : (P 0).Adj u v ↔ M.Adj u v := by simp [P]
      have hsucc (i : Fin d) : (P i.succ).Adj u v ↔ (N i).Adj u v := by simp [P, liftMatching]
      by_cases hm : M.Adj u v
      · refine ⟨0, hzero.mpr hm, ?_⟩
        intro i hi
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          have hAdj : H.Adj u v := (N i).adj_sub ((hsucc i).mp hi)
          exact (hAdj.2 hm).elim
      · obtain ⟨i, hi, huniq⟩ := hcover u v ⟨huv, hm⟩
        refine ⟨i.succ, (hsucc i).mpr hi, ?_⟩
        intro j hj
        cases j using Fin.cases with
        | zero => exact (hm (hzero.mp hj)).elim
        | succ j => exact congrArg Fin.succ (huniq j ((hsucc j).mp hj))

theorem decomposition_regular {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (M : Fin k → G.Subgraph) (hm : ∀ i, (M i).IsPerfectMatching)
    (hcover : ∀ u v, G.Adj u v → ∃! i, (M i).Adj u v) : G.IsRegularOfDegree k := by
  classical
  intro u
  have hmatch (i : Fin k) := Subgraph.isPerfectMatching_iff.mp (hm i) u
  choose w hw hwu using hmatch
  let f (i : Fin k) : G.neighborSet u := ⟨w i, (M i).adj_sub (hw i)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      have he : w i = w j := congrArg Subtype.val hij
      obtain ⟨m, _, huniq⟩ := hcover u (w i) ((M i).adj_sub (hw i))
      exact (huniq i (hw i)).trans (huniq j (he.symm ▸ hw j)).symm
    · intro v
      obtain ⟨i, hi, _⟩ := hcover u v v.property
      exact ⟨i, Subtype.ext (hwu i v hi).symm⟩
  rw [← G.card_neighborSet_eq_degree, ← Fintype.card_congr (Equiv.ofBijective f hf),
    Fintype.card_fin]

end OMA.Mo428212

theorem OMA.solution : type_of% @OMA.S_mo_428212.main := by
  intro V _ _ G _ hcol
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d, OMA.Mo428212.regular_decomposition d G hcol hd⟩
  · rintro ⟨k, M, hm, hcover⟩
    exact ⟨k, OMA.Mo428212.decomposition_regular M hm hcover⟩
