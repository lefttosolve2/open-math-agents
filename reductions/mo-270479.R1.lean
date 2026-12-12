import OMAStatements.S_mo_270479

namespace OMA.R_mo_270479_R1

open SimpleGraph OMA.S_mo_270479

private theorem second_of_connected_factor {n : ℕ} {G F : SimpleGraph (Fin n)}
    {u : Fin n} (p : G.Walk u u) [DecidableRel F.Adj]
    (hF : F = G \ p.toSubgraph.spanningCoe) (hDegree : F.IsRegularOfDegree 2)
    (hConn : F.Connected) : ∃ C ∈ hamCycles G, C ≠ p.edges.toFinset := by
  classical
  have neighborCount (v : Fin n) : (F.neighborSet v).ncard = 2 := by
    rw [Set.ncard_eq_toFinset_card']
    exact hDegree v
  have hasNeighbors : (F.neighborSet u).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [neighborCount]; decide)
  have hCycles : F.IsCycles := fun {v} _ => neighborCount v
  obtain ⟨q, hq, hverts⟩ := hCycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := F.connectedComponentMk u) (by simp) hasNeighbors
  have every (v : Fin n) : v ∈ q.support := by
    rw [← q.mem_verts_toSubgraph, hverts, ConnectedComponent.mem_supp_iff]
    exact ConnectedComponent.eq.mpr (hConn v u)
  have hHam : q.IsHamiltonianCycle := by
    refine ⟨hq, hq.isPath_tail.isHamiltonian_iff.mpr ?_⟩
    intro v
    rw [q.support_tail_of_not_nil hq.not_nil]
    by_cases hv : v = u
    · subst v
      rcases q with (_ | ⟨_, q⟩)
      · exact (hq.ne_nil rfl).elim
      · exact q.end_mem_support
    · exact (List.mem_cons.mp (q.cons_support_tail hq.not_nil ▸ every v)).resolve_left hv
  have sub : F ≤ G := hF ▸ sdiff_le
  let qG := q.mapLe sub
  have qGham : qG.IsHamiltonianCycle := hHam.map Function.bijective_id
  refine ⟨qG.edges.toFinset, ⟨u, qG, qGham, rfl⟩, ?_⟩
  intro equal
  rcases q with (_ | ⟨a, q⟩)
  · exact hq.ne_nil rfl
  · rename_i v
    have oldEdge : s(u, v) ∈ p.edges := by
      apply List.mem_toFinset.mp
      rw [← equal]
      simp [qG]
    have newAdj : F.Adj u v := a
    rw [hF] at newAdj
    exact newAdj.2 (p.mem_edges_toSubgraph.mpr oldEdge)

/-- The cubic case of Thomason's result that a Hamiltonian graph of odd
degree at every vertex has a second Hamiltonian cycle. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.IsRegularOfDegree 3 →
    ¬ ∃! C, C ∈ hamCycles G

/-- The remaining case when the edges outside the given Hamiltonian cycle
form a disconnected spanning 2-regular graph containing no perfect matching. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.IsRegularOfDegree 4 →
    ∀ (u : Fin n) (p : G.Walk u u), p.IsHamiltonianCycle →
      ∀ (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
        F = G \ p.toSubgraph.spanningCoe → F.IsRegularOfDegree 2 → ¬ F.Connected →
        (¬ ∃ (M : SimpleGraph (Fin n)) (_ : DecidableRel M.Adj), M ≤ F ∧ M.IsRegularOfDegree 1) →
        ∃ C ∈ hamCycles G, C ≠ p.edges.toFinset

theorem main : H1 → H2 → type_of% @OMA.S_mo_270479.main := by
  classical
  intro cubic remaining n G dec hG ⟨C, ⟨u, p, hp, hpC⟩, unique⟩
  let P := p.toSubgraph.spanningCoe
  let F := G \ P
  have regularP : P.IsRegularOfDegree 2 := by
    intro v
    change ((P.neighborSet v).toFinset).card = 2
    rw [← Set.ncard_eq_toFinset_card']
    exact hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support v)
  have regularF : F.IsRegularOfDegree 2 := by
    intro v
    change ((G \ P).neighborFinset v).card = 2
    rw [neighborFinset_sdiff, Finset.card_sdiff_of_subset]
    · exact congrArg₂ (· - ·) (hG v) (regularP v)
    · intro w hw
      exact (G.mem_neighborFinset v w).mpr
        (p.toSubgraph.spanningCoe_le ((P.mem_neighborFinset v w).mp hw))
  have second : ∃ D ∈ hamCycles G, D ≠ p.edges.toFinset := by
    by_cases conn : F.Connected
    · exact second_of_connected_factor p rfl regularF conn
    · by_cases matching : ∃ (M : SimpleGraph (Fin n)) (_ : DecidableRel M.Adj),
          M ≤ F ∧ M.IsRegularOfDegree 1
      · obtain ⟨M, inst, hMF, hM⟩ := matching
        let B := P ⊔ M
        have disj : Disjoint P M := disjoint_iff_inf_le.mpr (by
          intro x y hadj
          exact (hMF hadj.2).2 hadj.1)
        have regularB : B.IsRegularOfDegree 3 := by
          intro v
          change ((P ⊔ M).neighborFinset v).card = 3
          rw [neighborFinset_sup_of_disjoint v disj, Finset.card_disjUnion,
            card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, regularP v, hM v]
        have pEdges : ∀ e ∈ p.edges, e ∈ B.edgeSet := by
          intro e he
          apply edgeSet_mono (le_sup_left : P ≤ B)
          rw [show P = p.toSubgraph.spanningCoe from rfl, Subgraph.edgeSet_spanningCoe]
          exact p.mem_edges_toSubgraph.mpr he
        let pB := p.transfer B pEdges
        have hpB : pB.IsHamiltonianCycle := by
          refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hp.isCycle.transfer _, ?_⟩
          rw [Walk.length_transfer, hp.length_eq]
        have old : p.edges.toFinset ∈ hamCycles B :=
          ⟨u, pB, hpB, by simp [pB]⟩
        have other : ∃ D ∈ hamCycles B, D ≠ p.edges.toFinset := by
          by_contra! h
          exact cubic n B regularB ⟨_, old, h⟩
        obtain ⟨D, ⟨w, q, hq, hqD⟩, different⟩ := other
        have hBG : B ≤ G := sup_le p.toSubgraph.spanningCoe_le (hMF.trans sdiff_le)
        exact ⟨D, ⟨w, q.mapLe hBG, hq.map Function.bijective_id, by simpa using hqD⟩, different⟩
      · exact remaining n G hG u p hp F rfl regularF conn matching
  obtain ⟨D, hD, different⟩ := second
  exact different ((unique D hD).trans hpC.symm)

end OMA.R_mo_270479_R1
