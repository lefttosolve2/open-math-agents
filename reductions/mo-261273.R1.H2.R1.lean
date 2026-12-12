import OMAReductions.R_mo_261273_R1

-- Credit: @para1lel

namespace OMA.R_mo_261273_R1_H2_R1

open SimpleGraph
open scoped BigOperators

/-!
Deleting the edges of a Hamiltonian cycle in a 4-regular graph leaves a
spanning 2-regular graph. If the remainder is connected, it has a cycle by
the degree sum and the tree edge count. That cycle already uses both edges
at every vertex it visits, so connectedness makes it spanning. It gives a
second Hamiltonian cycle disjoint from the original.

The two residuals distinguish bipartite and nonbipartite disconnected
remainders. A bipartite remainder has only even cycles.
-/

private theorem spanningCycle {V : Type} [Fintype V] [DecidableEq V] (D : SimpleGraph V)
    [DecidableRel D.Adj] (hconn : D.Connected) (hdegree : ∀ v, D.degree v = 2) (a : V) :
    ∃ c : D.Walk a a, c.IsHamiltonianCycle := by
  classical
  have hacyc : ¬ D.IsAcyclic := by
    intro h
    have treeEdges := (show D.IsTree from ⟨hconn,h⟩).card_edgeFinset
    have degreeSum := D.sum_degrees_eq_twice_card_edges
    simp only [hdegree, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] at degreeSum
    omega
  have hex : ∃ v : V, ∃ c : D.Walk v v, c.IsCycle := by
    by_contra h
    exact hacyc (fun {v} c hc => h ⟨v,c,hc⟩)
  obtain ⟨v,c,hc⟩ := hex
  let C : SimpleGraph V := c.toSubgraph.spanningCoe
  let _ : DecidableRel C.Adj := Classical.decRel _
  have hsub : C ≤ D := c.toSubgraph.spanningCoe_le
  have sameNeighbors (x : V) (hx : x ∈ c.support) : C.neighborFinset x = D.neighborFinset x := by
    have hcount : C.degree x = 2 := by
      rw [SimpleGraph.degree, ← Set.ncard_coe_finset, C.coe_neighborFinset]
      exact hc.ncard_neighborSet_toSubgraph_eq_two hx
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      exact (D.mem_neighborFinset x y).mpr (hsub ((C.mem_neighborFinset x y).mp hy))
    · rw [C.card_neighborFinset_eq_degree, D.card_neighborFinset_eq_degree, hcount, hdegree]
  have closed {x y : V} (hx : x ∈ c.support) (hxy : D.Adj x y) : y ∈ c.support := by
    have hn := (D.mem_neighborFinset x y).mpr hxy
    rw [← sameNeighbors x hx] at hn
    exact c.mem_support_of_adj_toSubgraph ((C.mem_neighborFinset x y).mp hn).symm
  have spans (x : V) : x ∈ c.support := by
    have hr := (reachable_iff_reflTransGen v x).mp (hconn v x)
    induction hr with
    | refl => exact c.start_mem_support
    | tail _ hab ih => exact closed ih hab
  have hham : c.IsHamiltonianCycle := by
    refine ⟨hc, hc.isPath_tail.isHamiltonian_iff.mpr ?_⟩
    intro x
    by_cases hx : x = v
    · subst x
      exact c.tail.end_mem_support
    · have hmem := spans x
      rw [← Walk.cons_support_tail hc.not_nil, List.mem_cons] at hmem
      exact hmem.resolve_left hx
  exact ⟨c.rotate a (spans a),hham.rotate (spans a)⟩

private theorem remainderDegree {V : Type} [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (hreg : ∀ w, Nat.card (F.neighborSet w) = 4)
    {a : V} (p : F.Walk a a) (hp : p.IsHamiltonianCycle)
    [DecidableRel (F \ p.toSubgraph.spanningCoe).Adj] :
    ∀ w, (F \ p.toSubgraph.spanningCoe).degree w = 2 := by
  classical
  let C := p.toSubgraph.spanningCoe
  let _ : DecidableRel C.Adj := Classical.decRel _
  intro w
  have hF : F.degree w = 4 := by
    rw [SimpleGraph.degree, ← Set.ncard_coe_finset, F.coe_neighborFinset, ← Nat.card_coe_set_eq]
    exact hreg w
  have hC : C.degree w = 2 := by
    rw [SimpleGraph.degree, ← Set.ncard_coe_finset, C.coe_neighborFinset]
    exact hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support w)
  have hsub : C.neighborFinset w ⊆ F.neighborFinset w := by
    intro b hb
    exact (F.mem_neighborFinset _ _).mpr (p.toSubgraph.spanningCoe_le ((C.mem_neighborFinset _ _).mp hb))
  change ((F \ C).neighborFinset w).card = 2
  rw [neighborFinset_sdiff, Finset.card_sdiff_of_subset hsub,
    F.card_neighborFinset_eq_degree, C.card_neighborFinset_eq_degree, hF, hC]

private theorem alternative {V : Type} [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    (hreg : ∀ w, Nat.card (F.neighborSet w) = 4)
    {a : V} (p : F.Walk a a) (hp : p.IsHamiltonianCycle)
    (hc : (F \ p.toSubgraph.spanningCoe).Connected) :
    ∃ q : F.Walk a a, q.IsHamiltonianCycle ∧ q ≠ p ∧ q ≠ p.reverse := by
  classical
  let D := F \ p.toSubgraph.spanningCoe
  have hle : D ≤ F := sdiff_le
  obtain ⟨c,hham⟩ := spanningCycle D hc (remainderDegree F hreg p hp) a
  let q := c.mapLe hle
  have hq : q.IsHamiltonianCycle := Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
    ⟨hham.isCycle.mapLe hle, (Walk.length_mapLe hle c).trans hham.length_eq⟩
  have hn : c.edges ≠ [] := Walk.edges_eq_nil.not.mpr hham.isCycle.not_nil
  let e := c.edges.head hn
  have he : e ∈ c.edges := List.head_mem hn
  have disjoint : ∀ z : Sym2 V, z ∈ c.edges → z ∉ p.edges := by
    apply Sym2.ind
    intro x y hd hp
    have hxy : D.Adj x y := c.toSubgraph.spanningCoe_le (c.adj_toSubgraph_iff_mem_edges.mpr hd)
    exact hxy.2 (p.adj_toSubgraph_iff_mem_edges.mpr hp)
  have hnot := disjoint e he
  have hmem : e ∈ q.edges := by rwa [Walk.edges_mapLe_eq_edges]
  refine ⟨q,hq,fun h => hnot (h ▸ hmem),?_⟩
  intro h
  apply hnot
  simpa only [Walk.edges_reverse, List.mem_reverse] using (h ▸ hmem : e ∈ p.reverse.edges)

/-- A second Hamiltonian cycle when the remainder is disconnected and bipartite. -/
def H1 : Prop :=
  ∀ (m : ℕ) (F : SimpleGraph (Fin m)) (a : Fin m) (p : F.Walk a a),
    F.Connected → (∀ w, Nat.card (F.neighborSet w) = 4) → p.IsHamiltonianCycle →
    ¬ (F \ p.toSubgraph.spanningCoe).Connected → (F \ p.toSubgraph.spanningCoe).IsBipartite →
    ∃ q : F.Walk a a, q.IsHamiltonianCycle ∧ q ≠ p ∧ q ≠ p.reverse

/-- A second Hamiltonian cycle when the remainder is disconnected and nonbipartite. -/
def H2 : Prop :=
  ∀ (m : ℕ) (F : SimpleGraph (Fin m)) (a : Fin m) (p : F.Walk a a),
    F.Connected → (∀ w, Nat.card (F.neighborSet w) = 4) → p.IsHamiltonianCycle →
    ¬ (F \ p.toSubgraph.spanningCoe).Connected → ¬ (F \ p.toSubgraph.spanningCoe).IsBipartite →
    ∃ q : F.Walk a a, q.IsHamiltonianCycle ∧ q ≠ p ∧ q ≠ p.reverse

theorem main : H1 → H2 → OMA.R_mo_261273_R1.H2 := by
  intro bipartite other
  rintro ⟨m,F,a,hconn,hreg,p,hp,unique⟩
  classical
  have alt : ∃ q : F.Walk a a, q.IsHamiltonianCycle ∧ q ≠ p ∧ q ≠ p.reverse := by
    by_cases hc : (F \ p.toSubgraph.spanningCoe).Connected
    · exact alternative F hreg p hp hc
    by_cases hb : (F \ p.toSubgraph.spanningCoe).IsBipartite
    · exact bipartite m F a p hconn hreg hp hc hb
    · exact other m F a p hconn hreg hp hc hb
  obtain ⟨q,hq,hne,hnr⟩ := alt
  exact (unique q hq).elim hne hnr

end OMA.R_mo_261273_R1_H2_R1
