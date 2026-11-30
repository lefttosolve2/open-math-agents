import OMAStatements.S_mo_229156

-- Problem: detecting negative cycles in undirected graphs with an MST (MathOverflow 229156).
-- Counterexample: G = K4 minus the edge 13, weights w(01) = w(23) = -2 and 1 on 12, 02, 03.
-- T = {01, 02, 23} is an MST (any 3 edges weigh at least 1+1+1-3-3 = -3 = w(T)).
-- The cycle 0-1-2-3-0 weighs -2 < 0, but both fundamental cycles (non-tree edges 12, 03)
-- weigh exactly 0, so the test does not fire.

namespace OMA.P229156

open OMA.S_mo_229156 SimpleGraph

def G : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ ¬ ((i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1))
  symm := ⟨fun i j h => ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

def T : SimpleGraph (Fin 4) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
    (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
  symm := ⟨fun i j h => by tauto⟩
  loopless := ⟨fun i => by revert i; decide⟩

instance : DecidableRel G.Adj := fun i j => by unfold G; infer_instance
instance : DecidableRel T.Adj := fun i j => by unfold T; infer_instance

def w (e : Sym2 (Fin 4)) : ℝ := if e = s(0, 1) ∨ e = s(2, 3) then -2 else 1

theorem T_conn : T.Connected := by
  have r : ∀ i, T.Reachable 0 i := by
    intro i
    fin_cases i
    · exact Reachable.refl _
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (show T.Adj 0 2 by decide)).trans (Adj.reachable (by decide))
  exact ⟨fun u v => (r u).symm.trans (r v)⟩

theorem T_edges : T.edgeSet = ↑({s(0, 1), s(0, 2), s(2, 3)} : Finset (Sym2 (Fin 4))) := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [mem_edgeSet, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    revert a b
    decide

theorem T_tree : T.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨T_conn, ?_⟩
  rw [T_edges, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  simp

theorem T_le : T ≤ G := by
  intro a b h
  revert a b
  decide

theorem weight_ge (E : Finset (Sym2 (Fin 4))) (hE : E.card = 3) : -3 ≤ ∑ e ∈ E, w e := by
  have h1 : ∑ e ∈ E, w e = E.card + ∑ e ∈ E, (w e - 1) := by
    rw [Finset.sum_sub_distrib]; simp
  rw [h1, hE]
  set f : Sym2 (Fin 4) → ℝ := fun e => w e - 1
  have hf : ∀ e, f e ≤ 0 := fun e => by simp only [f, w]; split_ifs <;> norm_num
  have hz : ∀ e ∉ ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4))), f e = 0 := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    simp only [f, w, if_neg he]; norm_num
  have h2 : ∑ e ∈ E, f e = ∑ e ∈ E ∩ {s(0, 1), s(2, 3)}, f e := by
    rw [← Finset.sum_filter_add_sum_filter_not E (· ∈ ({s(0, 1), s(2, 3)} : Finset _))]
    rw [Finset.sum_eq_zero (s := Finset.filter _ E) (fun e he => hz e (Finset.mem_filter.1 he).2)]
    rw [add_zero, Finset.filter_mem_eq_inter]
  have h3 : ∑ e ∈ ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4))), f e ≤
      ∑ e ∈ E ∩ {s(0, 1), s(2, 3)}, f e := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun e => -f e)
      (Finset.inter_subset_right (s₁ := E) (s₂ := ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4))))) (fun e _ _ => neg_nonneg.2 (hf e))
    simp only [Finset.sum_neg_distrib] at this
    linarith
  have h4 : ∑ e ∈ ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4))), f e = -6 := by
    rw [Finset.sum_pair (by decide)]
    simp only [f, w]
    norm_num
  push_cast
  linarith

theorem uniq {u v : Fin 4} (p q : T.Walk u v) (hp : p.IsPath) (hq : q.IsPath) : p = q :=
  congrArg Subtype.val ((T_tree.isAcyclic.subsingleton_path u v).elim ⟨p, hp⟩ ⟨q, hq⟩)

theorem no_fire : ∀ u v : Fin 4, G.Adj u v → ¬ T.Adj u v → ∀ p : T.Walk u v, p.IsPath →
    0 ≤ walkWeight w p + w s(u, v) := by
  intro u v
  fin_cases u <;> fin_cases v <;> intro hG hT p hp
  all_goals first
    | exact absurd hG (by decide)
    | exact absurd hT (by decide)
    | skip
  · rw [uniq p (Walk.cons (show T.Adj 0 2 by decide) (Walk.cons (show T.Adj 2 3 by decide) Walk.nil))
      hp (by rw [Walk.isPath_def]; decide)]
    simp [walkWeight, w]
    norm_num
  · rw [uniq p (Walk.cons (show T.Adj 1 0 by decide) (Walk.cons (show T.Adj 0 2 by decide) Walk.nil))
      hp (by rw [Walk.isPath_def]; decide)]
    simp [walkWeight, w]
    norm_num
  · rw [uniq p (Walk.cons (show T.Adj 2 0 by decide) (Walk.cons (show T.Adj 0 1 by decide) Walk.nil))
      hp (by rw [Walk.isPath_def]; decide)]
    simp [walkWeight, w]
    norm_num
  · rw [uniq p (Walk.cons (show T.Adj 3 2 by decide) (Walk.cons (show T.Adj 2 0 by decide) Walk.nil))
      hp (by rw [Walk.isPath_def]; decide)]
    simp [walkWeight, w]
    norm_num

theorem neg_cycle : HasNegativeCycle G w := by
  refine ⟨0, Walk.cons (show G.Adj 0 1 by decide) (Walk.cons (show G.Adj 1 2 by decide)
    (Walk.cons (show G.Adj 2 3 by decide) (Walk.cons (show G.Adj 3 0 by decide) Walk.nil))),
    ?_, ?_⟩
  · rw [Walk.isCycle_def]
    refine ⟨by rw [Walk.isTrail_def]; decide, by simp, by decide⟩
  simp [walkWeight, w]
  norm_num

theorem T_weight : treeWeight w T = -3 := by
  unfold treeWeight
  suffices h : ∑ e ∈ T.edgeFinset, w e = -3 by convert h
  have : T.edgeFinset = {s(0, 1), s(0, 2), s(2, 3)} := by
    ext e
    rw [mem_edgeFinset, T_edges, Finset.mem_coe]
  rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [w]
  norm_num

theorem mst : IsMST G w T := by
  refine ⟨T_le, T_tree, fun T' _ hT' => ?_⟩
  rw [T_weight]
  unfold treeWeight
  classical
  have hc := hT'.card_edgeFinset
  simp only [Fintype.card_fin] at hc
  apply weight_ge
  convert (show T'.edgeFinset.card = 3 by omega)

end OMA.P229156

open OMA.P229156 OMA.S_mo_229156 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_229156.main) := by
  intro h
  obtain ⟨u, v, hG, hT, p, hp, hw⟩ :=
    (h 4 G w (T_conn.mono T_le) T mst).1 neg_cycle
  have := no_fire u v hG hT p hp
  linarith
