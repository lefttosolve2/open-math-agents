import OMAStatements.S_arxiv_2203_04664
import Mathlib


namespace OMA.X_arxiv_2203_04664
open SimpleGraph

theorem sol : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.IsTree → ∀ p : V → EuclideanSpace ℝ (Fin 2),
      ((∀ s t, s ≠ t → ∃ u, G.Adj s u ∧ dist (p u) (p t) < dist (p s) (p t)) ↔
      (∀ u v t, G.Adj u v → (G.deleteEdges {s(u, v)}).Reachable u t →
        dist (p t) (p u) < dist (p t) (p v))) := by
  intro V _ G hT p
  classical
  constructor
  · intro hg u v t huv hr
    set A : Set V := {x | (G.deleteEdges {s(u, v)}).Reachable u x} with hA
    have hv : v ∉ A := by
      have hb : G.IsBridge s(u, v) :=
        isAcyclic_iff_forall_edge_isBridge.1 hT.IsAcyclic (G.mem_edgeSet.2 huv)
      exact isBridge_iff.1 hb
    have key : ∀ n : ℕ, ∀ x, x ∉ A →
        (Finset.univ.filter (fun z => dist (p z) (p t) < dist (p x) (p t))).card < n →
        dist (p u) (p t) < dist (p x) (p t) := by
      intro n
      induction n with
      | zero => intro x _ h; omega
      | succ n ih =>
        intro x hx hc
        have hxt : x ≠ t := by
          rintro rfl; exact hx hr
        obtain ⟨y, hxy, hy⟩ := hg x t hxt
        by_cases hyA : y ∈ A
        · by_cases he : s(x, y) = s(u, v)
          · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd (Reachable.refl _) hx
            · exact hy
          · exfalso
            apply hx
            have hadj : (G.deleteEdges {s(u, v)}).Adj y x := by
              rw [deleteEdges_adj]
              refine ⟨hxy.symm, ?_⟩
              rw [Set.mem_singleton_iff, Sym2.eq_swap]
              exact he
            exact (show (G.deleteEdges {s(u, v)}).Reachable u y from hyA).trans hadj.reachable
        · have hlt : (Finset.univ.filter (fun z => dist (p z) (p t) < dist (p y) (p t))).card <
              (Finset.univ.filter (fun z => dist (p z) (p t) < dist (p x) (p t))).card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨y, by simp [hy], by simp⟩
            · intro z hz
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
              exact hz.trans hy
          exact (ih y hyA (by omega)).trans hy
    have := key _ v hv (lt_add_one _)
    rw [dist_comm (p t) (p u), dist_comm (p t) (p v)]
    exact this
  · intro hc s t hst
    obtain ⟨q, hq, -⟩ := (hT.isConnected.preconnected s t).exists_path_of_dist
    cases q with
    | nil => exact absurd rfl hst
    | @cons _ u _ h q' =>
      rw [Walk.cons_isPath_iff] at hq
      have hr : (G.deleteEdges {s(u, s)}).Reachable u t := by
        refine ⟨q'.toDeleteEdges {s(u, s)} ?_⟩
        intro e he hes
        rw [Set.mem_singleton_iff] at hes
        subst hes
        rw [Sym2.eq_swap] at he
        exact hq.2 (q'.fst_mem_support_of_mem_edges he)
      refine ⟨u, h, ?_⟩
      have := hc u s t h.symm hr
      rw [dist_comm (p u) (p t), dist_comm (p s) (p t)]
      exact this

end OMA.X_arxiv_2203_04664

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_04664.main := OMA.X_arxiv_2203_04664.sol
