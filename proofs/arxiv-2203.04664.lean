import OMAStatements.S_arxiv_2203_04664
import Mathlib

namespace Ax220304664

open SimpleGraph

theorem first_step {V : Type} {G : SimpleGraph V} {a b : V} (w : G.Walk a b) (hw : w.IsPath)
    (hab : a ≠ b) : ∃ c, G.Adj a c ∧ (G.deleteEdges {s(c, a)}).Reachable c b := by
  cases w with
  | nil => exact absurd rfl hab
  | cons h q =>
    rw [Walk.cons_isPath_iff] at hw
    exact ⟨_, h, ⟨q.toDeleteEdge _ (fun he => hw.2 (q.snd_mem_support_of_mem_edges he))⟩⟩

theorem main' (V : Type) [Fintype V] (G : SimpleGraph V) (hG : G.IsTree)
    (p : V → EuclideanSpace ℝ (Fin 2)) :
    ((∀ s t, s ≠ t → ∃ u, G.Adj s u ∧ dist (p u) (p t) < dist (p s) (p t)) ↔
      (∀ u v t, G.Adj u v → (G.deleteEdges {s(u, v)}).Reachable u t →
        dist (p t) (p u) < dist (p t) (p v))) := by
  classical
  constructor
  · intro hgreedy u v t huv hreach
    have hbridge : ¬ (G.deleteEdges {s(u, v)}).Reachable u v :=
      isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic huv)
    have claim : ∀ x y, G.Adj x y → ¬ (G.deleteEdges {s(u, v)}).Reachable u x →
        (G.deleteEdges {s(u, v)}).Reachable u y → x = v ∧ y = u := by
      intro x y hxy hx hy
      by_cases he : s(x, y) = s(u, v)
      · rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exfalso
          apply hx
          rw [h1]
        · exact ⟨h1, h2⟩
      · exfalso
        apply hx
        have hadj : (G.deleteEdges {s(u, v)}).Adj y x := by
          rw [deleteEdges_adj]
          refine ⟨hxy.symm, ?_⟩
          intro hmem
          apply he
          rw [Set.mem_singleton_iff] at hmem
          rw [Sym2.eq_swap]
          exact hmem
        exact hy.trans hadj.reachable
    have htv : t ≠ v := by
      intro h
      apply hbridge
      have h2 := hreach
      rw [h] at h2
      exact h2
    obtain ⟨s₁, hs₁, hd₁⟩ := hgreedy v t (Ne.symm htv)
    by_cases hs₁u : s₁ = u
    · rw [hs₁u] at hd₁
      rw [dist_comm (p t) (p u), dist_comm (p t) (p v)]
      exact hd₁
    · exfalso
      have hns₁ : ¬ (G.deleteEdges {s(u, v)}).Reachable u s₁ := fun h =>
        hs₁u (claim v s₁ hs₁ hbridge h).2
      obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image
        (Finset.univ.filter (fun s => ¬ (G.deleteEdges {s(u, v)}).Reachable u s ∧
          dist (p s) (p t) < dist (p v) (p t)))
        (fun s => dist (p s) (p t))
        ⟨s₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hns₁, hd₁⟩⟩
      have hm' := (Finset.mem_filter.mp hm).2
      have hmt : m ≠ t := by
        intro h
        apply hm'.1
        rw [h]
        exact hreach
      obtain ⟨m', hadj, hd'⟩ := hgreedy m t hmt
      by_cases hA : (G.deleteEdges {s(u, v)}).Reachable u m'
      · have h3 := (claim m m' hadj hm'.1 hA).1
        have h4 := hm'.2
        rw [h3] at h4
        exact lt_irrefl _ h4
      · have hmem : m' ∈ Finset.univ.filter (fun s => ¬ (G.deleteEdges {s(u, v)}).Reachable u s ∧
            dist (p s) (p t) < dist (p v) (p t)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA, hd'.trans hm'.2⟩
        have h5 := hmin m' hmem
        have h6 : dist (p m) (p t) ≤ dist (p m') (p t) := h5
        linarith
  · intro hR s t hst
    obtain ⟨w, hw⟩ := (hG.connected.preconnected s t).exists_isPath
    obtain ⟨c, hc, hreach⟩ := first_step w hw hst
    refine ⟨c, hc, ?_⟩
    have h := hR c s t hc.symm hreach
    rw [dist_comm (p t) (p c), dist_comm (p t) (p s)] at h
    exact h

end Ax220304664

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_04664.main := fun V _ G hG p => Ax220304664.main' V G hG p
