import OMAStatements.S_arxiv_2203_04664
import Mathlib

open SimpleGraph

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_04664.main := by
  intro V _ G hT p
  constructor
  · intro hg u v t hadj hreach
    have : ∀ w, ∃ W : G.Walk w t, ∀ x ∈ W.support.tail, dist (p x) (p t) < dist (p w) (p t) := by
      intro w
      induction' h : (Finset.univ.filter (fun x => dist (p x) (p t) < dist (p w) (p t))).card using Nat.strong_induction_on with n ih generalizing w
      by_cases hwt : w = t
      · subst hwt
        exact ⟨.nil, by simp⟩
      · obtain ⟨y, hadj, hy⟩ := hg w t hwt
        obtain ⟨W, hW⟩ := ih _ (h ▸ Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx => by simp at hx ⊢; exact hx.trans hy).2 ⟨y, by simp [hy], by simp⟩)) y rfl
        refine ⟨.cons hadj W, fun x hx => ?_⟩
        simp only [Walk.support_cons, List.tail_cons, Walk.mem_support_iff] at hx
        exact hx.elim (· ▸ hy) fun h => (hW x h).trans hy
    obtain ⟨W, hW⟩ := this v
    have hbr := isAcyclic_iff_forall_isBridge.mp hT.isAcyclic (G.mem_edgeSet.mpr hadj)
    rw [isBridge_iff] at hbr
    have hmem : s(u, v) ∈ W.edges := by
      by_contra hne
      exact hbr (hreach.trans ⟨(W.toDeleteEdges {s(u, v)} fun e he => by rintro rfl; exact hne he).reverse⟩)
    rw [dist_comm (p t) (p u), dist_comm (p t) (p v)]
    exact hW u ((W.mem_support_iff.1 (W.fst_mem_support_of_mem_edges hmem)).resolve_left hadj.ne)
  · intro h s t hst
    obtain ⟨W, hW, -⟩ := hT.existsUnique_path s t
    cases W with
    | nil => exact absurd rfl hst
    | cons hadj Q =>
      rw [Walk.cons_isPath_iff] at hW
      refine ⟨_, hadj, ?_⟩
      rw [dist_comm (p _), dist_comm (p s)]
      exact h _ s t hadj.symm ⟨Q.toDeleteEdges {s(_, s)} fun e he => by rintro rfl; exact hW.2 (Q.snd_mem_support_of_mem_edges he)⟩
