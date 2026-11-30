import OMAStatements.S_arxiv_2105_09806
import Mathlib

namespace OMA.P210509806

variable {V : Type*} {G : SimpleGraph V}

/-- In a tree, at most one neighbour of `l` is not farther from `u` than `l`. -/
lemma unique_closer (hT : G.IsTree) (u l x y : V) (hx : G.Adj l x) (hy : G.Adj l y)
    (hxd : G.dist u x ≤ G.dist u l) (hyd : G.dist u y ≤ G.dist u l) : x = y := by
  classical
  have hconn := hT.connected
  -- a shortest walk to a not-farther neighbour avoids `l`
  have avoid : ∀ z, G.Adj l z → G.dist u z ≤ G.dist u l →
      ∃ p : G.Walk u z, p.IsPath ∧ l ∉ p.support := by
    intro z hz hzd
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u z
    refine ⟨p, SimpleGraph.Walk.isPath_of_length_eq_dist p hp, ?_⟩
    intro hl
    have hspec := SimpleGraph.Walk.take_spec p hl
    have hlen : (p.takeUntil l hl).length + (p.dropUntil l hl).length = p.length := by
      rw [← SimpleGraph.Walk.length_append, hspec]
    have hdrop : (p.dropUntil l hl).length ≠ 0 := by
      intro h0
      have := SimpleGraph.Walk.eq_of_length_eq_zero h0
      exact hz.ne this
    have hle : G.dist u l ≤ (p.takeUntil l hl).length := SimpleGraph.dist_le _
    have hpos : 0 < G.dist u l := by
      by_contra h0
      push_neg at h0
      have hul : u = l := by
        by_contra hne
        have := hconn.pos_dist_of_ne hne
        omega
      subst hul
      have hz0 : G.dist u z = 0 := by omega
      have : u = z := by
        by_contra hne
        have := hconn.pos_dist_of_ne hne
        omega
      exact hz.ne this
    omega
  obtain ⟨p, hp, hlp⟩ := avoid x hx hxd
  obtain ⟨q, hq, hlq⟩ := avoid y hy hyd
  have hP1 := hp.concat hlp hx.symm
  have hP2 := hq.concat hlq hy.symm
  have heq : p.concat hx.symm = q.concat hy.symm := by
    have := (hT.isAcyclic.subsingleton_path u l).elim ⟨_, hP1⟩ ⟨_, hP2⟩
    exact congrArg Subtype.val this
  have hrev := congrArg SimpleGraph.Walk.reverse heq
  rw [SimpleGraph.Walk.reverse_concat, SimpleGraph.Walk.reverse_concat] at hrev
  have h1 := congrArg (fun w => w.getVert 1) hrev
  simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero] at h1
  exact h1

end OMA.P210509806

open OMA.P210509806 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2105_09806.main := by
  intro V _ _ G _ j hj hT hcard
  have hconn := hT.connected
  set Lf := Finset.univ.filter (fun v : V => G.degree v = 1) with hLf
  let e : Lf ≃ Fin j := Lf.equivFinOfCardEq hcard
  refine ⟨fun i => (e.symm i : V), ?_⟩
  intro u v huv
  by_contra hne
  have hdist : ∀ i, G.dist (e.symm i : V) u = G.dist (e.symm i : V) v := fun i => congrFun huv i
  -- the set of `w` with `v` between `u` and `w`
  set S := Finset.univ.filter (fun w : V => G.dist u w = G.dist u v + G.dist v w) with hS
  have hvS : v ∈ S := by simp [hS, SimpleGraph.dist_self]
  obtain ⟨l, hlS, hlmax⟩ := S.exists_max_image (fun w => G.dist u w) ⟨v, hvS⟩
  have hl : G.dist u l = G.dist u v + G.dist v l := (Finset.mem_filter.mp hlS).2
  have huv0 : 0 < G.dist u v := hconn.pos_dist_of_ne hne
  have hul : u ≠ l := by
    rintro rfl
    simp [SimpleGraph.dist_self] at hl
    omega
  -- `l` is a leaf
  have hdeg : G.degree l = 1 := by
    have hpos : 0 < G.degree l := by
      rw [SimpleGraph.degree_pos_iff_exists_adj]
      obtain ⟨w⟩ := hconn.preconnected l u
      cases w with
      | nil => exact absurd rfl hul.symm
      | cons h _ => exact ⟨_, h⟩
    by_contra h1
    have h2 : 1 < G.degree l := by omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.one_lt_card] at h2
    obtain ⟨x, hx, y, hy, hxy⟩ := h2
    rw [SimpleGraph.mem_neighborFinset] at hx hy
    -- one of `x`, `y` is farther from `u`
    have hfar : ∃ z, G.Adj l z ∧ G.dist u l < G.dist u z := by
      by_contra hno
      push_neg at hno
      exact hxy (unique_closer hT u l x y hx hy (hno x hx) (hno y hy))
    obtain ⟨z, hz, hzd⟩ := hfar
    have hz1 : G.dist u z = G.dist u l + 1 := by
      rcases hz.diff_dist_adj (u := u) with h | h | h <;> omega
    have hvz : G.dist v z ≤ G.dist v l + 1 := by
      have := hconn.dist_triangle (u := v) (v := l) (w := z)
      have hlz : G.dist l z = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hz
      omega
    have huz : G.dist u z ≤ G.dist u v + G.dist v z := hconn.dist_triangle
    have hzS : z ∈ S := by
      rw [hS, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by omega⟩
    have := hlmax z hzS
    omega
  have hlL : l ∈ Lf := by simp [hLf, hdeg]
  have key := hdist (e ⟨l, hlL⟩)
  simp only [Equiv.symm_apply_apply] at key
  rw [SimpleGraph.dist_comm, hl, SimpleGraph.dist_comm (u := l)] at key
  omega
