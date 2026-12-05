import OMAStatements.S_mo_76825
import Mathlib

/-- One-step formula: distances after adding one edge to a connected graph. -/
theorem OMA.aux_step {V : Type} (G : SimpleGraph V) (hG : G.Connected) (u v : V) :
    ∀ x y, (G ⊔ SimpleGraph.edge u v).dist x y =
      min (G.dist x y) (min (G.dist x u + 1 + G.dist v y) (G.dist x v + 1 + G.dist u y)) := by
  intro x y
  have hle : G ≤ G ⊔ SimpleGraph.edge u v := le_sup_left
  have hG' : (G ⊔ SimpleGraph.edge u v).Connected := hG.mono hle
  have hanti : ∀ a b, (G ⊔ SimpleGraph.edge u v).dist a b ≤ G.dist a b := fun a b =>
    SimpleGraph.Reachable.dist_anti hle (hG.preconnected a b)
  have huv : (G ⊔ SimpleGraph.edge u v).dist u v ≤ 1 := by
    by_cases h : u = v
    · subst h; simp
    · have hadj : (G ⊔ SimpleGraph.edge u v).Adj u v := by
        rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
        exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, h⟩
      exact (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le
  have hvu : (G ⊔ SimpleGraph.edge u v).dist v u ≤ 1 := by
    rw [SimpleGraph.dist_comm]; exact huv
  have key : ∀ (a b : V) (p : (G ⊔ SimpleGraph.edge u v).Walk a b),
      min (G.dist a b) (min (G.dist a u + 1 + G.dist v b) (G.dist a v + 1 + G.dist u b))
        ≤ p.length := by
    intro a b p
    induction p with
    | nil => simp
    | @cons a c b h p ih =>
      rw [SimpleGraph.Walk.length_cons]
      rcases (SimpleGraph.sup_adj _ _ _ _).mp h with h | h
      · have h1 : G.dist a c = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h
        have t1 := hG.dist_triangle (u := a) (v := c) (w := b)
        have t2 := hG.dist_triangle (u := a) (v := c) (w := u)
        have t3 := hG.dist_triangle (u := a) (v := c) (w := v)
        omega
      · rw [SimpleGraph.edge_adj] at h
        obtain ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩), -⟩ := h
        · subst h1 h2
          simp only [SimpleGraph.dist_self] at ih ⊢
          omega
        · subst h1 h2
          simp only [SimpleGraph.dist_self] at ih ⊢
          omega
  apply le_antisymm
  · refine le_min (hanti x y) (le_min ?_ ?_)
    · have h1 := hG'.dist_triangle (u := x) (v := u) (w := y)
      have h2 := hG'.dist_triangle (u := u) (v := v) (w := y)
      have h3 := hanti x u
      have h4 := hanti v y
      omega
    · have h1 := hG'.dist_triangle (u := x) (v := v) (w := y)
      have h2 := hG'.dist_triangle (u := v) (v := u) (w := y)
      have h3 := hanti x v
      have h4 := hanti u y
      omega
  · obtain ⟨p, hp⟩ := hG'.exists_walk_length_eq_dist x y
    rw [← hp]
    exact key x y p

theorem OMA.solution : type_of% @OMA.S_mo_76825.main := by
  intro V G hG shortcuts hne
  clear hne
  induction shortcuts generalizing G with
  | nil => rfl
  | cons uv l ih =>
    rw [List.foldl_cons, List.foldl_cons]
    have hstep : (OMA.S_mo_76825.addShortcut G uv).dist
        = OMA.S_mo_76825.shortcutDistance G.dist uv := by
      funext x y
      exact OMA.aux_step G hG uv.1 uv.2 x y
    rw [← hstep]
    have hconn : (OMA.S_mo_76825.addShortcut G uv).Connected := by
      show (G ⊔ SimpleGraph.edge uv.1 uv.2).Connected
      exact hG.mono le_sup_left
    exact ih _ hconn
