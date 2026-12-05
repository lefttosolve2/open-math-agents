import OMAStatements.S_mo_76825

namespace OMA.S_mo_76825
open SimpleGraph

theorem step {V : Type} (G : SimpleGraph V) (hG : G.Connected) (uv : V × V) (huv : uv.1 ≠ uv.2) :
    (addShortcut G uv).dist = shortcutDistance G.dist uv := by
  obtain ⟨u, v⟩ := uv
  simp only at huv
  have hle : G ≤ addShortcut G (u, v) := le_sup_left
  have hH : (addShortcut G (u, v)).Connected := hG.mono hle
  have hadj : (addShortcut G (u, v)).Adj u v := by
    simp [addShortcut, edge_adj, huv]
  have hd : ∀ a b, (addShortcut G (u, v)).dist a b ≤ G.dist a b :=
    fun a b => Reachable.dist_anti hle (hG.preconnected a b)
  have huvd : (addShortcut G (u, v)).dist u v ≤ 1 := by
    rw [dist_eq_one_iff_adj.mpr hadj]
  -- lower bound by walks
  have key : ∀ x y (p : (addShortcut G (u, v)).Walk x y),
      shortcutDistance G.dist (u, v) x y ≤ p.length := by
    intro x y p
    induction p with
    | nil =>
      simp [shortcutDistance, SimpleGraph.dist_self]
    | @cons a z b h q ih =>
      simp only [shortcutDistance, Walk.length_cons, min_le_iff] at ih ⊢
      rw [addShortcut, sup_adj, edge_adj] at h
      rcases h with h | ⟨h2, -⟩
      · have h1 : G.dist a z = 1 := dist_eq_one_iff_adj.mpr h
        have t1 : G.dist a b ≤ G.dist a z + G.dist z b := hG.dist_triangle
        have t2 : G.dist a u ≤ G.dist a z + G.dist z u := hG.dist_triangle
        have t3 : G.dist a v ≤ G.dist a z + G.dist z v := hG.dist_triangle
        omega
      · rcases h2 with ⟨ha, hz⟩ | ⟨ha, hz⟩
        · subst ha; subst hz
          have := G.dist_self (v := a)
          have := G.dist_self (v := z)
          omega
        · subst ha; subst hz
          have := G.dist_self (v := a)
          have := G.dist_self (v := z)
          omega
  funext x y
  apply le_antisymm
  · have t1 : (addShortcut G (u, v)).dist x y ≤ (addShortcut G (u, v)).dist x u
        + (addShortcut G (u, v)).dist u y := hH.dist_triangle
    have t2 : (addShortcut G (u, v)).dist u y ≤ (addShortcut G (u, v)).dist u v
        + (addShortcut G (u, v)).dist v y := hH.dist_triangle
    have t3 : (addShortcut G (u, v)).dist x y ≤ (addShortcut G (u, v)).dist x v
        + (addShortcut G (u, v)).dist v y := hH.dist_triangle
    have t4 : (addShortcut G (u, v)).dist v y ≤ (addShortcut G (u, v)).dist v u
        + (addShortcut G (u, v)).dist u y := hH.dist_triangle
    have hc : (addShortcut G (u, v)).dist v u = (addShortcut G (u, v)).dist u v := dist_comm
    have := hd x y; have := hd x u; have := hd x v; have := hd v y; have := hd u y
    simp only [shortcutDistance, le_min_iff]
    omega
  · obtain ⟨p, hp⟩ := hH.exists_walk_length_eq_dist x y
    rw [← hp]; exact key x y p

end OMA.S_mo_76825

theorem OMA.solution : type_of% @OMA.S_mo_76825.main := by
  intro V G hG shortcuts hs
  induction shortcuts generalizing G with
  | nil => rfl
  | cons uv l ih =>
    simp only [List.foldl_cons]
    rw [← OMA.S_mo_76825.step G hG uv (hs uv (by simp))]
    exact ih _ (hG.mono le_sup_left) (fun w hw => hs w (by simp [hw]))
