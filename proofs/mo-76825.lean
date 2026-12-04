import OMAStatements.S_mo_76825

namespace OMA.P_mo_76825

open OMA.S_mo_76825 SimpleGraph

theorem solution : type_of% @OMA.S_mo_76825.main := by
  have hstep : ∀ {V : Type} (G : SimpleGraph V), G.Connected → ∀ (uv : V × V), uv.1 ≠ uv.2 →
      (addShortcut G uv).Connected ∧
        (addShortcut G uv).dist = shortcutDistance G.dist uv := by
    intro V G hG ⟨u, v⟩ huv
    dsimp only at huv
    let G' := addShortcut G (u, v)
    have hle : G ≤ G' := le_sup_left
    have hG' : G'.Connected :=
      { preconnected := fun x y => ⟨(hG x y).some.mapLe hle⟩
        nonempty := hG.nonempty }
    refine ⟨hG', ?_⟩
    funext x y
    have hdist_le : ∀ a b : V, G'.dist a b ≤ G.dist a b := by
      intro a b
      obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist a b
      rw [← hp]
      simpa using G'.dist_le (p.mapLe hle)
    have huv_adj : G'.Adj u v := Or.inr ((edge_adj u v u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩)
    have hvu_adj : G'.Adj v u := huv_adj.symm
    have huv_dist : G'.dist u v ≤ 1 := by
      simpa using G'.dist_le (Walk.cons huv_adj Walk.nil)
    have hvu_dist : G'.dist v u ≤ 1 := by
      simpa using G'.dist_le (Walk.cons hvu_adj Walk.nil)
    have hle_rhs : G'.dist x y ≤ shortcutDistance G.dist (u, v) x y := by
      unfold shortcutDistance
      refine le_min (hdist_le x y) (le_min ?_ ?_)
      · calc G'.dist x y ≤ G'.dist x u + G'.dist u y := hG'.dist_triangle
          _ ≤ G'.dist x u + (G'.dist u v + G'.dist v y) :=
              Nat.add_le_add_left hG'.dist_triangle _
          _ ≤ G.dist x u + (1 + G.dist v y) :=
              Nat.add_le_add (hdist_le x u) (Nat.add_le_add huv_dist (hdist_le v y))
          _ = G.dist x u + 1 + G.dist v y := by omega
      · calc G'.dist x y ≤ G'.dist x v + G'.dist v y := hG'.dist_triangle
          _ ≤ G'.dist x v + (G'.dist v u + G'.dist u y) :=
              Nat.add_le_add_left hG'.dist_triangle _
          _ ≤ G.dist x v + (1 + G.dist u y) :=
              Nat.add_le_add (hdist_le x v) (Nat.add_le_add hvu_dist (hdist_le u y))
          _ = G.dist x v + 1 + G.dist u y := by omega
    have hwalk_lb : ∀ {a b : V} (p : G'.Walk a b),
        shortcutDistance G.dist (u, v) a b ≤ p.length := by
      intro a b p
      induction p with
      | nil =>
        unfold shortcutDistance
        exact le_trans (min_le_left _ _) (by simp)
      | @cons a c b hadj q ih =>
        rw [Walk.length_cons]
        unfold shortcutDistance at ih ⊢
        dsimp only at ih ⊢
        rcases hadj with hGadj | hedge
        · have h1 : G.dist a c ≤ 1 := by
            simpa using G.dist_le (Walk.cons hGadj Walk.nil)
          have htri : ∀ z : V, G.dist a z ≤ 1 + G.dist c z := fun z =>
            (hG.dist_triangle (u := a) (v := c) (w := z)).trans (Nat.add_le_add_right h1 _)
          have htri_b := htri b
          have htri_u := htri u
          have htri_v := htri v
          omega
        · rcases (edge_adj u v a c).mp hedge with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
          · have h0a : G.dist a a = 0 := SimpleGraph.dist_self
            have h0c : G.dist c c = 0 := SimpleGraph.dist_self
            omega
          · have h0a : G.dist a a = 0 := SimpleGraph.dist_self
            have h0c : G.dist c c = 0 := SimpleGraph.dist_self
            omega
    obtain ⟨p, hp⟩ := hG'.exists_walk_length_eq_dist x y
    exact le_antisymm hle_rhs (hp ▸ hwalk_lb p)
  intro V G hG shortcuts hne
  induction shortcuts generalizing G with
  | nil => rfl
  | cons uv rest ih =>
    simp only [List.foldl_cons]
    have huv : uv.1 ≠ uv.2 := hne uv (by simp)
    obtain ⟨hG', hdist'⟩ := hstep G hG uv huv
    rw [← hdist']
    exact ih (addShortcut G uv) hG' (fun w hw => hne w (by simp [hw]))

end OMA.P_mo_76825

theorem OMA.solution : type_of% @OMA.S_mo_76825.main :=
  OMA.P_mo_76825.solution
