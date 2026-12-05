import OMAStatements.S_mo_76825
open OMA.S_mo_76825
open SimpleGraph
namespace OMAAux_S_mo_76825

theorem main_aux :
  ∀ {V : Type} (G : SimpleGraph V), G.Connected → ∀ shortcuts : List (V × V),
    (∀ uv ∈ shortcuts, uv.1 ≠ uv.2) →
    (shortcuts.foldl addShortcut G).dist = shortcuts.foldl shortcutDistance G.dist  := by
  intro V
  have step : ∀ (H : SimpleGraph V), H.Connected → ∀ uv : V × V, uv.1 ≠ uv.2 →
      (addShortcut H uv).dist = shortcutDistance H.dist uv := by
    rintro H hH ⟨u, v⟩ huv
    have hle : H ≤ addShortcut H (u, v) := le_sup_left
    have hc : (addShortcut H (u, v)).Connected := hH.mono hle
    have hadj : (addShortcut H (u, v)).Adj u v := Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩)
    have hmono : ∀ a b, (addShortcut H (u, v)).dist a b ≤ H.dist a b := fun a b =>
      (hH.preconnected a b).dist_anti hle
    funext x y
    refine le_antisymm ?_ ?_
    · refine le_min (hmono x y) (le_min ?_ ?_)
      · have h1 : (addShortcut H (u, v)).dist x y ≤ (addShortcut H (u, v)).dist x u + (addShortcut H (u, v)).dist u y := hc.dist_triangle
        have h2 : (addShortcut H (u, v)).dist u y ≤ (addShortcut H (u, v)).dist u v + (addShortcut H (u, v)).dist v y := hc.dist_triangle
        have h3 : (addShortcut H (u, v)).dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
        have h4 := hmono x u
        have h5 := hmono v y
        show _ ≤ H.dist x u + 1 + H.dist v y
        omega
      · have h1 : (addShortcut H (u, v)).dist x y ≤ (addShortcut H (u, v)).dist x v + (addShortcut H (u, v)).dist v y := hc.dist_triangle
        have h2 : (addShortcut H (u, v)).dist v y ≤ (addShortcut H (u, v)).dist v u + (addShortcut H (u, v)).dist u y := hc.dist_triangle
        have h3 : (addShortcut H (u, v)).dist v u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
        have h4 := hmono x v
        have h5 := hmono u y
        show _ ≤ H.dist x v + 1 + H.dist u y
        omega
    · have walk : ∀ (a b : V) (p : (addShortcut H (u, v)).Walk a b),
          shortcutDistance H.dist (u, v) a b ≤ p.length := by
        intro a b p
        induction p with
        | nil =>
          exact le_trans (min_le_left _ _) (by rw [SimpleGraph.dist_self]; exact Nat.zero_le _)
        | @cons a z b h q ih =>
          rw [SimpleGraph.Walk.length_cons]
          refine le_trans ?_ (Nat.add_le_add_right ih 1)
          unfold shortcutDistance
          simp only []
          rcases h with h | h
          · have t : ∀ w, H.dist a w ≤ H.dist z w + 1 := by
              intro w
              have h1 : H.dist a w ≤ H.dist a z + H.dist z w := hH.dist_triangle
              have h2 : H.dist a z = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h
              omega
            have a1 := t b
            have a2 := t u
            have a3 := t v
            omega
          · obtain ⟨h', _⟩ := (SimpleGraph.edge_adj _ _ _ _).mp h
            rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have s1 : H.dist a a = 0 := SimpleGraph.dist_self
              have s2 : H.dist z z = 0 := SimpleGraph.dist_self
              omega
            · have s1 : H.dist a a = 0 := SimpleGraph.dist_self
              have s2 : H.dist z z = 0 := SimpleGraph.dist_self
              omega
      obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
      exact hp ▸ walk x y p
  intro G hG shortcuts hs
  induction shortcuts generalizing G with
  | nil => rfl
  | cons uv rest ih =>
    rw [List.foldl_cons, List.foldl_cons, ← step G hG uv (hs uv List.mem_cons_self)]
    exact ih (addShortcut G uv) (hG.mono le_sup_left) (fun w hw => hs w (List.mem_cons_of_mem _ hw))
end OMAAux_S_mo_76825

theorem OMA.solution : type_of% @OMA.S_mo_76825.main := by exact @OMAAux_S_mo_76825.main_aux
