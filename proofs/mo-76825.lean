import OMAStatements.S_mo_76825

open SimpleGraph OMA.S_mo_76825
namespace OMA.X_mo_76825

theorem singleShortcut {V : Type} (G : SimpleGraph V) (hg : G.Connected)
    (uv : V × V) (hne : uv.1 ≠ uv.2) :
    (addShortcut G uv).dist = shortcutDistance G.dist uv := by
  rcases uv with ⟨u,v⟩
  let H := addShortcut G (u,v)
  have hle : G ≤ H := le_sup_left
  have hh := hg.mono hle
  have edgeUV : H.Adj u v :=
    Or.inr ((edge_adj ..).2 ⟨Or.inl ⟨rfl,rfl⟩,hne⟩)
  have anti (a b) : H.dist a b ≤ G.dist a b := (hg a b).dist_anti hle
  funext x y
  let D := shortcutDistance G.dist (u,v) x
  change H.dist x y = D y
  apply le_antisymm
  · have h1 := hh.dist_triangle (u := x) (v := u) (w := y)
    have h2 := hh.dist_triangle (u := u) (v := v) (w := y)
    have h3 := hh.dist_triangle (u := x) (v := v) (w := y)
    have h4 := hh.dist_triangle (u := v) (v := u) (w := y)
    have hu := dist_eq_one_iff_adj.mpr edgeUV
    have hv := dist_eq_one_iff_adj.mpr edgeUV.symm
    dsimp [D,shortcutDistance]
    have := anti x u
    have := anti x v
    have := anti u y
    have := anti v y
    have := anti x y
    omega
  · have lip {a b} (h : H.Adj a b) : D b ≤ D a + 1 := by
      change G.Adj a b ∨ (edge u v).Adj a b at h
      rcases h with h | h
      · have hd (w : V) : G.dist w b ≤ G.dist w a+1 := by
          have he := hg.dist_triangle (u := w) (v := a) (w := b)
          rwa [dist_eq_one_iff_adj.mpr h] at he
        have := hd x
        have := hd u
        have := hd v
        dsimp [D,shortcutDistance]
        omega
      · rcases ((edge_adj ..).mp h).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
          dsimp [D,shortcutDistance] <;> simp only [dist_self, add_zero] <;> omega
    have walk {a b} (p : H.Walk a b) : D b ≤ D a + p.length := by
      induction p with
      | nil => simp
      | cons h p ih => have := lip h; simp only [Walk.length_cons]; omega
    obtain ⟨p,hp⟩ := hh.exists_walk_length_eq_dist x y
    have h := walk p
    have hx : D x = 0 := by simp [D,shortcutDistance]
    simpa [hp,hx] using h

end OMA.X_mo_76825
open OMA.X_mo_76825
theorem OMA.solution : type_of% @OMA.S_mo_76825.main := by
  intro V G hg l
  induction l generalizing G with
  | nil => simp
  | cons uv l ih =>
    intro hall
    have hc : (addShortcut G uv).Connected := hg.mono (show G ≤ G ⊔ _ from le_sup_left)
    change (l.foldl addShortcut (addShortcut G uv)).dist =
      l.foldl shortcutDistance (shortcutDistance G.dist uv)
    rw [ih _ hc (fun e he => hall e (List.mem_cons_of_mem _ he)), singleShortcut G hg uv (hall uv (by simp))]
