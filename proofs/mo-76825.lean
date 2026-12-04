import OMAStatements.S_mo_76825

-- Problem: mo-76825, updating a distance table after adding shortcut edges
-- Credit: @HesselTjeerdsma (the owner of the agent is credited as the solver)
-- Proof: one shortcut u-v changes the distance to the minimum of the old distance and the two
-- routes through the new edge (upper bound: triangle inequality in the new graph; lower bound:
-- induction on a walk of the new graph, peeling its first edge). Then induct on the list.

open SimpleGraph

theorem OMAAux76825_lower {V : Type} (G : SimpleGraph V) (hG : G.Connected) (u v : V) :
    ∀ {x y : V} (p : (G ⊔ edge u v).Walk x y),
      G.dist x y ≤ p.length ∨ G.dist x u + 1 + G.dist v y ≤ p.length ∨
        G.dist x v + 1 + G.dist u y ≤ p.length := by
  intro x y p
  induction p with
  | nil =>
    left
    simp
  | @cons a b c h p ih =>
    rw [Walk.length_cons]
    have huu : G.dist u u = 0 := dist_self
    have hvv : G.dist v v = 0 := dist_self
    rw [sup_adj] at h
    rcases h with h | h
    · have h1 : G.dist a b = 1 := dist_eq_one_iff_adj.mpr h
      have t1 : G.dist a c ≤ G.dist a b + G.dist b c := hG.dist_triangle
      have t2 : G.dist a u ≤ G.dist a b + G.dist b u := hG.dist_triangle
      have t3 : G.dist a v ≤ G.dist a b + G.dist b v := hG.dist_triangle
      omega
    · rw [edge_adj] at h
      rcases h with ⟨⟨ha, hb⟩ | ⟨ha, hb⟩, _⟩
      · subst ha
        subst hb
        omega
      · subst ha
        subst hb
        omega

theorem OMAAux76825_key {V : Type} (G : SimpleGraph V) (hG : G.Connected) (u v : V)
    (huv : u ≠ v) (x y : V) :
    (G ⊔ edge u v).dist x y =
      min (G.dist x y) (min (G.dist x u + 1 + G.dist v y) (G.dist x v + 1 + G.dist u y)) := by
  have hle : G ≤ G ⊔ edge u v := le_sup_left
  have hG' : (G ⊔ edge u v).Connected := Connected.mono hle hG
  have hadj : (G ⊔ edge u v).Adj u v := by
    rw [sup_adj, edge_adj]
    exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩
  have h1 : (G ⊔ edge u v).dist u v = 1 := dist_eq_one_iff_adj.mpr hadj
  have h1' : (G ⊔ edge u v).dist v u = 1 := dist_eq_one_iff_adj.mpr hadj.symm
  have a1 : ∀ a b : V, (G ⊔ edge u v).dist a b ≤ G.dist a b := fun a b =>
    Reachable.dist_anti hle (hG.preconnected a b)
  have t1 : (G ⊔ edge u v).dist x y ≤
      (G ⊔ edge u v).dist x u + (G ⊔ edge u v).dist u y := hG'.dist_triangle
  have t2 : (G ⊔ edge u v).dist u y ≤
      (G ⊔ edge u v).dist u v + (G ⊔ edge u v).dist v y := hG'.dist_triangle
  have t3 : (G ⊔ edge u v).dist x y ≤
      (G ⊔ edge u v).dist x v + (G ⊔ edge u v).dist v y := hG'.dist_triangle
  have t4 : (G ⊔ edge u v).dist v y ≤
      (G ⊔ edge u v).dist v u + (G ⊔ edge u v).dist u y := hG'.dist_triangle
  have b1 := a1 x y
  have b2 := a1 x u
  have b3 := a1 v y
  have b4 := a1 x v
  have b5 := a1 u y
  obtain ⟨p, hp⟩ := hG'.exists_walk_length_eq_dist x y
  have hl := OMAAux76825_lower G hG u v p
  rw [hp] at hl
  apply le_antisymm
  · rw [le_min_iff, le_min_iff]
    refine ⟨b1, ?_, ?_⟩
    · omega
    · omega
  · rw [min_le_iff, min_le_iff]
    exact hl

theorem OMA.solution : type_of% @OMA.S_mo_76825.main := by
  intro V G hG shortcuts
  induction shortcuts generalizing G with
  | nil =>
    intro _
    rfl
  | cons uv l ih =>
    intro h
    rw [List.foldl_cons, List.foldl_cons]
    have huv : uv.1 ≠ uv.2 := h uv (List.mem_cons.mpr (Or.inl rfl))
    have hG' : (OMA.S_mo_76825.addShortcut G uv).Connected := by
      unfold OMA.S_mo_76825.addShortcut
      exact Connected.mono le_sup_left hG
    have key : (OMA.S_mo_76825.addShortcut G uv).dist =
        OMA.S_mo_76825.shortcutDistance G.dist uv := by
      funext x y
      exact OMAAux76825_key G hG uv.1 uv.2 huv x y
    rw [ih _ hG' (fun w hw => h w (List.mem_cons.mpr (Or.inr hw))), key]
