import OMAStatements.S_mo_76825

open SimpleGraph

private lemma connected_addShortcut {V : Type*} (G : SimpleGraph V) (hG : G.Connected)
    (uv : V × V) : (OMA.S_mo_76825.addShortcut G uv).Connected :=
  { preconnected := fun x y => (hG x y).map (Hom.ofLE le_sup_left)
    nonempty := hG.nonempty }

private lemma dist_tri {V : Type*} {G : SimpleGraph V} (hG : G.Connected) (x y z : V) :
    G.dist x z ≤ G.dist x y + G.dist y z := by
  obtain ⟨p, hp⟩ := (hG x y).exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := (hG y z).exists_walk_length_eq_dist
  calc G.dist x z ≤ (p.append q).length := G.dist_le _
    _ = p.length + q.length := p.length_append q
    _ = G.dist x y + G.dist y z := by rw [hp, hq]

private lemma dist_mono_le {V : Type*} {G G' : SimpleGraph V} (hle : G ≤ G')
    (hG : G.Connected) (x y : V) : G'.dist x y ≤ G.dist x y := by
  obtain ⟨p, hp⟩ := (hG x y).exists_walk_length_eq_dist
  calc G'.dist x y ≤ (p.map (Hom.ofLE hle)).length := G'.dist_le _
    _ = p.length := p.length_map _
    _ = G.dist x y := hp

private lemma dist_addShortcut_le {V : Type*} (G : SimpleGraph V) (hG : G.Connected)
    (uv : V × V) (hne : uv.1 ≠ uv.2) (x y : V) :
    (OMA.S_mo_76825.addShortcut G uv).dist x y ≤
      OMA.S_mo_76825.shortcutDistance G.dist uv x y := by
  set G' := OMA.S_mo_76825.addShortcut G uv
  have hG' : G'.Connected := connected_addShortcut G hG uv
  have hle : G ≤ G' := le_sup_left
  have h1 : G'.dist x y ≤ G.dist x y := dist_mono_le hle hG x y
  have hadj12 : G'.Adj uv.1 uv.2 := Or.inr ⟨rfl, hne⟩
  have hadj21 : G'.Adj uv.2 uv.1 := hadj12.symm
  have hd12 : G'.dist uv.1 uv.2 ≤ 1 := by
    simpa using G'.dist_le (Walk.cons hadj12 Walk.nil)
  have hd21 : G'.dist uv.2 uv.1 ≤ 1 := by
    simpa using G'.dist_le (Walk.cons hadj21 Walk.nil)
  have h2 : G'.dist x y ≤ G.dist x uv.1 + 1 + G.dist uv.2 y := by
    have t1 := dist_tri hG' x uv.1 y
    have t2 := dist_tri hG' uv.1 uv.2 y
    have m1 := dist_mono_le hle hG x uv.1
    have m2 := dist_mono_le hle hG uv.2 y
    omega
  have h3 : G'.dist x y ≤ G.dist x uv.2 + 1 + G.dist uv.1 y := by
    have t1 := dist_tri hG' x uv.2 y
    have t2 := dist_tri hG' uv.2 uv.1 y
    have m1 := dist_mono_le hle hG x uv.2
    have m2 := dist_mono_le hle hG uv.1 y
    omega
  unfold OMA.S_mo_76825.shortcutDistance
  omega

private lemma shortcutDistance_le_walk_length {V : Type*} (G : SimpleGraph V) (hG : G.Connected)
    (uv : V × V) {x y : V} (p : (OMA.S_mo_76825.addShortcut G uv).Walk x y) :
    OMA.S_mo_76825.shortcutDistance G.dist uv x y ≤ p.length := by
  induction p with
  | nil =>
    unfold OMA.S_mo_76825.shortcutDistance
    simp
  | @cons a b c h q ih =>
    simp only [Walk.length_cons]
    unfold OMA.S_mo_76825.shortcutDistance at ih ⊢
    rcases h with hAdj | hE
    · have hab : G.dist a b ≤ 1 := by
        simpa using G.dist_le (Walk.cons hAdj Walk.nil)
      have t1 := dist_tri hG a b c
      have t2 := dist_tri hG a b uv.1
      have t3 := dist_tri hG a b uv.2
      omega
    · have hsym : s(a, b) = s(uv.1, uv.2) := Set.mem_singleton_iff.mp hE.1
      have h0 : G.dist uv.1 uv.1 = 0 := G.dist_self
      have h1 : G.dist uv.2 uv.2 = 0 := G.dist_self
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private lemma dist_addShortcut_eq {V : Type*} (G : SimpleGraph V) (hG : G.Connected)
    (uv : V × V) (hne : uv.1 ≠ uv.2) :
    (OMA.S_mo_76825.addShortcut G uv).dist = OMA.S_mo_76825.shortcutDistance G.dist uv := by
  funext x y
  apply le_antisymm
  · exact dist_addShortcut_le G hG uv hne x y
  · have hG' : (OMA.S_mo_76825.addShortcut G uv).Connected := connected_addShortcut G hG uv
    obtain ⟨p, hp⟩ := (hG' x y).exists_walk_length_eq_dist
    rw [← hp]
    exact shortcutDistance_le_walk_length G hG uv p

theorem OMA.solution : type_of% @OMA.S_mo_76825.main := by
  intro V G hG shortcuts hne
  induction shortcuts generalizing G with
  | nil => rfl
  | cons uv rest ih =>
    simp only [List.foldl_cons]
    have huv : uv.1 ≠ uv.2 := hne uv (by simp)
    have hrest : ∀ e ∈ rest, e.1 ≠ e.2 := fun e he => hne e (by simp [he])
    rw [← dist_addShortcut_eq G hG uv huv]
    exact ih (OMA.S_mo_76825.addShortcut G uv) (connected_addShortcut G hG uv) hrest
