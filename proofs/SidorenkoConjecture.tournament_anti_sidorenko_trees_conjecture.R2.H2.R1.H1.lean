import OMAReductions.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2_H2_R1
-- Credit: @billylubanski

open SimpleGraph

/-- A grandchild of a radius-two center has no neighbor except its parent. -/
private lemma outer_leaf {V : Type} {T : SimpleGraph V} (tree : T.IsTree)
    {c u w : V} (rad : ∀ v, T.dist c v ≤ 2)
    (cu : T.Adj c u) (uw : T.Adj u w) (wc : w ≠ c) :
    ∀ x, T.Adj w x ↔ x = u := by
  let p : T.Walk c w := .cons cu (.cons uw .nil)
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    simp [p, cu.ne, uw.ne, wc.symm]
  obtain ⟨q, hq, len⟩ := tree.connected.exists_path_of_dist c w
  have dw : T.dist c w = 2 := by
    rw [← len, (tree.existsUnique_path c w).unique hq hp]
    simp [p]
  intro x
  refine ⟨fun wx => ?_, fun e => e.symm ▸ uw.symm⟩
  have cx : T.Adj c x := dist_eq_one_iff_adj.mp (by
    have := tree.dist_eq_dist_add_one_of_adj c wx
    have := rad x
    omega)
  let s : T.Walk c w := .cons cx (.cons wx.symm .nil)
  have hs : s.IsPath := by
    rw [Walk.isPath_def]
    simp [s, cx.ne, wx.symm.ne, wc.symm]
  exact congrArg (fun a : T.Walk c w => a.getVert 1) ((tree.existsUnique_path c w).unique hs hp)

theorem OMA.solution :
    OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2_H2_R1.H1 := by
  intro V _ _ T _ tree _ noCherry _ excluded radius
  obtain ⟨c,rad⟩ := radius
  exfalso
  apply excluded
  refine ⟨c,rad,?_⟩
  intro u cu a b ac bc ua ub
  by_contra ne
  exact noCherry a b u ne (outer_leaf tree rad cu ua ac) (outer_leaf tree rad cu ub bc)
