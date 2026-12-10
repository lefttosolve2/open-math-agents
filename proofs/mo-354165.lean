import OMAStatements.S_mo_354165

open OMA.S_mo_354165

theorem OMA.solution : type_of% @OMA.S_mo_354165.main := by
  classical
  intro G h
  change Nonempty (G.Coloring (Fin 4))
  apply SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom
  intro H hH
  let m := Classical.choose hH.bddAbove
  have hm := Classical.choose_spec hH.bddAbove
  let f : H.verts → {v : ℕ | v < m + 1} :=
    fun v => ⟨v.val, Nat.lt_succ_of_le (hm v.property)⟩
  let C := Classical.choice (h (m + 1))
  exact SimpleGraph.Coloring.mk (fun v => C (f v)) (fun hv => C.valid (H.adj_sub hv))
