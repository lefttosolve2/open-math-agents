import OMAStatements.S_mo_173506

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_173506.main := fun J K f _ g adj _ P hP =>
  (Presheaf.isSheaf_of_iso_iff (((f.op.lanAdjunction _).leftAdjointUniq (adj.op.whiskerLeft _)).app P)).2 (g.op_comp_isSheaf_of_isSheaf K J P hP)
