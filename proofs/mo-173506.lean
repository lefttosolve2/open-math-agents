import OMAStatements.S_mo_173506

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_173506.main := by
  intro C D _ _ J K f _ g adj _ P hP
  have hsh : Presheaf.IsSheaf K (g.op ⋙ P) :=
    g.op_comp_isSheaf K J ⟨P, hP⟩
  have hadj1 : f.op.lan ⊣ (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type _)).obj f.op :=
    Functor.lanAdjunction f.op (Type _)
  have hadj2 : (Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (Type _)).obj g.op ⊣
      (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type _)).obj f.op :=
    Adjunction.whiskerLeft (Type _) adj.op
  have hiso : g.op ⋙ P ≅ f.op.lan.obj P :=
    (hadj2.leftAdjointUniq hadj1).app P
  exact (Presheaf.isSheaf_of_iso_iff hiso).mp hsh
