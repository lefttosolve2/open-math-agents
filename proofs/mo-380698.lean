import OMAStatements.S_mo_380698

theorem OMA.solution : type_of% @OMA.S_mo_380698.main := by
  intro X _
  refine ⟨fun p => by cases p; rfl, fun ⟨x,y⟩ => ?_, ?_⟩
  · simp [Prod.ext_iff, eq_comm]
  · refine ⟨{ toFun := fun x => ⟨(x,x), rfl⟩
              invFun := fun p => p.val.1
              left_inv := fun _ => rfl
              right_inv := fun ⟨⟨x,y⟩,h⟩ => by apply Subtype.ext; simp at h; subst y; rfl
              continuous_toFun := (continuous_id.prodMk continuous_id).subtype_mk _
              continuous_invFun := continuous_fst.comp continuous_subtype_val }⟩
