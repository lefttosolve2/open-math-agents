import OMAStatements.S_mo_380698

namespace OMA.P_mo_380698

theorem solution : type_of% @OMA.S_mo_380698.main := by
  intro X _
  refine ⟨fun ⟨_, _⟩ => rfl, fun ⟨a, b⟩ => by simp [Prod.ext_iff, eq_comm], ?_⟩
  exact ⟨{
    toFun := fun x => ⟨(x, x), rfl⟩
    invFun := fun p => p.1.1
    left_inv := fun _ => rfl
    right_inv := fun ⟨⟨a, b⟩, h⟩ => by
      dsimp only at h
      subst h
      rfl
    continuous_toFun := (continuous_id.prodMk continuous_id).subtype_mk _
    continuous_invFun := continuous_fst.comp continuous_subtype_val
  }⟩

end OMA.P_mo_380698

theorem OMA.solution : type_of% @OMA.S_mo_380698.main :=
  OMA.P_mo_380698.solution
