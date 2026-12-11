import OMAStatements.S_mo_224312

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_224312.main := by
  intro C _ Ω _ hsup N repr repr_natural
  let n : OMA.S_mo_224312.InternalNucleus Ω Ω :=
    { op := fun p q => p ⊔ q
      naturality := fun p f q => hsup f p q
      inflation := fun _ _ => le_sup_right
      idempotence := fun p q => sup_left_idem p q
      meet := fun p q r => sup_inf_left p q r }
  refine ⟨(repr Ω).symm n, ?_⟩
  intro X Y p f q
  rw [repr_natural, Equiv.apply_symm_apply]
  rfl
