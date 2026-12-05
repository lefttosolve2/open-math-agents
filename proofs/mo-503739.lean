import OMAStatements.S_mo_503739

open OMA.S_mo_503739 in
theorem OMA.solution : type_of% @OMA.S_mo_503739.main := by
  intro L M _ _ _ _ _ _ G _ pb K
  let ι : K →ₗ[ℝ] L := K.toSubmodule.subtype
  refine ⟨fun n => { toFun := fun f => f.compLinearMap ι
                     map_add' := fun a b => AlternatingMap.add_compLinearMap a b ι
                     map_smul' := fun c a => by ext x; simp }, ?_, ?_, ?_⟩
  · intro n f
    obtain ⟨p, hp⟩ := ι.exists_leftInverse_of_injective (by
      rw [LinearMap.ker_eq_bot]; exact Subtype.val_injective)
    refine ⟨f.compLinearMap p, ?_⟩
    ext x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, AlternatingMap.compLinearMap_apply]
    congr 1
    funext i
    exact LinearMap.congr_fun hp (x i)
  · intro n f x; rfl
  · intro n f x
    cases n with
    | zero => rfl
    | succ n =>
      simp only [differential, actionSum, bracketSum, LinearMap.coe_mk, AddHom.coe_mk,
        AlternatingMap.compLinearMap_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · congr 2
        funext k
        refine Fin.cases ?_ (fun k => ?_) k <;> rfl
      · rfl
