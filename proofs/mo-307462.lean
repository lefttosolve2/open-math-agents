import OMAStatements.S_mo_307462
open OMA.S_mo_307462
open CategoryTheory CategoryTheory.Limits
namespace OMAAux_S_mo_307462

theorem main_aux :
    ∃ (C : Type 1) (_ : Category.{0} C) (F G : C ⥤ Type),
      HasLimits C ∧ HasColimits C ∧
      PreservesLimits F ∧ PreservesColimits F ∧
      PreservesLimits G ∧ PreservesColimits G ∧
      Nonempty (End F ≃* End G) ∧ IsEmpty (F ≅ G)  := by
  have htriv : ∀ (b : Bool) (η : End ((evaluation (Discrete Bool) Type).obj ⟨b⟩)), η = 𝟙 _ := by
    intro b η
    apply NatTrans.ext
    funext X
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨U, hU⟩ : ∃ U : Discrete Bool ⥤ Type,
        U = Discrete.functor (fun c => if c = b then PUnit else X.obj ⟨c⟩) := ⟨_, rfl⟩
    have hUb : U.obj ⟨b⟩ = PUnit := by rw [hU]; exact if_pos rfl
    have hmap : ∃ (m : U ⟶ X) (u : U.obj ⟨b⟩), m.app ⟨b⟩ u = x := by
      subst hU
      refine ⟨Discrete.natTrans (fun c => TypeCat.ofHom (fun v => ?_)), ?_, ?_⟩
      · obtain ⟨c⟩ := c
        by_cases hc : c = b
        · subst hc; exact x
        · exact cast (if_neg hc) v
      · exact cast (if_pos rfl).symm PUnit.unit
      · simp
    obtain ⟨m, u, hm⟩ := hmap
    have hsub : Subsingleton (U.obj ⟨b⟩) := by rw [hUb]; infer_instance
    have h1 : η.app U u = u := @Subsingleton.elim (U.obj ⟨b⟩) hsub _ _
    have h2 := congrArg (fun f => f u) (η.naturality m)
    simp only [types_comp_apply, evaluation_obj_map] at h2
    rw [h1, hm] at h2
    simpa using h2
  refine ⟨Discrete Bool ⥤ Type, inferInstance, (evaluation _ _).obj ⟨false⟩, (evaluation _ _).obj ⟨true⟩,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · exact ⟨{ toEquiv := ⟨fun _ => 1, fun _ => 1, fun η => (htriv false η).symm, fun η => (htriv true η).symm⟩,
              map_mul' := fun _ _ => (one_mul _).symm }⟩
  · refine ⟨fun e => ?_⟩
    obtain ⟨U, hU⟩ : ∃ U : Discrete Bool ⥤ Type,
        U = Discrete.functor (fun c => cond c PUnit PEmpty) := ⟨_, rfl⟩
    have a : U.obj ⟨true⟩ = PUnit := by rw [hU]; rfl
    have b : U.obj ⟨false⟩ = PEmpty := by rw [hU]; rfl
    have u : U.obj ⟨true⟩ := cast a.symm PUnit.unit
    have v : U.obj ⟨false⟩ := (e.inv.app U) u
    exact PEmpty.elim (cast b v)
end OMAAux_S_mo_307462

theorem OMA.solution : type_of% @OMA.S_mo_307462.main := by exact @OMAAux_S_mo_307462.main_aux
