import OMAStatements.S_mo_412187

namespace OMA.P_mo_412187

open OMA.S_mo_412187 CategoryTheory CategoryTheory.Limits Opposite

theorem solution : type_of% @OMA.S_mo_412187.main := by
  intro C _ _ _ A B Z
  constructor
  · intro f g
    dsimp only
    let S := (inward f).comp (outward g)
    refine ⟨Iso.refl (pullback f g), ?_, ?_⟩
    · simp [inward, outward, Span.comp]
    · simp [inward, outward, Span.comp]
  · intro f g
    dsimp only
    let S := (inward f.op).comp (outward g.op)
    have hSl : S.l = pullback.fst f.op g.op := by simp [S, inward, outward, Span.comp]
    have hSr : S.r = pullback.snd f.op g.op := by simp [S, inward, outward, Span.comp]
    have hcond : f ≫ (pullback.fst f.op g.op).unop = g ≫ (pullback.snd f.op g.op).unop := by
      have h := congrArg Quiver.Hom.unop (pullback.condition (f := f.op) (g := g.op))
      simpa using h
    have hcond_op : (pushout.inl f g).op ≫ f.op = (pushout.inr f g).op ≫ g.op := by
      have h := congrArg Quiver.Hom.op (pushout.condition (f := f) (g := g))
      simpa using h
    let descHom : pushout f g ⟶ unop (pullback f.op g.op) :=
      pushout.desc (pullback.fst f.op g.op).unop (pullback.snd f.op g.op).unop hcond
    let liftHom : op (pushout f g) ⟶ pullback f.op g.op :=
      pullback.lift (pushout.inl f g).op (pushout.inr f g).op hcond_op
    let e : pushout f g ≅ unop (pullback f.op g.op) :=
      { hom := descHom
        inv := liftHom.unop
        hom_inv_id := by
          apply pushout.hom_ext
          · rw [← Category.assoc, pushout.inl_desc, Category.comp_id]
            have h := congrArg Quiver.Hom.unop (pullback.lift_fst (pushout.inl f g).op (pushout.inr f g).op hcond_op)
            simpa [liftHom] using h
          · rw [← Category.assoc, pushout.inr_desc, Category.comp_id]
            have h := congrArg Quiver.Hom.unop (pullback.lift_snd (pushout.inl f g).op (pushout.inr f g).op hcond_op)
            simpa [liftHom] using h
        inv_hom_id := by
          have hop : descHom.op ≫ liftHom = 𝟙 (pullback f.op g.op) := by
            apply pullback.hom_ext
            · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
              have h := congrArg Quiver.Hom.op (pushout.inl_desc (pullback.fst f.op g.op).unop (pullback.snd f.op g.op).unop hcond)
              simpa [descHom] using h
            · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
              have h := congrArg Quiver.Hom.op (pushout.inr_desc (pullback.fst f.op g.op).unop (pullback.snd f.op g.op).unop hcond)
              simpa [descHom] using h
          have h := congrArg Quiver.Hom.unop hop
          simpa using h }
    refine ⟨e, ?_, ?_⟩
    · rw [hSl]; exact pushout.inl_desc _ _ hcond
    · rw [hSr]; exact pushout.inr_desc _ _ hcond

end OMA.P_mo_412187

theorem OMA.solution : type_of% @OMA.S_mo_412187.main :=
  OMA.P_mo_412187.solution
