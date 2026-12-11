import OMAStatements.S_mo_372573

open CategoryTheory
open OMA.S_mo_372573

namespace OMA.P_mo_372573

universe v u

private lemma inserterHom_ext {C D : Type u} [Category.{v} C] [Category.{v} D]
    {F G : C ⥤ D} {X Y : Inserter F G} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; simp_all

private lemma inserterConeHom_ext {C D K : Type u} [Category.{v} C] [Category.{v} D]
    [Category.{v} K] {F G : C ⥤ D} {X Y : InserterCone (K := K) F G}
    {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; simp_all

private lemma emConeHom_ext {C K : Type u} [Category.{v} C] [Category.{v} K]
    {T : Monad C} {X Y : EMCone (K := K) T}
    {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; simp_all

/-! ### 1. Strict equivalence over `C` between `E2 T` and `T.Algebra` -/

private def e2ToAlg {C : Type u} [Category.{v} C] (T : Monad C) : E2 T ⥤ T.Algebra where
  obj X :=
    { A := X.obj.obj.obj
      a := X.obj.obj.cell
      unit := X.obj.eq.symm
      assoc := X.eq }
  map f :=
    { f := f.hom
      h := f.comm.symm }
  map_id _ := rfl
  map_comp _ _ := rfl

private def algToE2 {C : Type u} [Category.{v} C] (T : Monad C) : T.Algebra ⥤ E2 T where
  obj X :=
    { obj :=
        { obj := ⟨X.A, X.a⟩
          eq := X.unit.symm }
      eq := X.assoc }
  map f :=
    { hom := f.f
      comm := f.h.symm }
  map_id _ := rfl
  map_comp _ _ := rfl

private def e2EquivAlgebra {C : Type u} [Category.{v} C] (T : Monad C) :
    E2 T ≌ T.Algebra where
  functor := e2ToAlg T
  inverse := algToE2 T
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro _ _ f
    exact inserterHom_ext (by
      change f.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.hom
      rw [Category.comp_id, Category.id_comp]))
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro _ _ f
    ext
    change f.f ≫ 𝟙 _ = 𝟙 _ ≫ f.f
    rw [Category.comp_id, Category.id_comp])
  functor_unitIso_comp _ := by
    ext
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    exact Category.comp_id _

private lemma e2_equiv_over_base {C : Type u} [Category.{v} C] (T : Monad C) :
    ∃ e : E2 T ≌ T.Algebra,
      e.functor ⋙ Monad.forget T = U2 T ∧ e.inverse ⋙ U2 T = Monad.forget T :=
  ⟨e2EquivAlgebra T, rfl, rfl⟩

/-! ### 2. 2-universal property of the inserter `Inserter F G` -/

private def inserterToCone {C D K : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} K]
    (F G : C ⥤ D) : (K ⥤ Inserter F G) ⥤ InserterCone (K := K) F G where
  obj H :=
    { functor := H ⋙ Inserter.forget F G
      cell := Functor.whiskerLeft H (Inserter.univCell F G) }
  map θ :=
    { hom := Functor.whiskerRight θ (Inserter.forget F G)
      comm := by
        ext k
        exact (θ.app k).comm }
  map_id _ := inserterConeHom_ext (by ext k; rfl)
  map_comp _ _ := inserterConeHom_ext (by ext k; rfl)

private def coneToInserter {C D K : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} K]
    (F G : C ⥤ D) : InserterCone (K := K) F G ⥤ (K ⥤ Inserter F G) where
  obj X :=
    { obj := fun k => ⟨X.functor.obj k, X.cell.app k⟩
      map := fun f => ⟨X.functor.map f, (X.cell.naturality f).symm⟩
      map_id := fun k => inserterHom_ext (X.functor.map_id k)
      map_comp := fun f g => inserterHom_ext (X.functor.map_comp f g) }
  map τ :=
    { app := fun k =>
        { hom := τ.hom.app k
          comm := congrArg (fun σ => σ.app k) τ.comm }
      naturality := fun _ _ f => inserterHom_ext (τ.hom.naturality f) }
  map_id _ := by ext k; exact inserterHom_ext rfl
  map_comp _ _ := by ext k; exact inserterHom_ext rfl

private def inserterEquivCone {C D K : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} K]
    (F G : C ⥤ D) : (K ⥤ Inserter F G) ≌ InserterCone (K := K) F G where
  functor := inserterToCone F G
  inverse := coneToInserter F G
  unitIso := NatIso.ofComponents
    (fun H => NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro _ _ f
      exact inserterHom_ext (by
        change (H.map f).hom ≫ 𝟙 _ = 𝟙 _ ≫ (H.map f).hom
        rw [Category.comp_id, Category.id_comp])))
    (by
      intro _ _ f
      ext k
      exact inserterHom_ext (by
        change (f.app k).hom ≫ 𝟙 _ = 𝟙 _ ≫ (f.app k).hom
        rw [Category.comp_id, Category.id_comp]))
  counitIso := NatIso.ofComponents
    (fun X =>
      { hom := ⟨NatTrans.id X.functor, by
          ext k
          change X.cell.app k ≫ G.map (𝟙 _) = F.map (𝟙 _) ≫ X.cell.app k
          rw [Functor.map_id, Functor.map_id]
          exact (Category.comp_id (X.cell.app k)).trans (Category.id_comp (X.cell.app k)).symm⟩
        inv := ⟨NatTrans.id X.functor, by
          ext k
          change X.cell.app k ≫ G.map (𝟙 _) = F.map (𝟙 _) ≫ X.cell.app k
          rw [Functor.map_id, Functor.map_id]
          exact (Category.comp_id (X.cell.app k)).trans (Category.id_comp (X.cell.app k)).symm⟩
        hom_inv_id := inserterConeHom_ext (by
          ext k
          change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
          exact Category.comp_id _)
        inv_hom_id := inserterConeHom_ext (by
          ext k
          change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
          exact Category.comp_id _) })
    (by
      intro _ _ f
      exact inserterConeHom_ext (by
        ext k
        change f.hom.app k ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.app k
        rw [Category.comp_id, Category.id_comp]))
  functor_unitIso_comp _ := inserterConeHom_ext (by
    ext k
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    exact Category.comp_id _)

/-! ### 3. 2-universal property of the equifier `Equifier α β` -/

private def equifierToCone {C D K : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} K]
    {F G : C ⥤ D} (α β : F ⟶ G) : (K ⥤ Equifier α β) ⥤ EquifierCone (K := K) α β where
  obj H :=
    { functor := H ⋙ Equifier.forget α β
      eq := by
        ext k
        exact (H.obj k).eq }
  map θ := Functor.whiskerRight θ (Equifier.forget α β)
  map_id _ := NatTrans.ext (funext fun _ => rfl)
  map_comp _ _ := NatTrans.ext (funext fun _ => rfl)

private def coneToEquifier {C D K : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} K]
    {F G : C ⥤ D} (α β : F ⟶ G) : EquifierCone (K := K) α β ⥤ (K ⥤ Equifier α β) where
  obj X :=
    { obj := fun k => ⟨X.functor.obj k, congrArg (fun σ => σ.app k) X.eq⟩
      map := fun f => X.functor.map f
      map_id := fun k => X.functor.map_id k
      map_comp := fun f g => X.functor.map_comp f g }
  map τ :=
    { app := fun k => τ.app k
      naturality := fun _ _ f => τ.naturality f }
  map_id _ := by ext k; rfl
  map_comp _ _ := by ext k; rfl

private def equifierEquivCone {C D K : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} K]
    {F G : C ⥤ D} (α β : F ⟶ G) : (K ⥤ Equifier α β) ≌ EquifierCone (K := K) α β where
  functor := equifierToCone α β
  inverse := coneToEquifier α β
  unitIso := NatIso.ofComponents
    (fun H => NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro _ _ f
      change H.map f ≫ 𝟙 _ = 𝟙 _ ≫ H.map f
      rw [Category.comp_id, Category.id_comp]))
    (by
      intro _ _ f
      ext k
      change f.app k ≫ 𝟙 _ = 𝟙 _ ≫ f.app k
      rw [Category.comp_id, Category.id_comp])
  counitIso := NatIso.ofComponents
    (fun X =>
      { hom := NatTrans.id X.functor
        inv := NatTrans.id X.functor
        hom_inv_id := NatTrans.ext (funext fun _ => Category.id_comp _)
        inv_hom_id := NatTrans.ext (funext fun _ => Category.id_comp _) })
    (by
      intro _ _ f
      exact NatTrans.ext (funext fun k => by
        change f.app k ≫ 𝟙 _ = 𝟙 _ ≫ f.app k
        rw [Category.comp_id, Category.id_comp]))
  functor_unitIso_comp _ := NatTrans.ext (funext fun _ => Category.comp_id _)

/-! ### 4. Equivalence of weighted 2-limit cones `EMCone T K` with `K ⥤ T.Algebra` and `K ⥤ E2 T` -/

private def algFunctorToEMCone {C K : Type u} [Category.{v} C] [Category.{v} K] (T : Monad C) :
    (K ⥤ T.Algebra) ⥤ EMCone (K := K) T where
  obj H :=
    { functor := H ⋙ Monad.forget T
      action :=
        { app := fun k => (H.obj k).a
          naturality := fun _ _ f => (H.map f).h }
      unit := by
        ext k
        exact (H.obj k).unit
      assoc := by
        ext k
        exact (H.obj k).assoc }
  map θ :=
    { hom := Functor.whiskerRight θ (Monad.forget T)
      comm := by
        ext k
        exact (θ.app k).h.symm }
  map_id _ := emConeHom_ext (by ext k; rfl)
  map_comp _ _ := emConeHom_ext (by ext k; rfl)

private def emConeToAlgFunctor {C K : Type u} [Category.{v} C] [Category.{v} K] (T : Monad C) :
    EMCone (K := K) T ⥤ (K ⥤ T.Algebra) where
  obj X :=
    { obj := fun k =>
        { A := X.functor.obj k
          a := X.action.app k
          unit := congrArg (fun σ => σ.app k) X.unit
          assoc := congrArg (fun σ => σ.app k) X.assoc }
      map := fun f =>
        { f := X.functor.map f
          h := X.action.naturality f }
      map_id := fun k => by
        ext
        exact X.functor.map_id k
      map_comp := fun f g => by
        ext
        exact X.functor.map_comp f g }
  map τ :=
    { app := fun k =>
        { f := τ.hom.app k
          h := (congrArg (fun σ => σ.app k) τ.comm).symm }
      naturality := fun _ _ f => by
        ext
        exact τ.hom.naturality f }
  map_id _ := by ext k; rfl
  map_comp _ _ := by ext k; rfl

private def algFunctorEquivEMCone {C K : Type u} [Category.{v} C] [Category.{v} K] (T : Monad C) :
    (K ⥤ T.Algebra) ≌ EMCone (K := K) T where
  functor := algFunctorToEMCone T
  inverse := emConeToAlgFunctor T
  unitIso := NatIso.ofComponents
    (fun H => NatIso.ofComponents
      (fun k =>
        { hom :=
            { f := 𝟙 (H.obj k).A
              h := by
                change T.map (𝟙 _) ≫ (H.obj k).a = (H.obj k).a ≫ 𝟙 _
                rw [Functor.map_id, Category.id_comp, Category.comp_id] }
          inv :=
            { f := 𝟙 (H.obj k).A
              h := by
                change T.map (𝟙 _) ≫ (H.obj k).a = (H.obj k).a ≫ 𝟙 _
                rw [Functor.map_id, Category.id_comp, Category.comp_id] }
          hom_inv_id := by ext; exact Category.comp_id _
          inv_hom_id := by ext; exact Category.comp_id _ })
      (by
        intro _ _ f
        ext
        change (H.map f).f ≫ 𝟙 _ = 𝟙 _ ≫ (H.map f).f
        rw [Category.comp_id, Category.id_comp]))
    (by
      intro _ _ f
      ext k
      change (f.app k).f ≫ 𝟙 _ = 𝟙 _ ≫ (f.app k).f
      rw [Category.comp_id, Category.id_comp])
  counitIso := NatIso.ofComponents
    (fun X =>
      { hom :=
          { hom :=
              { app := fun k => 𝟙 (X.functor.obj k)
                naturality := fun _ _ f => by
                  change X.functor.map f ≫ 𝟙 _ = 𝟙 _ ≫ X.functor.map f
                  rw [Category.comp_id, Category.id_comp] }
            comm := by
              ext k
              change X.action.app k ≫ 𝟙 _ = T.map (𝟙 _) ≫ X.action.app k
              rw [Functor.map_id, Category.comp_id, Category.id_comp] }
        inv :=
          { hom :=
              { app := fun k => 𝟙 (X.functor.obj k)
                naturality := fun _ _ f => by
                  change X.functor.map f ≫ 𝟙 _ = 𝟙 _ ≫ X.functor.map f
                  rw [Category.comp_id, Category.id_comp] }
            comm := by
              ext k
              change X.action.app k ≫ 𝟙 _ = T.map (𝟙 _) ≫ X.action.app k
              rw [Functor.map_id, Category.comp_id, Category.id_comp] }
        hom_inv_id := emConeHom_ext (by
          ext k
          change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
          exact Category.comp_id _)
        inv_hom_id := emConeHom_ext (by
          ext k
          change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
          exact Category.comp_id _) })
    (by
      intro _ _ f
      exact emConeHom_ext (by
        ext k
        change f.hom.app k ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.app k
        rw [Category.comp_id, Category.id_comp]))
  functor_unitIso_comp _ := emConeHom_ext (by
    ext k
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    exact Category.comp_id _)

private def e2FunctorEquivEMCone {C K : Type u} [Category.{v} C] [Category.{v} K] (T : Monad C) :
    (K ⥤ E2 T) ≌ EMCone (K := K) T :=
  (Equivalence.congrRight (e2EquivAlgebra T)).trans (algFunctorEquivEMCone T)

end OMA.P_mo_372573

theorem OMA.solution : type_of% @OMA.S_mo_372573.main :=
  ⟨fun T => OMA.P_mo_372573.e2_equiv_over_base T,
   fun F G => ⟨OMA.P_mo_372573.inserterEquivCone F G⟩,
   fun α β => ⟨OMA.P_mo_372573.equifierEquivCone α β⟩,
   fun T => ⟨⟨OMA.P_mo_372573.algFunctorEquivEMCone T⟩,
             ⟨OMA.P_mo_372573.e2FunctorEquivEMCone T⟩⟩⟩
